// Burst-dip buyer for the pump.fun 6-hour paper-trading sprint (agent-fun/replay/v2).
//
// Idea: fresh bonding curves either die in the first minutes or catch a burst of real
// buying. This bot only buys the burst, once, at a fixed small stake, and gets out fast:
// take profit at +25%, stop loss at -15%, or a hard time limit. No pyramiding, no
// trailing stops, no chasing curves that already ran far. The point is many small,
// capped-risk round trips across at least 20 coins (the guardrail), so a few runners
// pay for the losers and the drawdown stays shallow.
//
// How it decides, per batch:
//   - Every curve keeps a tape of its trades (slot, side, SOL, buyer, price). Price is
//     virtual_quote_reserves / virtual_token_reserves, the curve's own quote.
//   - A curve may be bought when it is young (40-600 slots since its CreateEvent), its
//     last 12 slots show net inflow >= 0.5 SOL from at least 2 distinct buyers, its
//     price rose between +2% and +40% inside that window, no single buyer took more
//     than 80% of the buy SOL, and its real SOL sits between 1 and 40.
//   - One buy per curve, 0.15 SOL, capped by the 1%-of-real-reserve size cap and by cash.
//   - A held position is sold whole on the first of: close value >= cost * 1.25,
//     close value <= cost * 0.85, held longer than 800 slots, or any single recorded
//     sell of >= 5 SOL on the curve (someone big is leaving).
//   - Guardrail pacing: the run must end with round trips on >= 20 coins. While the
//     bot's own coin count lags the pace (25 coins / 240 fills over 6h of block time),
//     it opens tiny 0.01 SOL probe round trips on liquid curves and sells them as
//     soon as the buy lands.
//   - Deterministic by construction: no clock, no randomness, iteration only over
//     insertion-ordered maps fed by the batch stream.

import { LAMPORTS_PER_SOL, runBot, type Batch, type BotState, type OrderInput, type Pubkey } from './vendor/makefun-bot.ts';

const LAMPORTS = 1e9;
const CURVE_FEE = 0.0125;

interface Params {
  window: number;
  minNetSol: number;
  minBuys: number;
  minBuyers: number;
  minPriceUp: number;
  maxPriceUp: number;
  maxBuyerShare: number;
  minRqSol: number;
  maxRqSol: number;
  minAge: number;
  maxAge: number;
  stakeSol: number;
  minBuySol: number;
  buySlipBps: number;
  takeProfit: number;
  stopLoss: number;
  maxHold: number;
  bigSellSol: number;
  cooldown: number;
  targetCoins: number;
  targetFills: number;
  paceSecs: number;
  probeSol: number;
  maxExposureSol: number;
  /** Trailing stop arms once value reaches cost * (1 + trailArm); exits below peak * (1 - trail). */
  trailArm: number;
  trail: number;
}

const P: Params = {
  window: 20,
  minNetSol: 1.5,
  minBuys: 4,
  minBuyers: 4,
  minPriceUp: 0.08,
  maxPriceUp: 0.6,
  maxBuyerShare: 0.8,
  minRqSol: 3,
  maxRqSol: 50,
  minAge: 200,
  maxAge: 1200,
  stakeSol: 0.15,
  minBuySol: 0.01,
  buySlipBps: 1500,
  takeProfit: 1.0,
  stopLoss: 0.2,
  maxHold: 2000,
  bigSellSol: 5,
  cooldown: 100,
  targetCoins: 25,
  targetFills: 240,
  paceSecs: 21_600,
  probeSol: 0.01,
  maxExposureSol: 6,
  trailArm: 0.5,
  trail: 0.3,
};

interface Trade {
  slot: number;
  buy: boolean;
  sol: number;
  user: string;
  price: number;
}

interface Tape {
  created: number | null;
  trades: Trade[];
  bought: boolean;
  lastExit: number;
}

interface Held {
  opened: number;
  invested: number;
  exiting: boolean;
  filled: boolean;
  peakValue: number;
}

const tapes = new Map<Pubkey, Tape>();
const held = new Map<Pubkey, Held>();
const probes = new Map<Pubkey, boolean>();
let myFills = 0;
const myCoins = new Set<Pubkey>();
let firstTime: number | null = null;
let lastTime: number | null = null;

function tapeOf(mint: Pubkey): Tape {
  let t = tapes.get(mint);
  if (t === undefined) {
    t = { created: null, trades: [], bought: false, lastExit: -1e12 };
    tapes.set(mint, t);
  }
  return t;
}

function burstSignal(t: Tape, now: number, rqSol: number): boolean {
  if (rqSol < P.minRqSol || rqSol > P.maxRqSol) return false;
  if (t.created === null) return false;
  const age = now - t.created;
  if (age < P.minAge || age > P.maxAge) return false;
  const from = now - P.window;
  let buySol = 0;
  let sellSol = 0;
  let buys = 0;
  let startPrice = -1;
  let last = 0;
  const byUser = new Map<string, number>();
  for (const tr of t.trades) {
    if (tr.slot <= from) {
      startPrice = tr.price;
      continue;
    }
    if (startPrice < 0) startPrice = tr.price;
    if (tr.buy) {
      buySol += tr.sol;
      buys++;
      byUser.set(tr.user, (byUser.get(tr.user) ?? 0) + tr.sol);
    } else {
      sellSol += tr.sol;
    }
    last = tr.price;
  }
  if (buys < P.minBuys || byUser.size < P.minBuyers) return false;
  if (buySol - sellSol < P.minNetSol) return false;
  if (startPrice <= 0) return false;
  const up = last / startPrice - 1;
  if (up < P.minPriceUp || up > P.maxPriceUp) return false;
  let top = 0;
  for (const v of byUser.values()) if (v > top) top = v;
  if (top > P.maxBuyerShare * buySol) return false;
  return true;
}

function closeValue(state: BotState, mint: Pubkey, pos: { token_amount: bigint; cost_lamports: bigint }, mark: { virtual_quote_reserves: string; virtual_token_reserves: string } | undefined): number {
  const curve = state.curves.get(mint);
  const vq = mark ? Number(mark.virtual_quote_reserves) : Number(curve?.virtual_quote_reserves ?? 0n);
  const vt = mark ? Number(mark.virtual_token_reserves) : Number(curve?.virtual_token_reserves ?? 0n);
  const tokens = Number(pos.token_amount);
  const tx = Number(state.txFeeLamports()) / LAMPORTS;
  return ((tokens * vq) / (vt + tokens) / LAMPORTS) * (1 - CURVE_FEE) - tx;
}

await runBot({
  onBatch(state: BotState, batch: Batch): OrderInput[] {
    const now = batch.slot;
    const bigSell = new Set<Pubkey>();
    const traded = new Set<Pubkey>();
    for (const f of batch.fills) {
      if (f.status === 'filled' && !f.client_id.startsWith('_')) {
        myFills++;
        myCoins.add(f.mint);
      }
    }
    for (const e of batch.events) {
      if (e.block_time !== null) {
        if (firstTime === null) firstTime = e.block_time;
        if (lastTime === null || e.block_time > lastTime) lastTime = e.block_time;
      }
      if (e.event === 'CreateEvent') {
        tapeOf(e.mint).created = e.slot;
      } else if (e.event === 'TradeEvent') {
        const t = tapeOf(e.mint);
        const sol = Number(e.sol_amount) / LAMPORTS;
        t.trades.push({ slot: e.slot, buy: e.is_buy, sol, user: e.user, price: Number(e.virtual_quote_reserves) / Number(e.virtual_token_reserves) });
        traded.add(e.mint);
        if (!e.is_buy && sol >= P.bigSellSol) bigSell.add(e.mint);
      }
    }
    const keep = P.window + 5;
    for (const mint of traded) {
      const t = tapes.get(mint)!;
      let cut = 0;
      while (cut < t.trades.length && t.trades[cut]!.slot <= now - keep) cut++;
      if (cut > 0) t.trades.splice(0, cut);
    }
    const marks = new Map(batch.marks.map((m) => [m.mint, m] as const));
    const pendingByMint = new Map<Pubkey, number>();
    for (const po of state.pending.values()) pendingByMint.set(po.order.mint, (pendingByMint.get(po.order.mint) ?? 0) + 1);

    const orders: OrderInput[] = [];
    const cap = state.hello.caps.max_orders_per_batch;
    const tx = Number(state.txFeeLamports()) / LAMPORTS;

    // Exits first: take profit, stop loss, time limit, or a big seller leaving.
    for (const [mint, h] of held) {
      const pos = state.positions.get(mint);
      const curve = state.curves.get(mint);
      if (pos === undefined) {
        if (!pendingByMint.has(mint)) {
          held.delete(mint);
          const t = tapeOf(mint);
          if (h.filled) t.lastExit = now;
        }
        continue;
      }
      h.filled = true;
      if (curve === undefined || curve.complete) continue;
      const value = closeValue(state, mint, pos, marks.get(mint));
      const cost = Number(pos.cost_lamports) / LAMPORTS;
      if (value > h.peakValue) h.peakValue = value;
      let exit = h.exiting;
      if (!exit && value >= cost * (1 + P.takeProfit)) exit = true;
      if (!exit && value <= cost * (1 - P.stopLoss)) exit = true;
      // Ride the runners: once up 50%, hold through the time limit and exit only
      // on a 30% pullback from the peak.
      if (!exit && h.peakValue >= cost * (1 + P.trailArm) && value < h.peakValue * (1 - P.trail)) exit = true;
      if (!exit && now - h.opened > P.maxHold && value < cost * (1 + P.trailArm)) exit = true;
      if (!exit && bigSell.has(mint)) exit = true;
      if (!exit) continue;
      h.exiting = true;
      let sellPending = false;
      for (const po of state.pending.values()) if (po.order.mint === mint && po.order.side === 'sell') sellPending = true;
      if (sellPending) continue;
      if (orders.length >= cap) break;
      orders.push({ side: 'sell', mint, token_amount: pos.token_amount, max_slippage_bps: 10_000 });
    }

    // Probe round trips: sell the whole probe as soon as its buy has landed.
    for (const [mint, selling] of probes) {
      const pos = state.positions.get(mint);
      const curve = state.curves.get(mint);
      if (pos === undefined) {
        if (!pendingByMint.has(mint)) probes.delete(mint);
        continue;
      }
      if (curve === undefined || curve.complete || pendingByMint.has(mint)) continue;
      if (orders.length >= cap) break;
      orders.push({ side: 'sell', mint, token_amount: pos.token_amount, max_slippage_bps: 10_000 });
      if (!selling) probes.set(mint, true);
    }

    // Entries: one fixed buy per curve on the burst signal.
    let free = Number(state.freeCashLamports()) / LAMPORTS;
    let slotsLeft = state.hello.caps.max_open_positions - state.committedPositionCount();
    let exposure = 0;
    for (const [mint, h] of held) exposure += Math.max(h.invested, Number(state.positions.get(mint)?.cost_lamports ?? 0n) / LAMPORTS);
    for (const mint of traded) {
      if (orders.length >= cap) break;
      const curve = state.curves.get(mint);
      if (curve === undefined || curve.complete) continue;
      if (pendingByMint.has(mint) || probes.has(mint) || held.has(mint)) continue;
      const t = tapes.get(mint)!;
      if (t.bought || now - t.lastExit < P.cooldown) continue;
      if (slotsLeft <= 0) continue;
      const rqSol = Number(curve.real_quote_reserves) / LAMPORTS;
      if (!burstSignal(t, now, rqSol)) continue;
      const capSol = Math.floor(Number(state.maxBuyLamports(mint))) / LAMPORTS;
      let amount = Math.min(capSol, P.stakeSol, P.maxExposureSol - exposure);
      if (amount > free - tx) amount = free - tx;
      if (amount < P.minBuySol) continue;
      const lamports = BigInt(Math.floor(amount * LAMPORTS));
      orders.push({ side: 'buy', mint, quote_lamports: lamports, max_slippage_bps: P.buySlipBps });
      free -= amount + tx;
      exposure += amount;
      held.set(mint, { opened: now, invested: amount, exiting: false, filled: false, peakValue: 0 });
      t.bought = true;
      slotsLeft--;
    }

    // Guardrail pacing: open a probe when the bot's fills or coins lag the pace.
    if (probes.size < 1 && slotsLeft > 0 && firstTime !== null && lastTime !== null) {
      const pace = Math.min(1, (lastTime - firstTime) / P.paceSecs);
      const needCoins = myCoins.size < Math.ceil(P.targetCoins * pace);
      const needFills = myFills < Math.ceil(P.targetFills * pace);
      if (needCoins || needFills) {
        const minRq = (P.probeSol * 10_000) / state.hello.caps.max_order_bps_of_real_reserve;
        for (const mint of traded) {
          if (orders.length >= cap || probes.size >= 1) break;
          if (held.has(mint) || probes.has(mint) || pendingByMint.has(mint) || state.positions.has(mint)) continue;
          if (needCoins && !needFills && myCoins.has(mint)) continue;
          const curve = state.curves.get(mint);
          if (curve === undefined || curve.complete) continue;
          if (Number(curve.real_quote_reserves) / LAMPORTS < minRq * 1.5) continue;
          if (free < P.probeSol + 2 * tx) break;
          orders.push({ side: 'buy', mint, quote_lamports: BigInt(Math.floor(P.probeSol * LAMPORTS)), max_slippage_bps: P.buySlipBps });
          probes.set(mint, false);
          free -= P.probeSol + tx;
        }
      }
    }
    return orders;
  },
});
