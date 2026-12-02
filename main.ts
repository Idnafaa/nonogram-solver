// Nonogram solver — written fresh in the post-open session.
//
// Two passes. First, exact line solving: each row and column is a small
// automaton over its block clues; forward/backward reachability over the
// automaton tells which cells are forced, and propagation runs that to a
// fixed point. Probing (try a cell both ways, keep what both trials agree
// on) plus depth-first search finish the small and mid tiers. Second, for
// whatever the first pass leaves unsolved, a CDCL SAT solver over a
// start-position encoding of the same clues, sharing one deterministic
// conflict pool. Every budget is counted — propagation calls, SAT
// conflicts — never wall-clock time, so two runs write the same bytes.
//
// Input:  /input/<id>/puzzle.txt — "W H", then the row clues top to
//         bottom, then the column clues left to right ("0" = empty clue).
// Output: /output/<id>/solution.txt — one '#' / '.' row per line.
// MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR override the two roots.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNK = 0; // cell not yet decided
const ON = 1; // filled '#'
const OFF = 2; // empty '.'

// ---------------------------------------------------------------------------
// One clue list as an automaton. States are the gaps between blocks
// (0..k) plus one run state per filled cell of every block. From a gap an
// empty cell stays put and a filled cell starts the next block; inside a
// run a filled cell advances it and, at the block's last cell, an empty
// cell moves to the next gap. A line is consistent exactly when an
// accepting state (the last gap, or the final run state of the last block)
// is reachable after the last cell.
// ---------------------------------------------------------------------------
function makeLineAuto(blocks) {
  const k = blocks.length;
  const runStart = new Array(k);
  let nStates = k + 1;
  for (let j = 0; j < k; j++) {
    runStart[j] = nStates;
    nStates += blocks[j];
  }
  const goOn = new Int32Array(nStates).fill(-1); // transition on a filled cell
  const goOff = new Int32Array(nStates).fill(-1); // transition on an empty cell
  for (let j = 0; j <= k; j++) {
    goOff[j] = j;
    if (j < k) goOn[j] = runStart[j];
  }
  for (let j = 0; j < k; j++) {
    for (let t = 0; t < blocks[j]; t++) {
      const s = runStart[j] + t;
      if (t + 1 < blocks[j]) goOn[s] = runStart[j] + t + 1;
      else goOff[s] = j + 1;
    }
  }
  const accepting = new Uint8Array(nStates);
  accepting[k] = 1;
  if (k > 0) accepting[runStart[k - 1] + blocks[k - 1] - 1] = 1;
  return { blocks, k, nStates, goOn, goOff, accepting };
}

// Forward/backward reachability of `auto` over `cells` (length n), written
// into the scratch buffers fw/bw. Returns false when no completion of the
// line agrees with the fixed cells.
function lineConsistent(auto, cells, n, fw, bw) {
  const S = auto.nStates;
  fw.fill(0);
  bw.fill(0);
  fw[0] = 1; // gap state 0 before the first cell
  for (let p = 0; p < n; p++) {
    const v = cells[p];
    const row = p * S;
    const nxt = (p + 1) * S;
    if (v !== OFF) {
      for (let s = 0; s < S; s++) {
        const t = auto.goOn[s];
        if (fw[row + s] && t >= 0) fw[nxt + t] = 1;
      }
    }
    if (v !== ON) {
      for (let s = 0; s < S; s++) {
        const t = auto.goOff[s];
        if (fw[row + s] && t >= 0) fw[nxt + t] = 1;
      }
    }
  }
  let alive = false;
  for (let s = 0; s < S; s++) if (fw[n * S + s] && auto.accepting[s]) alive = true;
  if (!alive) return false;
  for (let s = 0; s < S; s++) bw[n * S + s] = auto.accepting[s];
  for (let p = n - 1; p >= 0; p--) {
    const v = cells[p];
    const row = p * S;
    const nxt = (p + 1) * S;
    for (let s = 0; s < S; s++) {
      let good = false;
      if (v !== OFF) {
        const t = auto.goOn[s];
        if (t >= 0 && bw[nxt + t]) good = true;
      }
      if (!good && v !== ON) {
        const t = auto.goOff[s];
        if (t >= 0 && bw[nxt + t]) good = true;
      }
      bw[row + s] = good ? 1 : 0;
    }
  }
  return true;
}

// What lineConsistent found for cell p: can it be filled / emptied in some
// completion of the line?
function lineCellOptions(auto, fw, bw, p) {
  const S = auto.nStates;
  const row = p * S;
  const nxt = (p + 1) * S;
  let fill = false;
  let empty = false;
  for (let s = 0; s < S; s++) {
    if (!fw[row + s]) continue;
    const tf = auto.goOn[s];
    if (tf >= 0 && bw[nxt + tf]) fill = true;
    const te = auto.goOff[s];
    if (te >= 0 && bw[nxt + te]) empty = true;
    if (fill && empty) break;
  }
  return { fill, empty };
}

// ---------------------------------------------------------------------------
// A puzzle: geometry, one automaton per line, per-line scratch, and each
// line's slack (the cells it may still distribute freely). Lines are
// indexed 0..height-1 for rows and height..height+width-1 for columns.
// `grid` is an Int8Array of UNK/ON/OFF, row major.
// ---------------------------------------------------------------------------
function makePuzzle(w, h, rowClues, colClues) {
  const autos = [];
  for (let y = 0; y < h; y++) autos.push(makeLineAuto(rowClues[y]));
  for (let x = 0; x < w; x++) autos.push(makeLineAuto(colClues[x]));
  const nLines = autos.length;
  const fwd = [];
  const bwd = [];
  for (let i = 0; i < nLines; i++) {
    const n = i < h ? w : h;
    fwd.push(new Uint8Array((n + 1) * autos[i].nStates));
    bwd.push(new Uint8Array((n + 1) * autos[i].nStates));
  }
  const slack = autos.map((auto, i) => {
    const n = i < h ? w : h;
    const filled = auto.blocks.reduce((sum, b) => sum + b, 0);
    return n - filled - Math.max(0, auto.blocks.length - 1);
  });
  return {
    w,
    h,
    autos,
    fwd,
    bwd,
    slack,
    nLines,
    buf: new Int8Array(Math.max(w, h)),
    dirty: new Uint8Array(nLines),
    queue: new Int32Array(w * h + nLines + 16),
    charge: (w * h) / 1000, // one propagate() call costs the area / 1000
  };
}

// Read line `li`'s cells out of `grid` into `buf`.
function readCells(puz, grid, li, buf) {
  const { w, h } = puz;
  if (li < h) {
    const base = li * w;
    for (let x = 0; x < w; x++) buf[x] = grid[base + x];
  } else {
    const x = li - h;
    for (let y = 0; y < h; y++) buf[y] = grid[y * w + x];
  }
}

// Propagate `grid` in place to the line-solving fixed point. `seeds` lists
// the lines to start from (the rest are already at their fixed point);
// null seeds every line. Returns 'solved', 'stuck' or 'contradiction'.
// A `budget` object, when given, is charged the puzzle's area per call, a
// deterministic stand-in for time.
function propagate(puz, grid, seeds, budget) {
  if (budget) budget.used += puz.charge;
  const { w, h, autos, fwd, bwd, nLines } = puz;
  const buf = puz.buf;
  const dirty = puz.dirty;
  const queue = puz.queue;
  dirty.fill(0);
  let head = 0;
  let tail = 0;
  if (seeds === null) {
    for (let i = 0; i < nLines; i++) {
      dirty[i] = 1;
      queue[tail++] = i;
    }
  } else {
    for (const li of seeds) {
      if (!dirty[li]) {
        dirty[li] = 1;
        queue[tail++] = li;
      }
    }
  }
  while (head < tail) {
    const li = queue[head++];
    dirty[li] = 0;
    const auto = autos[li];
    const n = li < h ? w : h;
    readCells(puz, grid, li, buf);
    if (!lineConsistent(auto, buf, n, fwd[li], bwd[li])) return 'contradiction';
    for (let p = 0; p < n; p++) {
      if (buf[p] !== UNK) continue;
      const { fill, empty } = lineCellOptions(auto, fwd[li], bwd[li], p);
      if (!fill && !empty) return 'contradiction';
      if (fill === empty) continue;
      const val = fill ? ON : OFF;
      let idx;
      let cross;
      if (li < h) {
        idx = li * w + p;
        cross = h + p;
      } else {
        idx = p * w + (li - h);
        cross = p;
      }
      grid[idx] = val;
      buf[p] = val;
      if (!dirty[cross]) {
        dirty[cross] = 1;
        queue[tail++] = cross;
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNK) return 'stuck';
  return 'solved';
}

// ---------------------------------------------------------------------------
// Probing. To probe a cell: set it filled on a copy and propagate, set it
// empty on a copy and propagate. If one side contradicts, the other side's
// grid is forced; if both survive, every cell the two copies agree on is
// forced. A round probes a candidate list; rounds repeat over the
// neighbourhood of what they fixed until nothing new is learned.
// ---------------------------------------------------------------------------
class BudgetOut extends Error {}

function spendBudget(budget) {
  if (budget && budget.used > budget.limit) throw new BudgetOut();
}

// Unknown cells sharing a row or a column with any cell of `fixedIdx`.
function probeNeighbours(puz, grid, fixedIdx) {
  const { w, h } = puz;
  const rows = new Set();
  const cols = new Set();
  for (const idx of fixedIdx) {
    rows.add((idx / w) | 0);
    cols.add(idx % w);
  }
  const out = [];
  for (const y of rows) {
    for (let x = 0; x < w; x++) {
      if (grid[y * w + x] === UNK) out.push(y * w + x);
    }
  }
  for (const x of cols) {
    for (let y = 0; y < h; y++) {
      if (grid[y * w + x] === UNK) out.push(y * w + x);
    }
  }
  return out;
}

// One probing round over `candidates`. Applies everything learned to
// `grid` (re-propagating after each lesson) and returns { state, fixed }:
// state is 'solved', 'stuck' or 'contradiction', fixed lists the cells the
// round fixed in `grid`.
function probeOneRound(puz, grid, candidates, budget) {
  const { w, h } = puz;
  const fixed = [];
  for (const idx of candidates) {
    spendBudget(budget);
    if (grid[idx] !== UNK) continue;
    const rowLine = (idx / w) | 0;
    const colLine = h + (idx % w);
    const gOn = grid.slice();
    gOn[idx] = ON;
    const rOn = propagate(puz, gOn, [rowLine, colLine], budget);
    const gOff = grid.slice();
    gOff[idx] = OFF;
    const rOff = propagate(puz, gOff, [rowLine, colLine], budget);
    if (rOn === 'contradiction' && rOff === 'contradiction') {
      return { state: 'contradiction', fixed };
    }
    if (rOn === 'contradiction' || rOff === 'contradiction') {
      const keep = rOn === 'contradiction' ? gOff : gOn;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNK && keep[i] !== UNK) {
          grid[i] = keep[i];
          fixed.push(i);
        }
      }
      const s = propagate(puz, grid, null, budget);
      if (s !== 'stuck') return { state: s, fixed };
      continue;
    }
    let merged = false;
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === UNK && gOn[i] !== UNK && gOn[i] === gOff[i]) {
        grid[i] = gOn[i];
        fixed.push(i);
        merged = true;
      }
    }
    if (merged) {
      const s = propagate(puz, grid, null, budget);
      if (s !== 'stuck') return { state: s, fixed };
    }
  }
  return { state: 'stuck', fixed };
}

// Probing rounds until a fixpoint: the first round covers `seedCells` (or
// every unknown cell), later rounds cover the neighbourhood of what the
// previous round fixed. `grid` must already be propagated.
function probingClosure(puz, grid, budget, seedCells) {
  let candidates = seedCells;
  if (!candidates) {
    candidates = [];
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === UNK) candidates.push(i);
    }
  }
  // Probe the tightest lines' cells first: lessons land there earliest.
  const tightness = (idx) =>
    puz.slack[(idx / puz.w) | 0] + puz.slack[puz.h + (idx % puz.w)];
  candidates.sort((a, b) => tightness(a) - tightness(b));
  for (let round = 0; round < 64; round++) {
    const { state, fixed } = probeOneRound(puz, grid, candidates, budget);
    if (state !== 'stuck') return state;
    if (fixed.length === 0) return 'stuck';
    candidates = probeNeighbours(puz, grid, fixed);
    if (candidates.length === 0) return 'stuck';
    candidates.sort((a, b) => tightness(a) - tightness(b));
  }
  return 'stuck';
}

// ---------------------------------------------------------------------------
// Depth-first search. Each node closes its grid under probing, then
// branches on the unknown cell of the tightest lines, trying first the
// value its row still needs more of. The shared `budget` bounds the whole
// search deterministically; running out raises BudgetOut and the caller
// answers with the best partial grid it has.
// ---------------------------------------------------------------------------
function search(puz, grid, budget, seedCells) {
  const state = probingClosure(puz, grid, budget, seedCells);
  if (state === 'solved') return grid;
  if (state === 'contradiction') return null;

  const { w, h } = puz;
  let best = -1;
  let bestKey = Infinity;
  for (let i = 0; i < grid.length; i++) {
    if (grid[i] !== UNK) continue;
    const k = puz.slack[(i / w) | 0] + puz.slack[h + (i % w)];
    if (k < bestKey) {
      bestKey = k;
      best = i;
    }
  }
  if (best < 0) return null;
  // Value order: whichever of filled/empty the branch row still needs more.
  const y = (best / w) | 0;
  let need = 0;
  let open = 0;
  for (const b of puz.autos[y].blocks) need += b;
  for (let x = 0; x < w; x++) {
    const v = grid[y * w + x];
    if (v === ON) need--;
    else if (v === UNK) open++;
  }
  const order = open > 0 && need * 2 >= open ? [ON, OFF] : [OFF, ON];
  const seeds = [];
  for (let x = 0; x < w; x++) {
    if (grid[y * w + x] === UNK) seeds.push(y * w + x);
  }
  for (let yy = 0; yy < h; yy++) {
    const idx = yy * w + (best % w);
    if (grid[idx] === UNK) seeds.push(idx);
  }
  for (const val of order) {
    const child = grid.slice();
    child[best] = val;
    const rowLine = (best / w) | 0;
    const colLine = h + (best % w);
    const s = propagate(puz, child, [rowLine, colLine], budget);
    if (s === 'contradiction') continue;
    if (s === 'solved') return child;
    const solved = search(puz, child, budget, seeds);
    if (solved) return solved;
  }
  return null;
}

// Work allowances by puzzle area, in area-charged propagation calls (see
// propagate): small puzzles need almost no search, the mid tier gets a
// bounded shot.
function workLimit(w, h) {
  const area = w * h;
  if (area <= 900) return 1200;
  return 45000;
}

// The first pass: propagate, probing closure, probing DFS. Used for the
// small and mid tiers, whose instances it solves outright.
function solveFirstPass(puz, budget) {
  const grid = new Int8Array(puz.w * puz.h);
  let partial = null;
  try {
    const first = propagate(puz, grid, null, budget);
    if (first === 'solved') return { grid, solved: true };
    if (first === 'contradiction') return { grid, solved: false };
    const closed = probingClosure(puz, grid, budget, null);
    if (closed === 'solved') return { grid, solved: true };
    if (closed === 'contradiction') return { grid, solved: false };
    partial = grid.slice();
    const solved = search(puz, grid, budget, []);
    if (solved) return { grid: solved, solved: true };
  } catch (err) {
    if (!(err instanceof BudgetOut)) throw err;
  }
  return { grid: partial ?? grid, solved: false };
}

// Does `grid` satisfy every clue of `puz`?
function gridSatisfies(puz, grid) {
  const { w, h, autos } = puz;
  for (let li = 0; li < puz.nLines; li++) {
    const n = li < h ? w : h;
    const blocks = autos[li].blocks;
    let bi = 0;
    let run = 0;
    for (let p = 0; p < n; p++) {
      const v = li < h ? grid[li * w + p] : grid[p * w + (li - h)];
      if (v === ON) {
        run++;
      } else if (run > 0) {
        if (bi >= blocks.length || blocks[bi] !== run) return false;
        bi++;
        run = 0;
      }
    }
    if (run > 0) {
      if (bi >= blocks.length || blocks[bi] !== run) return false;
      bi++;
    }
    if (bi !== blocks.length) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// CDCL SAT solver (MiniSat-style): watched literals for long clauses,
// per-literal implication lists for the binary clauses that dominate this
// encoding, a VSIDS heap, phase saving, 1UIP learning with recursive
// minimization, LBD-tracked learnt clauses, Glucose-style LBD restarts
// combined with a short flat restart cycle, and periodic learnt-DB
// reduction. Deterministic: the only budget is a conflict count.
// Literals: lit = 2*var + sign (sign 1 = negated).
// ---------------------------------------------------------------------------
class Cdcl {
  constructor(nVars) {
    this.nVars = nVars;
    this.assign = new Int8Array(nVars); // 0 unassigned, 1 true, -1 false
    this.lvl = new Int32Array(nVars);
    // why[v]: >=0 long clause id; -1: no reason (decision / unit);
    // < -1: binary reason, the other literal is -1 - why[v].
    this.why = new Int32Array(nVars).fill(-1);
    this.phase = new Int8Array(nVars); // saved polarity for phase saving
    this.act = new Float64Array(nVars); // VSIDS activity
    this.mark = new Uint8Array(nVars); // seen flags for conflict analysis
    this.mark2 = new Uint8Array(nVars); // seen flags for minimization
    this.redStack = [];
    this.redTouched = [];
    this.redBin = new Int32Array(2);
    this.lvlSeen = new Int32Array(1024);
    this.lvlSeenCur = 0;
    this.lastLbd = 0;
    this.trail = [];
    this.trailMarks = [];
    this.qhead = 0;
    this.bin = new Array(2 * nVars);
    for (let i = 0; i < 2 * nVars; i++) this.bin[i] = [];
    this.clauseData = new Int32Array(1 << 16);
    this.clauseDataLen = 0;
    this.clauseOff = [];
    this.clauseLen = [];
    this.clauseAct = [];
    this.clauseLbd = [];
    this.clauseLearnt = [];
    this.clauseDead = [];
    this.watchers = new Array(2 * nVars);
    for (let i = 0; i < 2 * nVars; i++) this.watchers[i] = [];
    this.learnt = [];
    this.varBump = 1;
    this.conflicts = 0;
    this.props = 0;
    this.decisions = 0;
    this.ok = true;
    this.heap = [];
    this.inHeap = new Uint8Array(nVars);
    this.heapPos = new Int32Array(nVars).fill(-1);
    for (let v = nVars - 1; v >= 0; v--) this.heapInsert(v);
    this.scratch = [];
  }

  heapBetter(a, b) {
    return (
      this.act[a] > this.act[b] || (this.act[a] === this.act[b] && a < b)
    );
  }
  heapInsert(v) {
    if (this.inHeap[v]) return;
    this.inHeap[v] = 1;
    this.heapPos[v] = this.heap.length;
    this.heap.push(v);
    this.heapUp(this.heap.length - 1);
  }
  heapUp(i) {
    const v = this.heap[i];
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (!this.heapBetter(v, this.heap[p])) break;
      this.heap[i] = this.heap[p];
      this.heapPos[this.heap[i]] = i;
      i = p;
    }
    this.heap[i] = v;
    this.heapPos[v] = i;
  }
  heapDown(i) {
    const v = this.heap[i];
    const n = this.heap.length;
    for (;;) {
      let c = 2 * i + 1;
      if (c >= n) break;
      if (c + 1 < n && this.heapBetter(this.heap[c + 1], this.heap[c])) c++;
      if (!this.heapBetter(this.heap[c], v)) break;
      this.heap[i] = this.heap[c];
      this.heapPos[this.heap[i]] = i;
      i = c;
    }
    this.heap[i] = v;
    this.heapPos[v] = i;
  }
  heapPopMax() {
    const top = this.heap[0];
    const last = this.heap.pop();
    this.inHeap[top] = 0;
    this.heapPos[top] = -1;
    if (this.heap.length > 0) {
      this.heap[0] = last;
      this.heapPos[last] = 0;
      this.heapDown(0);
    }
    return top;
  }
  heapRefresh(v) {
    if (this.inHeap[v]) this.heapUp(this.heapPos[v]);
  }

  litValue(l) {
    const v = this.assign[l >> 1];
    return v === 0 ? 0 : (l & 1) === 0 ? v : -v;
  }
  depth() {
    return this.trailMarks.length;
  }
  assignLit(l, why) {
    const v = l >> 1;
    if (this.assign[v] !== 0) return this.litValue(l) > 0;
    this.assign[v] = (l & 1) === 0 ? 1 : -1;
    this.lvl[v] = this.depth();
    this.why[v] = why;
    this.trail.push(l);
    return true;
  }
  pushLevel() {
    this.trailMarks.push(this.trail.length);
  }
  backtrack(lvl) {
    if (this.depth() <= lvl) return;
    const target = this.trailMarks[lvl];
    for (let i = this.trail.length - 1; i >= target; i--) {
      const l = this.trail[i];
      const v = l >> 1;
      this.phase[v] = this.assign[v] > 0 ? 1 : 0;
      this.assign[v] = 0;
      this.why[v] = -1;
      this.heapInsert(v);
    }
    this.trail.length = target;
    this.trailMarks.length = lvl;
    this.qhead = Math.min(this.qhead, target);
  }
  bumpVar(v) {
    this.act[v] += this.varBump;
    if (this.act[v] > 1e100) {
      for (let i = 0; i < this.nVars; i++) this.act[i] *= 1e-100;
      this.varBump *= 1e-100;
    }
    this.heapRefresh(v);
  }

  storeClause(lits, learnt) {
    const id = this.clauseOff.length;
    const need = this.clauseDataLen + lits.length;
    if (need > this.clauseData.length) {
      const nd = new Int32Array(Math.max(need, this.clauseData.length * 2));
      nd.set(this.clauseData);
      this.clauseData = nd;
    }
    this.clauseOff.push(this.clauseDataLen);
    this.clauseLen.push(lits.length);
    this.clauseAct.push(0);
    this.clauseLbd.push(0);
    this.clauseLearnt.push(learnt ? 1 : 0);
    this.clauseDead.push(0);
    for (let i = 0; i < lits.length; i++) {
      this.clauseData[this.clauseDataLen++] = lits[i];
    }
    return id;
  }
  // Add a clause during problem construction. Returns false if UNSAT at root.
  addClause(lits) {
    if (lits.length === 1) {
      return this.assignLit(lits[0], -1);
    }
    if (lits.length === 2) {
      this.bin[lits[0]].push(lits[1]);
      this.bin[lits[1]].push(lits[0]);
      return true;
    }
    const id = this.storeClause(lits, false);
    this.watchClause(id);
    return true;
  }
  watchClause(id) {
    const ofs = this.clauseOff[id];
    const w0 = this.clauseData[ofs];
    const w1 = this.clauseData[ofs + 1];
    this.watchers[w0].push(id * 131072 + w1);
    this.watchers[w1].push(id * 131072 + w0);
  }
  killClause(id) {
    this.clauseDead[id] = 1;
  }

  // Returns a conflict descriptor ({cid} or {bin:[a,b]}) or null.
  unitPropagate() {
    while (this.qhead < this.trail.length) {
      const p = this.trail[this.qhead++]; // p became true; f = neg(p) became false
      const f = p ^ 1;
      const bl = this.bin[f];
      for (let i = 0; i < bl.length; i++) {
        const q = bl[i];
        this.props++;
        const qv = this.litValue(q);
        if (qv > 0) continue;
        if (qv < 0) {
          this.qhead = this.trail.length;
          return { bin: [f, q] };
        }
        if (!this.assignLit(q, -1 - f)) {
          this.qhead = this.trail.length;
          return { bin: [f, q] };
        }
      }
      const ws = this.watchers[f];
      let i = 0;
      let j = 0;
      while (i < ws.length) {
        const entry = ws[i++];
        const cid = Math.floor(entry / 131072);
        const blocker = entry % 131072;
        if (this.clauseDead[cid]) continue;
        if (this.litValue(blocker) > 0) {
          ws[j++] = entry;
          continue;
        }
        const ofs = this.clauseOff[cid];
        const len = this.clauseLen[cid];
        // ensure the falsified watched literal is at position 1
        if (this.clauseData[ofs + 1] !== f) {
          const t = this.clauseData[ofs + 1];
          this.clauseData[ofs + 1] = this.clauseData[ofs];
          this.clauseData[ofs] = t;
        }
        const first = this.clauseData[ofs];
        if (blocker !== first && this.litValue(first) > 0) {
          ws[j++] = cid * 131072 + first;
          continue;
        }
        let found = false;
        for (let k = 2; k < len; k++) {
          if (this.litValue(this.clauseData[ofs + k]) >= 0) {
            const tmp = this.clauseData[ofs + 1];
            this.clauseData[ofs + 1] = this.clauseData[ofs + k];
            this.clauseData[ofs + k] = tmp;
            this.watchers[this.clauseData[ofs + 1]].push(cid * 131072 + first);
            found = true;
            break;
          }
        }
        if (found) continue;
        const fv = this.litValue(first);
        if (fv > 0) {
          ws[j++] = cid * 131072 + first;
          continue;
        }
        if (fv < 0) {
          ws[j++] = entry;
          while (i < ws.length) ws[j++] = ws[i++];
          ws.length = j;
          return { cid };
        }
        ws[j++] = cid * 131072 + first;
        if (!this.assignLit(first, cid)) {
          while (i < ws.length) ws[j++] = ws[i++];
          ws.length = j;
          return { cid };
        }
      }
      ws.length = j;
    }
    return null;
  }

  // 1UIP conflict analysis. Fills this.scratch (scratch[0] = asserting
  // literal) and returns the backtrack level.
  analyzeConflict(confl) {
    const learnt = this.scratch;
    learnt.length = 0;
    learnt.push(0);
    let idx = this.trail.length - 1;
    let pathC = 0;
    let p = -1;
    let desc = confl;
    let firstRound = true;
    do {
      let lits;
      if (desc.bin) {
        lits = desc.bin;
      } else {
        const ofs = this.clauseOff[desc.cid];
        const len = this.clauseLen[desc.cid];
        lits = this.clauseData.subarray(ofs, ofs + len);
        if (this.clauseLearnt[desc.cid]) {
          this.clauseAct[desc.cid] += this.varBump;
          if (this.clauseAct[desc.cid] > 1e100) {
            for (let i = 0; i < this.clauseAct.length; i++) {
              this.clauseAct[i] *= 1e-100;
            }
          }
        }
      }
      const startJ = firstRound ? 0 : 1;
      for (let j = startJ; j < lits.length; j++) {
        const q = lits[j];
        const v = q >> 1;
        if (!this.mark[v] && this.lvl[v] > 0) {
          this.bumpVar(v);
          this.mark[v] = 1;
          if (this.lvl[v] >= this.depth()) pathC++;
          else learnt.push(q);
        }
      }
      firstRound = false;
      while (!this.mark[this.trail[idx] >> 1]) idx--;
      p = this.trail[idx];
      idx--;
      const pv = p >> 1;
      const r = this.why[pv];
      if (r >= 0) desc = { cid: r };
      else desc = { bin: [p, -1 - r] };
      this.mark[pv] = 0;
      pathC--;
    } while (pathC > 0);
    learnt[0] = p ^ 1;
    // Clear the seen flags of the literals collected into the learnt
    // clause: leaving them set makes later analyses skip those literals
    // and derive unjustified clauses.
    for (let i = 1; i < learnt.length; i++) this.mark[learnt[i] >> 1] = 0;
    // LBD: number of distinct decision levels in the learnt clause.
    {
      this.lvlSeenCur++;
      if (this.lvlSeenCur >= 2000000000) {
        this.lvlSeen.fill(0);
        this.lvlSeenCur = 1;
      }
      let lbd = 0;
      for (let i = 0; i < learnt.length; i++) {
        const lv = this.lvl[learnt[i] >> 1] & 1023;
        if (this.lvlSeen[lv] !== this.lvlSeenCur) {
          this.lvlSeen[lv] = this.lvlSeenCur;
          lbd++;
        }
      }
      this.lastLbd = lbd;
    }
    // Learnt-clause minimization (MiniSat's recursive litRedundant).
    if (learnt.length > 2) {
      const preMin = learnt.slice();
      for (let i = 1; i < preMin.length; i++) this.mark2[preMin[i] >> 1] = 1;
      let abstract = 0;
      for (let i = 1; i < learnt.length; i++) {
        abstract |= 1 << (this.lvl[learnt[i] >> 1] & 31);
      }
      this.redTouched.length = 0;
      let j = 1;
      for (let i = 1; i < learnt.length; i++) {
        const lit = learnt[i];
        if (this.why[lit >> 1] === -1 || !this.redundantLit(lit, abstract)) {
          learnt[j++] = lit;
        }
      }
      learnt.length = j;
      for (let i = 1; i < preMin.length; i++) this.mark2[preMin[i] >> 1] = 0;
      for (let i = 0; i < this.redTouched.length; i++) {
        this.mark2[this.redTouched[i]] = 0;
      }
      this.redTouched.length = 0;
    }
    // Backtrack level = max level in learnt[1..]; that literal moves to
    // position 1 so it is the clause's second watch.
    let bt = 0;
    let maxPos = 0;
    for (let i = 1; i < learnt.length; i++) {
      const lv = this.lvl[learnt[i] >> 1];
      if (lv > bt) {
        bt = lv;
        maxPos = i;
      }
    }
    if (maxPos > 1) {
      const t = learnt[1];
      learnt[1] = learnt[maxPos];
      learnt[maxPos] = t;
    }
    return bt;
  }

  // MiniSat's litRedundant: the learnt literal p (false under the current
  // assignment) is redundant when every literal in the reason clause of
  // var(p), recursively, is in the learnt clause (mark2 pre-mark) or
  // derivable the same way, within the learnt clause's abstract levels.
  redundantLit(p, abstract) {
    const stack = this.redStack;
    stack.length = 0;
    stack.push(p);
    const markStart = this.redTouched.length;
    while (stack.length > 0) {
      const l = stack.pop();
      const v = l >> 1;
      const r = this.why[v];
      let lits;
      if (r >= 0) {
        const ofs = this.clauseOff[r];
        lits = this.clauseData.subarray(ofs, ofs + this.clauseLen[r]);
      } else if (r < -1) {
        this.redBin[0] = l ^ 1;
        this.redBin[1] = -1 - r;
        lits = this.redBin;
      } else {
        for (let i = markStart; i < this.redTouched.length; i++) {
          this.mark2[this.redTouched[i]] = 0;
        }
        this.redTouched.length = markStart;
        return false;
      }
      for (let i = 1; i < lits.length; i++) {
        const q = lits[i];
        const qv = q >> 1;
        if (!this.mark2[qv] && this.lvl[qv] > 0) {
          if (
            this.why[qv] !== -1 &&
            ((1 << (this.lvl[qv] & 31)) & abstract) !== 0
          ) {
            this.mark2[qv] = 1;
            this.redTouched.push(qv);
            stack.push(q);
          } else {
            for (let i = markStart; i < this.redTouched.length; i++) {
              this.mark2[this.redTouched[i]] = 0;
            }
            this.redTouched.length = markStart;
            return false;
          }
        }
      }
    }
    return true;
  }

  pruneLearnt() {
    // Glucose-style: protect glue clauses (LBD <= 2); among the rest keep
    // the more active half, capping the total kept near 2500. Locked
    // clauses (reasons for current assignments) are never dropped.
    const ids = this.learnt;
    if (ids.length === 0) return;
    const locked = new Set();
    for (let i = 0; i < this.trail.length; i++) {
      const r = this.why[this.trail[i] >> 1];
      if (r >= 0) locked.add(r);
    }
    const removable = [];
    const keep = [];
    for (const id of ids) {
      if (locked.has(id) || this.clauseLen[id] <= 2 || this.clauseLbd[id] <= 2) {
        keep.push(id);
      } else removable.push(id);
    }
    removable.sort((a, b) => this.clauseAct[b] - this.clauseAct[a]);
    const keepFromRemovable = Math.max(
      0,
      Math.min(removable.length >> 1, 2500 - keep.length),
    );
    for (let i = 0; i < removable.length; i++) {
      if (i < keepFromRemovable) keep.push(removable[i]);
      else this.killClause(removable[i]);
    }
    this.learnt = keep;
  }

  // Solve with a deterministic conflict budget.
  // Returns 'sat' | 'unsat' | 'unknown'.
  solve(conflictBudget) {
    if (!this.ok) return 'unsat';
    let confl = this.unitPropagate();
    if (confl) return 'unsat';
    let restarts = 0;
    let conflictsAtRestart = 0;
    const lbdRing = new Float64Array(50);
    let lbdRingPos = 0;
    let lbdRingSum = 0;
    let lbdRingCount = 0;
    let lbdGlobalSum = 0;
    let lbdGlobalCount = 0;
    let lastRestartTrail = 0;
    while (this.conflicts < conflictBudget) {
      confl = this.unitPropagate();
      if (confl) {
        this.conflicts++;
        if (this.depth() === 0) return 'unsat';
        const bt = this.analyzeConflict(confl);
        this.backtrack(bt);
        const learnt = this.scratch;
        if (learnt.length === 1) {
          if (!this.assignLit(learnt[0], -1)) return 'unsat';
        } else {
          const id = this.storeClause(learnt.slice(), true);
          this.clauseLbd[id] = this.lastLbd;
          this.watchClause(id);
          this.learnt.push(id);
          this.assignLit(learnt[0], id);
        }
        this.varBump *= 1 / 0.8;
        if (this.learnt.length > 3500) this.pruneLearnt();
        lbdGlobalSum += this.lastLbd;
        lbdGlobalCount++;
        if (lbdRingCount === 50) lbdRingSum -= lbdRing[lbdRingPos];
        else lbdRingCount++;
        lbdRing[lbdRingPos] = this.lastLbd;
        lbdRingSum += this.lastLbd;
        lbdRingPos = (lbdRingPos + 1) % 50;
        const sinceRestart = this.conflicts - conflictsAtRestart;
        const lbdRestart =
          lbdRingCount === 50 &&
          sinceRestart >= 50 &&
          (lbdRingSum / 50) * 0.8 > lbdGlobalSum / lbdGlobalCount &&
          this.trail.length <= lastRestartTrail;
        if (lbdRestart || sinceRestart >= 50) {
          this.backtrack(0);
          restarts++;
          conflictsAtRestart = this.conflicts;
          lastRestartTrail = this.trail.length;
          lbdRingCount = 0;
          lbdRingSum = 0;
          lbdRingPos = 0;
        }
      } else {
        let v = -1;
        while (this.heap.length > 0) {
          const cand = this.heapPopMax();
          if (this.assign[cand] === 0) {
            v = cand;
            break;
          }
          this.inHeap[cand] = 0;
        }
        if (v === -1) return 'sat';
        this.decisions++;
        this.pushLevel();
        const lit = 2 * v + (this.phase[v] ? 0 : 1);
        this.assignLit(lit, -1);
      }
    }
    this.backtrack(0);
    return 'unknown';
  }

  model() {
    const out = new Int8Array(this.nVars);
    for (let v = 0; v < this.nVars; v++) out[v] = this.assign[v];
    return out;
  }
}

// ---------------------------------------------------------------------------
// Start-position SAT encoding of one puzzle. Variables: one per cell
// (index y*width + x), then one per feasible start position of every block
// of every line. Clauses per line: each block starts exactly once
// (at-least-one + pairwise at-most-one), a start forces its cells filled
// and the neighbouring cells empty, consecutive blocks are ordered, and a
// filled cell must be covered by some block start. Any satisfying model
// restricted to the cell variables is a grid satisfying every clue.
// ---------------------------------------------------------------------------
function encodeSat(puz) {
  const { w, h } = puz;
  let nextVar = w * h;
  const freshVar = () => nextVar++;
  const lineStarts = [];
  const perLine = [];
  for (let li = 0; li < puz.nLines; li++) {
    const line = puz.autos[li];
    const n = li < h ? w : h;
    const blocks = line.blocks;
    const k = blocks.length;
    const starts = [];
    if (k > 0) {
      const suffix = new Array(k + 1).fill(0);
      for (let j = k - 1; j >= 0; j--) suffix[j] = suffix[j + 1] + blocks[j];
      let prefix = 0;
      for (let j = 0; j < k; j++) {
        const lo = prefix;
        const hi = n - (suffix[j] + (k - 1 - j));
        const d = new Map();
        for (let p = lo; p <= hi; p++) d.set(p, freshVar());
        starts.push(d);
        prefix += blocks[j] + 1;
      }
    }
    lineStarts.push(starts);
    perLine.push({ blocks, n, k });
  }
  const solver = new Cdcl(nextVar);
  const cellLit = (idx) => 2 * idx; // positive literal of the cell variable
  const addC = (lits) => {
    if (!solver.addClause(lits)) solver.ok = false;
  };
  for (let li = 0; li < puz.nLines; li++) {
    const { blocks, n, k } = perLine[li];
    const starts = lineStarts[li];
    const cellVarOf = (p) =>
      li < h ? li * w + p : p * w + (li - h);
    if (k === 0) {
      for (let p = 0; p < n; p++) addC([cellLit(cellVarOf(p)) ^ 1]);
      continue;
    }
    for (let j = 0; j < k; j++) {
      const entries = [...starts[j].entries()];
      const vs = entries.map(([, v]) => 2 * v);
      addC(vs); // at least one start
      for (let a = 0; a < vs.length; a++) {
        for (let b = a + 1; b < vs.length; b++) {
          addC([vs[a] ^ 1, vs[b] ^ 1]); // at most one start
        }
      }
      for (const [p, v] of entries) {
        const sv = 2 * v;
        for (let t = 0; t < blocks[j]; t++) {
          addC([sv ^ 1, cellLit(cellVarOf(p + t))]);
        }
        if (p > 0) addC([sv ^ 1, cellLit(cellVarOf(p - 1)) ^ 1]);
        if (p + blocks[j] < n) {
          addC([sv ^ 1, cellLit(cellVarOf(p + blocks[j])) ^ 1]);
        }
      }
      if (j + 1 < k) {
        const need = blocks[j] + 1;
        for (const [p, v] of entries) {
          for (const [q, u] of starts[j + 1].entries()) {
            if (q < p + need) addC([2 * v ^ 1, 2 * u ^ 1]);
          }
        }
      }
    }
    // A filled cell must be covered by a start of one of its blocks.
    const cover = Array.from({ length: n }, () => []);
    for (let j = 0; j < k; j++) {
      for (const [p, v] of starts[j].entries()) {
        for (let t = 0; t < blocks[j]; t++) cover[p + t].push(2 * v);
      }
    }
    for (let p = 0; p < n; p++) {
      addC([cellLit(cellVarOf(p)) ^ 1, ...cover[p]]);
    }
  }
  return solver;
}

// One SAT attempt on `puz` with a conflict budget. Returns a solved grid
// or null. The caller verifies the grid before trusting it.
function solveWithSat(puz, conflictBudget) {
  const solver = encodeSat(puz);
  if (!solver.ok) return { grid: null, used: 0 };
  const res = solver.solve(conflictBudget);
  const used = solver.conflicts;
  if (res !== 'sat') return { grid: null, used };
  const model = solver.model();
  const grid = new Int8Array(puz.w * puz.h);
  for (let i = 0; i < grid.length; i++) {
    grid[i] = model[i] > 0 ? ON : OFF;
  }
  return { grid, used };
}

// ---------------------------------------------------------------------------
// Reading puzzle.txt and writing solution.txt.
// ---------------------------------------------------------------------------
function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) =>
    l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number);
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

function gridText(w, h, grid) {
  const out = [];
  for (let y = 0; y < h; y++) {
    let row = '';
    for (let x = 0; x < w; x++) {
      row += grid[y * w + x] === ON ? '#' : '.';
    }
    out.push(row);
  }
  return out.join('\n') + '\n';
}

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const jobs = [];
for (const id of readdirSync(INPUT_DIR).sort()) {
  const { width, height, rows, cols } = readPuzzle(
    readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8'),
  );
  jobs.push({ id, width, height, puz: makePuzzle(width, height, rows, cols) });
}
// Pass 1: the pipeline solves every small and mid instance outright. The
// big tier gets propagation only, which fixes its partial grid (the SAT
// pass below takes it from there).
for (const job of jobs) {
  const area = job.width * job.height;
  if (area <= 2500) {
    const budget = { used: 0, limit: workLimit(job.width, job.height) };
    const { grid, solved } = solveFirstPass(job.puz, budget);
    job.grid = grid;
    job.solved = solved || gridSatisfies(job.puz, grid);
  } else {
    const grid = new Int8Array(area);
    propagate(job.puz, grid, null, null);
    job.grid = grid;
    job.solved = gridSatisfies(job.puz, grid);
  }
}
// Pass 2: SAT attempts on whatever is still unsolved, sharing one
// deterministic conflict pool. Mid-tier instances are cheap for SAT and
// go first; the big tier follows in ascending area order (smaller
// encodings search fastest), each with its own cap.
let satPool = 140000;
const unsolved = jobs.filter((j) => !j.solved);
const mid = unsolved
  .filter((j) => j.width * j.height <= 2500)
  .sort((a, b) => a.width * a.height - b.width * b.height);
const big = unsolved
  .filter((j) => j.width * j.height > 2500)
  .sort((a, b) => a.width * a.height - b.width * b.height);
for (const [group, cap] of [
  [mid, 30000],
  [big, 90000],
]) {
  for (const job of group) {
    if (satPool <= 0) break;
    const budget = Math.min(cap, satPool);
    const { grid, used } = solveWithSat(job.puz, budget);
    satPool -= used;
    if (grid && gridSatisfies(job.puz, grid)) {
      job.grid = grid;
      job.solved = true;
    }
  }
}
for (const job of jobs) {
  mkdirSync(join(OUTPUT_DIR, job.id), { recursive: true });
  writeFileSync(
    join(OUTPUT_DIR, job.id, 'solution.txt'),
    gridText(job.width, job.height, job.grid),
  );
}
