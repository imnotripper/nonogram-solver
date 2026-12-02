// Nonogram solver — line-solve (DP) + probing + placement branching search.
// Node 22, stdlib only, fully deterministic: fixed iteration order, no clock,
// no randomness. One run answers a whole set of 10 puzzles within the 60 s wall.
//
// Algorithm
//   1. Line solver: prefix/suffix DP over each row/column computes, for every
//      cell, whether it can be filled / can be empty in some completion of the
//      line. Cells forced one way in all completions are fixed. Also counts
//      the number of completions (capped) for choosing the most constrained line.
//   2. Propagation: worklist over rows/columns to a fixpoint.
//   3. Probing: on the most constrained line, try each unknown cell both ways;
//      a contradiction proves the opposite value.
//   4. Branching: enumerate the placements of the most constrained line and
//      recurse (depth-first). Deterministic node budget bounds the work by
//      size, never by the clock, so two runs write identical bytes.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

// Deterministic work budgets (counts of search nodes / trial propagations).
// Env overrides exist only for local tuning; the graded run uses defaults.
const MAX_NODES_PER_PUZZLE = Number(process.env.NONO_MAX_NODES ?? 600);
const MAX_TRIALS_PER_PUZZLE = Number(process.env.NONO_MAX_TRIALS ?? 200);
const MAX_PLACEMENTS_BRANCH = 96;
const COUNT_CAP = 100000;
// Whole-set node budget: the 60 s wall covers all 10 puzzles, so the run
// must never spend its whole allowance on one hard puzzle.
const RUN_MAX_NODES = Number(process.env.NONO_RUN_MAX_NODES ?? 2000);
const RUN_BUDGET = { nodes: 0 };

// Reused DP scratch tables (largest line: 70 cells, <= 40 blocks).
// solveLine calls are sequential, never nested, so one shared set is safe.
const SCRATCH_N = 72;
const SCRATCH_K = 42;
const SCRATCH_W = SCRATCH_K + 1;
const SCRATCH_SIZE = (SCRATCH_N + 1) * SCRATCH_W;
const SCR_A = new Uint8Array(SCRATCH_SIZE);
const SCR_P = new Uint8Array(SCRATCH_SIZE);
const SCR_B = new Uint8Array(SCRATCH_SIZE);
const SCR_S = new Uint8Array(SCRATCH_SIZE);
const SCR_C = new Float64Array(SCRATCH_SIZE);
const SCR_D = new Float64Array(SCRATCH_SIZE);
const SCR_PC = new Float64Array(SCRATCH_SIZE);

interface Puzzle {
  id: string;
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): { width: number; height: number; rows: number[][]; cols: number[][] } {
  const lines = text.split('\n');
  const dims = lines[0].trim().split(/\s+/).map(Number);
  const width = dims[0];
  const height = dims[1];
  const parseClue = (s: string | undefined): number[] => {
    if (s === undefined) return [];
    const t = s.trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows: number[][] = [];
  for (let r = 0; r < height; r++) rows.push(parseClue(lines[1 + r]));
  const cols: number[][] = [];
  for (let c = 0; c < width; c++) cols.push(parseClue(lines[1 + height + c]));
  return { width, height, rows, cols };
}

interface LineResult {
  feasible: boolean;
  // forced[i]: FILLED / EMPTY / null (both possible)
  forced: (number | null)[];
  placements: number; // number of completions, capped at COUNT_CAP
  // fillRatio[i]: fraction of completions with cell i filled, in [0,1], or -1 if unknown
  fillRatio: number[];
}

// Solve one line: cells[i] in {UNKNOWN, EMPTY, FILLED}, blocks = run lengths.
// mode 'forced': only forced cells. 'count': also counts completions.
// 'full': also computes per-cell fill ratios (costly; only for one chosen line).
function solveLine(cells: Int8Array, blocks: number[], mode: 'forced' | 'count' | 'full' = 'forced'): LineResult {
  const n = cells.length;
  const k = blocks.length;
  const canFill = new Uint8Array(n);
  const canEmpty = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    canFill[i] = cells[i] !== EMPTY ? 1 : 0;
    canEmpty[i] = cells[i] !== FILLED ? 1 : 0;
  }
  // badFill prefix sums: badFill[i+1]-badFill[i] = 1 if cell i cannot be filled.
  const badFill = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) badFill[i + 1] = badFill[i] + (canFill[i] ? 0 : 1);
  const rangeFillable = (s: number, e: number): boolean => badFill[e] - badFill[s] === 0;

  const W = k + 1;
  // Two prefix tables. A[i][j] (boundary-empty): first j blocks placed in
  // cells [0..i) with cell i-1 empty (or i==0) — the separator before a
  // block is enforced by A itself, so a block must end at i-2, not i-1.
  // P[i][j] (free): first j blocks placed in [0..i) with no constraint on
  // cell i-1 (it may be the end of block j-1). possEmpty needs P/S (a block
  // may end/start right next to the empty cell); possFill needs A/B (the
  // separator cells must be empty).
  // Tables live in reused scratch (stride SCRATCH_W); zero them each call.
  const A = SCR_A;
  const P = SCR_P;
  const at = (i: number, j: number) => i * SCRATCH_W + j;
  A.fill(0);
  P.fill(0);
  A[at(0, 0)] = 1;
  P[at(0, 0)] = 1;
  for (let i = 1; i <= n; i++) {
    A[at(i, 0)] = A[at(i - 1, 0)] && canEmpty[i - 1] ? 1 : 0;
    P[at(i, 0)] = P[at(i - 1, 0)] && canEmpty[i - 1] ? 1 : 0;
  }
  for (let j = 1; j <= k; j++) {
    const L = blocks[j - 1];
    for (let i = 1; i <= n; i++) {
      let va = 0;
      if (canEmpty[i - 1] && A[at(i - 1, j)]) va = 1;
      if (!va) {
        const s = i - 1 - L;
        if (s >= 0 && rangeFillable(s, s + L) && A[at(s, j - 1)]) va = 1;
      }
      A[at(i, j)] = va;
      let vp = 0;
      if (canEmpty[i - 1] && P[at(i - 1, j)]) vp = 1;
      if (!vp) {
        const s = i - L;
        if (s >= 0 && rangeFillable(s, i) && A[at(s, j - 1)]) vp = 1;
      }
      P[at(i, j)] = vp;
    }
  }
  // Suffix tables, mirror images of A and P.
  const B = SCR_B;
  const S = SCR_S;
  B.fill(0);
  S.fill(0);
  B[at(n, k)] = 1;
  S[at(n, k)] = 1;
  for (let i = n - 1; i >= 0; i--) {
    B[at(i, k)] = canEmpty[i] && B[at(i + 1, k)] ? 1 : 0;
    S[at(i, k)] = canEmpty[i] && S[at(i + 1, k)] ? 1 : 0;
  }
  for (let j = k - 1; j >= 0; j--) {
    const L = blocks[j];
    for (let i = n - 1; i >= 0; i--) {
      let vb = 0;
      if (canEmpty[i] && B[at(i + 1, j)]) vb = 1;
      if (!vb) {
        const st = i + 1;
        const e = st + L;
        if (e <= n && rangeFillable(st, e) && B[at(e, j + 1)]) vb = 1;
      }
      B[at(i, j)] = vb;
      let vs = 0;
      if (canEmpty[i] && S[at(i + 1, j)]) vs = 1;
      if (!vs) {
        const e = i + L;
        if (e <= n && rangeFillable(i, e) && B[at(e, j + 1)]) vs = 1;
      }
      S[at(i, j)] = vs;
    }
  }
  const feasible = P[at(n, k)] === 1;
  const forced: (number | null)[] = new Array(n).fill(null);
  const fillRatio: number[] = new Array(n).fill(-1);
  if (!feasible) return { feasible: false, forced, placements: 0, fillRatio };

  // Placement counts (capped) for MRV choice and fill ratios. Skipped in
  // 'forced' mode (propagation only needs forced cells).
  const C = mode === 'forced' ? null : SCR_C;
  if (C) {
    C.fill(0);
    C[at(0, 0)] = 1;
    for (let i = 1; i <= n; i++) C[at(i, 0)] = canEmpty[i - 1] ? C[at(i - 1, 0)] : 0;
    for (let j = 1; j <= k; j++) {
      const L = blocks[j - 1];
      for (let i = 1; i <= n; i++) {
        let v = 0;
        if (canEmpty[i - 1]) v += C[at(i - 1, j)];
        const s = i - 1 - L;
        if (s >= 0 && rangeFillable(s, s + L)) v += C[at(s, j - 1)];
        C[at(i, j)] = Math.min(v, COUNT_CAP);
      }
    }
  }
  // True total = placements with no constraint on the last cell (free prefix
  // counts PC, built on the boundary-empty counts C for the separator).
  let total = -1;
  if (C) {
    const PC = SCR_PC;
    PC.fill(0);
    PC[at(0, 0)] = 1;
    for (let i = 1; i <= n; i++) PC[at(i, 0)] = canEmpty[i - 1] ? PC[at(i - 1, 0)] : 0;
    for (let j = 1; j <= k; j++) {
      const L = blocks[j - 1];
      for (let i = 1; i <= n; i++) {
        let v = 0;
        if (canEmpty[i - 1]) v += PC[at(i - 1, j)];
        const s = i - L;
        if (s >= 0 && rangeFillable(s, i)) v += C[at(s, j - 1)];
        PC[at(i, j)] = Math.min(v, COUNT_CAP);
      }
    }
    total = PC[at(n, k)];
  }
  // Suffix counts: D[i][j] = ways to place blocks j..k-1 in [i..n) with cell i empty.
  const D = mode === 'full' ? SCR_D : null;
  if (D) {
    D.fill(0);
    D[at(n, k)] = 1;
    for (let i = n - 1; i >= 0; i--) D[at(i, k)] = canEmpty[i] ? D[at(i + 1, k)] : 0;
    for (let j = k - 1; j >= 0; j--) {
      const L = blocks[j];
      for (let i = n - 1; i >= 0; i--) {
        let v = 0;
        if (canEmpty[i]) v += D[at(i + 1, j)];
        const st = i + 1;
        const e = st + L;
        if (e <= n && rangeFillable(st, e)) v += D[at(e, j + 1)];
        D[at(i, j)] = Math.min(v, COUNT_CAP);
      }
    }
  }

  for (let p = 0; p < n; p++) {
    if (cells[p] !== UNKNOWN) {
      forced[p] = cells[p];
      fillRatio[p] = cells[p] === FILLED ? 1 : 0;
      continue;
    }
    let possFill = false;
    let possEmpty = false;
    // Possibly empty: some split of blocks around p, with a block allowed to
    // end/start right next to the empty cell (free tables P/S).
    if (canEmpty[p]) {
      for (let j = 0; j <= k; j++) {
        if (P[at(p, j)] && S[at(p + 1, j)]) { possEmpty = true; break; }
      }
    }
    // Possibly filled: some block covers p with feasible prefix/suffix.
    let fillWays = 0;
    for (let j = 0; j < k; j++) {
      const L = blocks[j];
      for (let s = p - L + 1; s <= p; s++) {
        if (s < 0) continue;
        const e = s + L;
        if (e > n) continue;
        if (!rangeFillable(s, e)) continue;
        if (A[at(s, j)] && B[at(e, j + 1)]) {
          possFill = true;
          const Cc = C;
          if (D && Cc) fillWays = Math.min(COUNT_CAP, fillWays + Cc[at(s, j)] * D[at(e, j + 1)]);
        }
      }
    }
    if (!possFill && !possEmpty) return { feasible: false, forced, placements: 0, fillRatio };
    if (possFill && !possEmpty) forced[p] = FILLED;
    else if (possEmpty && !possFill) forced[p] = EMPTY;
    if (mode === 'full' && total > 0) fillRatio[p] = Math.min(1, fillWays / total);
  }
  return { feasible: true, forced, placements: total, fillRatio };
}

// Enumerate all placements of a line consistent with known cells, as arrays of
// cell values (FILLED where a block sits, EMPTY elsewhere), capped at `cap`.
function enumeratePlacements(cells: Int8Array, blocks: number[], cap: number): Int8Array[] {
  const n = cells.length;
  const out: Int8Array[] = [];
  const cur = new Int8Array(n);
  const rec = (pos: number, bi: number): void => {
    if (out.length >= cap) return;
    if (bi === blocks.length) {
      for (let i = pos; i < n; i++) {
        if (cells[i] === FILLED) return;
        cur[i] = EMPTY;
      }
      out.push(Int8Array.from(cur));
      return;
    }
    const L = blocks[bi];
    // Remaining blocks need at least sum + gaps cells after this one.
    let rest = 0;
    for (let j = bi + 1; j < blocks.length; j++) rest += blocks[j] + 1;
    for (let s = pos; s + L + rest <= n; s++) {
      let ok = true;
      for (let i = pos; i < s; i++) if (cells[i] === FILLED) { ok = false; break; }
      if (!ok) break; // a forced filled cell before s can never be covered later
      for (let i = s; i < s + L; i++) if (cells[i] === EMPTY) { ok = false; break; }
      if (!ok) continue;
      if (s + L < n && cells[s + L] === FILLED) continue; // separator cell must be empty
      const saved = Int8Array.from(cur);
      for (let i = pos; i < s; i++) cur[i] = EMPTY;
      for (let i = s; i < s + L; i++) cur[i] = FILLED;
      rec(s + L + 1, bi + 1);
      cur.set(saved);
      if (out.length >= cap) return;
    }
  };
  rec(0, 0);
  return out;
}

class Solver {
  W: number;
  H: number;
  rows: number[][];
  cols: number[][];
  grid: Int8Array; // H*W, UNKNOWN/EMPTY/FILLED
  unknown: number;
  // Shared across all clones of one puzzle: deterministic work budget.
  budget: { nodes: number; trials: number };

  constructor(p: Puzzle) {
    this.W = p.width;
    this.H = p.height;
    this.rows = p.rows;
    this.cols = p.cols;
    this.grid = new Int8Array(this.W * this.H).fill(UNKNOWN);
    this.unknown = this.W * this.H;
    this.budget = { nodes: 0, trials: 0 };
  }

  clone(): Solver {
    const s = Object.create(Solver.prototype) as Solver;
    s.W = this.W; s.H = this.H; s.rows = this.rows; s.cols = this.cols;
    s.grid = Int8Array.from(this.grid);
    s.unknown = this.unknown;
    s.budget = this.budget; // shared: every descendant counts toward one budget
    return s;
  }

  copyFrom(o: Solver): void {
    this.grid.set(o.grid);
    this.unknown = o.unknown;
  }

  setCell(r: number, c: number, v: number): boolean {
    const idx = r * this.W + c;
    const old = this.grid[idx];
    if (old === v) return false;
    if (old !== UNKNOWN) return false; // contradiction handled by caller via check
    this.grid[idx] = v;
    this.unknown--;
    return true;
  }

  // Propagate to fixpoint. Returns 'solved' | 'stuck' | 'contradiction'.
  propagate(): string {
    const rowBuf = new Int8Array(Math.max(this.W, this.H));
    const dirtyRows = new Uint8Array(this.H).fill(1);
    const dirtyCols = new Uint8Array(this.W).fill(1);
    let work = true;
    while (work) {
      work = false;
      for (let r = 0; r < this.H; r++) {
        if (!dirtyRows[r]) continue;
        dirtyRows[r] = 0;
        for (let c = 0; c < this.W; c++) rowBuf[c] = this.grid[r * this.W + c];
        const res = solveLine(rowBuf.subarray(0, this.W), this.rows[r]);
        if (!res.feasible) return 'contradiction';
        for (let c = 0; c < this.W; c++) {
          const f = res.forced[c];
          if (f !== null && this.grid[r * this.W + c] === UNKNOWN) {
            this.grid[r * this.W + c] = f;
            this.unknown--;
            dirtyCols[c] = 1;
            work = true;
          }
        }
      }
      for (let c = 0; c < this.W; c++) {
        if (!dirtyCols[c]) continue;
        dirtyCols[c] = 0;
        for (let r = 0; r < this.H; r++) rowBuf[r] = this.grid[r * this.W + c];
        const res = solveLine(rowBuf.subarray(0, this.H), this.cols[c]);
        if (!res.feasible) return 'contradiction';
        for (let r = 0; r < this.H; r++) {
          const f = res.forced[r];
          if (f !== null && this.grid[r * this.W + c] === UNKNOWN) {
            this.grid[r * this.W + c] = f;
            this.unknown--;
            dirtyRows[r] = 1;
            work = true;
          }
        }
      }
    }
    return this.unknown === 0 ? 'solved' : 'stuck';
  }

  // Verify the full grid satisfies every clue (used before accepting a solution).
  verify(): boolean {
    for (let r = 0; r < this.H; r++) {
      if (!lineMatches(this.grid, r * this.W, 1, this.W, this.rows[r])) return false;
    }
    for (let c = 0; c < this.W; c++) {
      if (!lineMatches(this.grid, c, this.W, this.H, this.cols[c])) return false;
    }
    return true;
  }

  // Most constrained line (fewest placements > 1) among lines with unknowns.
  // Returns {isRow, index, placements, cells, blocks, fillRatio} or null.
  mostConstrainedLine(): { isRow: boolean; index: number; placements: number; cells: Int8Array; blocks: number[]; fillRatio: number[] } | null {
    let best: { isRow: boolean; index: number; placements: number; cells: Int8Array; blocks: number[]; fillRatio: number[] } | null = null;
    const buf = new Int8Array(Math.max(this.W, this.H));
    const consider = (isRow: boolean, index: number, len: number, blocks: number[]): void => {
      if (best !== null && best.placements <= 2) return;
      let hasUnknown = false;
      for (let i = 0; i < len; i++) if (buf[i] === UNKNOWN) { hasUnknown = true; break; }
      if (!hasUnknown) return;
      const res = solveLine(buf.subarray(0, len), blocks, 'count');
      if (!res.feasible) return;
      if (res.placements > 1 && (best === null || res.placements < best.placements)) {
        best = { isRow, index, placements: res.placements, cells: Int8Array.from(buf.subarray(0, len)), blocks, fillRatio: res.fillRatio.slice() };
      }
    };
    for (let r = 0; r < this.H; r++) {
      for (let c = 0; c < this.W; c++) buf[c] = this.grid[r * this.W + c];
      consider(true, r, this.W, this.rows[r]);
    }
    for (let c = 0; c < this.W; c++) {
      for (let r = 0; r < this.H; r++) buf[r] = this.grid[r * this.W + c];
      consider(false, c, this.H, this.cols[c]);
    }
    if (best) {
      // Re-solve just this one line in full mode for per-cell fill ratios.
      const full = solveLine(best.cells, best.blocks, 'full');
      if (full.feasible) best.fillRatio = full.fillRatio;
    }
    return best;
  }

  // One probing round on the most constrained line. Returns number of cells forced.
  probe(): number {
    const line = this.mostConstrainedLine();
    if (!line) return 0;
    let forcedCount = 0;
    // Try the most ambiguous cells first (fill ratio nearest 0.5).
    const order: number[] = [];
    for (let i = 0; i < line.cells.length; i++) {
      if (line.cells[i] === UNKNOWN) order.push(i);
    }
    order.sort((a, b) => Math.abs(line.fillRatio[a] - 0.5) - Math.abs(line.fillRatio[b] - 0.5));
    // Cap the probed cells per round: probing is the most expensive step.
    const capped = order.slice(0, 8);
    for (const i of capped) {
      if (this.budget.trials >= MAX_TRIALS_PER_PUZZLE) break;
      if (line.cells[i] !== UNKNOWN) continue;
      // Current grid may have changed since the line snapshot; re-check.
      const r = line.isRow ? line.index : i;
      const c = line.isRow ? i : line.index;
      if (this.grid[r * this.W + c] !== UNKNOWN) continue;
      for (const v of [FILLED, EMPTY]) {
        this.budget.trials++;
        const trial = this.clone();
        trial.grid[r * this.W + c] = v;
        trial.unknown--;
        const st = trial.propagate();
        if (st === 'contradiction') {
          const opposite = v === FILLED ? EMPTY : FILLED;
          this.grid[r * this.W + c] = opposite;
          this.unknown--;
          forcedCount++;
          break;
        }
        // If the trial solved the puzzle, adopt it wholesale.
        if (st === 'solved' && trial.verify()) {
          this.copyFrom(trial);
          return 1 + forcedCount;
        }
      }
      if (this.unknown === 0) break;
    }
    return forcedCount;
  }

  search(depth = 0): boolean {
    this.budget.nodes++;
    RUN_BUDGET.nodes++;
    if (this.budget.nodes > MAX_NODES_PER_PUZZLE || RUN_BUDGET.nodes > RUN_MAX_NODES) return false;
    let st = this.propagate();
    if (st === 'contradiction') return false;
    if (st === 'solved') return this.verify();
    // Probe only at the root: deep probing costs more than it saves.
    if (depth === 0) {
      const forced = this.probe();
      if (this.unknown === 0) return this.verify();
      if (forced > 0) {
        st = this.propagate();
        if (st === 'contradiction') return false;
        if (st === 'solved') return this.verify();
      }
      if (this.budget.nodes > MAX_NODES_PER_PUZZLE || RUN_BUDGET.nodes > RUN_MAX_NODES) return false;
    }
    if (this.unknown === 0) return this.verify();
    // Branch on the placements of the most constrained line.
    const line = this.mostConstrainedLine();
    if (!line) return false;
    if (line.placements > MAX_PLACEMENTS_BRANCH) {
      // Too many placements: branch on its most ambiguous single cell instead.
      let bi = -1;
      let bestScore = 2;
      for (let i = 0; i < line.cells.length; i++) {
        if (line.cells[i] !== UNKNOWN) continue;
        const s = Math.abs(line.fillRatio[i] - 0.5);
        if (s < bestScore) { bestScore = s; bi = i; }
      }
      if (bi < 0) return false;
      const r = line.isRow ? line.index : bi;
      const c = line.isRow ? bi : line.index;
      const first = line.fillRatio[bi] >= 0.5 ? FILLED : EMPTY;
      for (const v of [first, 1 - first]) {
        const child = this.clone();
        child.grid[r * this.W + c] = v;
        child.unknown--;
        if (child.search(depth + 1)) { this.copyFrom(child); return true; }
        if (this.budget.nodes > MAX_NODES_PER_PUZZLE || RUN_BUDGET.nodes > RUN_MAX_NODES) return false;
      }
      return false;
    }
    const placements = enumeratePlacements(line.cells, line.blocks, MAX_PLACEMENTS_BRANCH);
    for (const pl of placements) {
      const child = this.clone();
      for (let i = 0; i < pl.length; i++) {
        const r = line.isRow ? line.index : i;
        const c = line.isRow ? i : line.index;
        const idx = r * this.W + c;
        if (child.grid[idx] === UNKNOWN) {
          child.grid[idx] = pl[i];
          child.unknown--;
        } else if (child.grid[idx] !== pl[i]) {
          // Placement contradicts known cells (should not happen); skip it.
          continue;
        }
      }
      if (child.search(depth + 1)) { this.copyFrom(child); return true; }
      if (this.budget.nodes > MAX_NODES_PER_PUZZLE || RUN_BUDGET.nodes > RUN_MAX_NODES) return false;
    }
    return false;
  }

  render(): string {
    const lines: string[] = [];
    for (let r = 0; r < this.H; r++) {
      let s = '';
      for (let c = 0; c < this.W; c++) s += this.grid[r * this.W + c] === FILLED ? '#' : '.';
      lines.push(s);
    }
    return lines.join('\n') + '\n';
  }
}

function lineMatches(grid: Int8Array, start: number, step: number, len: number, blocks: number[]): boolean {
  let bi = 0;
  let run = 0;
  for (let i = 0; i < len; i++) {
    const v = grid[start + i * step];
    if (v === FILLED) run++;
    else {
      if (run > 0) {
        if (bi >= blocks.length || blocks[bi] !== run) return false;
        bi++;
        run = 0;
      }
    }
  }
  if (run > 0) {
    if (bi >= blocks.length || blocks[bi] !== run) return false;
    bi++;
  }
  return bi === blocks.length;
}

function main(): void {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  for (const id of ids) {
    const text = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
    const parsed = parsePuzzle(text);
    const puzzle: Puzzle = { id, ...parsed };
    const solver = new Solver(puzzle);
    const t0 = Date.now();
    let solved: boolean;
    let ok: boolean;
    if (process.env.NONO_PROP_ONLY) {
      const st = solver.propagate();
      solved = st === 'solved';
      ok = solved && solver.verify();
      if (process.env.NONO_DEBUG) {
        console.error(`${id} ${puzzle.width}x${puzzle.height} propagate-only state=${st} ms=${Date.now() - t0} unknown=${solver.unknown}`);
      }
    } else {
      solved = solver.search();
      ok = solved && solver.verify();
      if (process.env.NONO_DEBUG) {
        console.error(`${id} ${puzzle.width}x${puzzle.height} solved=${ok} ms=${Date.now() - t0} nodes=${solver.budget.nodes} trials=${solver.budget.trials} unknown=${solver.unknown}`);
      }
    }
    if (!ok) {
      // Fall back to the propagated partial grid (unknowns as empty) so the
      // answer is always in the stated format.
      const partial = new Solver(puzzle);
      partial.propagate();
      solver.grid.set(partial.grid);
      solver.unknown = partial.unknown;
    }
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), solver.render());
  }
}

main();
