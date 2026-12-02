[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/imnotripper/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/imnotripper/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

# Nonogram Solver

A from-scratch nonogram (paint-by-numbers) solver for the
[make.fun bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202).
One program answers a whole set of 10 puzzles in a single run, inside the
60-second wall, deterministically (two runs write identical bytes).

## How it works

`main.ts` (Node 22, stdlib only, nothing installed) solves each puzzle with:

1. **Line solver** — prefix/suffix dynamic programming over each row and
   column. Two DP tables per direction (boundary-empty and free) compute, for
   every cell, whether it can be filled or can be empty in some completion of
   the line; cells forced one way in all completions are fixed. The same DP
   counts completions (capped) to rank lines by constrainedness.
2. **Propagation** — a worklist over rows/columns drives the line solver to a
   fixpoint.
3. **Probing** — on the most constrained line, each ambiguous cell is tried
   both ways; a contradiction proves the opposite value.
4. **Search** — depth-first branching on the placements of the most
   constrained line (or, when a line has too many placements, on its most
   ambiguous single cell), with a deterministic node budget. Work is budgeted
   by size, never by the clock, so the output is reproducible.

Puzzles that resist search inside their budget are still answered with a
format-valid grid (the propagated partial grid), so every instance is always
answered in the stated format.

## Practice-set score

Scored locally with the kit's scorer on the published practice set
(`practice/` in the kit): **400,000** — solves 4 of 10 puzzles (the four
smallest, 22×17 to 30×24) in ~10 s total for the whole set, every instance
answered in format. The house baseline (line-guess 1.0.0) scores 200,000 on
the same set (solves 2 of 10). Winner bar: practice mean clearly above the
baseline with all 10 puzzles answered in format inside the wall — met. The
six larger puzzles (40–70 a side) resist line solving + the current search
budget and are answered with their propagated partial grids; cracking them
is the open iteration (stronger probing / incremental propagation).

## Run it

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

`main.ts` reads `/input/<id>/puzzle.txt` (or `$MAKEFUN_INPUT_DIR`) and writes
`/output/<id>/solution.txt` (or `$MAKEFUN_OUTPUT_DIR`): one line per row,
`#` for filled, `.` for empty.

## Licence

MIT — see [LICENSE](LICENSE).
