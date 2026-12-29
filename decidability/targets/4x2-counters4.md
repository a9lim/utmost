# (4, 2): T21, T10, T15 (counters4 lane, 2026-12-29)

Continues `4x2-counters3.md` on the binary counters T21 `1LB---_0RC0LD_0RD1RC_1LA0LB` (N),
T10 `0LA1LB_0RC1RB_1LA0RD_0RB---` (A) and T15 `0LB---_1RC0LC_0RD0LA_1LA0RC` (A). Scripts in
`../docket4x2/counters4/`. Marks: [ran], [hand], [read], [lean], [open], [dead].

## Collatz watch

Nothing.

## Log

### 1. T21 at the macro level: a potential over B0 moments [hand, ran]

- **Macro steps.** Call a configuration with `B` reading 0 a *B0 moment* and the head *home*;
  `u` is the tape right of home up to the last 1. Parse `u` into pairs from home: the counter
  region is the longest prefix of aligned `00`/`11` pairs, `G` the rest. Between B0 moments
  the machine does one of: an increment (home fixed, only the counter region changes); an
  eat step (`G` starts `01`: `0 1^l 0 -> 0^l 1 1`, done one cell at a time, home +1 each
  time, the new home just below the new `11`); an odd pass (`G` starts `10 0`: the set at
  `G[1..2]` and a left pass over the odd run below it, ending two or more cells below home,
  possibly deep into the junk left of home, `L`); the bad overflow is the odd pass with
  `G = 1` at the top. Increments keep `G`; everything else is a `G`-event.
- **`L` matters only through the pass type.** The odd pass ends at `h-2` (type a), past an
  even run of `L` (b, alignment kept) or past an odd run (c, alignment flipped, a new
  misaligned block `0 1 1` appears below `G`), recursively, or halts. Type c is rare (163 of
  ~16,000 events over 5,000 random starts) but real.
- **The potential `lam` (with lookahead on pending eats).** Parse `u` left to right from home:
  skip aligned pairs; at a `01` pair read the eat token `0 1^l 0`, count 1, and go on from the
  next cell *with the alignment reset there* (the post-eat grid); at a `10` pair stop and add
  the cells left to the top plus `c`. So `lam = #eat tokens before the first 10 + [10 reached]
  (|tail| + c)`. It does not look at `L`. By hand: increments keep it; eat steps keep it
  (the in-eat word `0 1^k 0 w` has the same value) and the last step drops it; the odd pass
  `100w' -> 011w'` drops it by at least 3 + c - 1 whatever the pass type, since every pass
  type leaves a pending eat whose post-eat word is a suffix of `w'`; eat (ii) `10 1^k 0 w`
  drops it; the bad overflow `1 -> 011` drops it from `1 + c` to 1.
- **The macro check [ran].** `counters4/t21phi.py`: at every B0 moment of 3,000 random starts
  (state, span 4-40, head anywhere) the triple `(lam, |u|, Cv)` (`|u|` cells from home to the
  top; `Cv` the counter region's complement value `sum (1-d_i) 2^i`) falls strictly in lex
  order from one B0 moment to the next, until the run halts (1,356) or enters the clean
  counter (1,644). With `c = 1` four steps tie on `lam` and rise in `|u|` (deep type-c passes
  after a bad overflow); with `c = 2`, 3, 4 none. So a rank exists at the macro level:
  `lam` pays for every event, `|u|` for each eat step, `Cv` for each increment.
- **What a per-step rank needs [hand].** Scan mode (`B0`, `C`) carries the current B0
  moment's triple, pass mode (`D`, `A`, `B1`) the next one's, then a mode bit (pass 1, scan
  0) and, in pass mode, the distance to the pass's end (strict on left frontier steps). Every
  turn is then strict: `C0 -> D` by the macro fall, the pass end by the mode bit. Per class:
  `lam` and `Cv` are rational in the right half (a weighted automaton reading from the far
  end carries the value for each parse phase; the left half's trailing-run parity picks the
  phase), `|u|` and `Cv` need the trailing run's length and `2^J` from the left, and in an
  odd pass the post-pass values depend on the pass type, a regular property of the left
  half (the outcome of a pass arriving from the right, computed left to right).

### 2. T21 closed: an ordinary rank over run-parsing sides [ran, lean]

- **The coordinator's suggestion, tried first [ran].** `decidability/docket4x2/runsides.py`
  (the easy lane's run-length sides, `4x2-easy.md` §4–5) with the hand closed set
  `counters3/sets/t21.ctr` in place of evtc's: with its default sides (left: 0-runs 1, 2, 3,
  even, odd and 1-runs one class; right: 0-runs one class and 1-runs 1, 2, 3, even, odd)
  `--sweep` finds a **complete ordinary rank, nothing exempt: 16 levels, 9 x 16 sides,
  2.9 s**. Over `t21.ctr2` with `0=1.2,1=1.2` on both sides another one (19 levels, 4.5 s).
  The other pairs tried leave 46 to 228 class transitions (`1.2` on both sides over `ctr`;
  `2.2`, `3.2` both sides; the default pair over `ctr2`; the mirrored default).
- **In Lean [lean].** `lean/Decidability/M4N2/Counters/T21.lean`: the emitted block (the
  command is in the module's header; it reproduces byte for byte through
  `runsides.py --closed ... --lean`), `decider`, `code_eq : machine.code = 4113703607` by
  `decide +kernel` (the code in `4x2-holes.tsv`), `decided` for `TM.ofCode 4 2 4113703607`.
  Root `lean/Counters3Batch.lean`, `lean_lib` at the end of `lakefile.toml`, row in
  `../data/4x2-counters3-proved.tsv`. `lockf -k .git/heavy-build.lock lake build
  Counters3Batch`: 13 jobs, 15 s wall, 2.3 GB peak resident; `T21.decided` on
  `[propext, Quot.sound]`.
- So the macro potential of §1 was not needed by the tool, though it says why a rank exists.
  What the 16 levels read is in §3 once I've looked.
