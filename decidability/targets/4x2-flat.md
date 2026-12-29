# (4, 2): how much is "only the frontier", and the bounded frontiers (2026-12-28)

The flat lane. Two pieces: (1) the exempt-frontier survey of the A-sides lane
(`4x2-aside2.md` §6, `../data/4x2-aside-exempt.tsv`) run on the 42 N and 11 T
holes of `../data/4x2-holes-left.tsv`; (2) a proof of `hE` of
`machineDecidedBy_of_rank_exempt` (`lean/Utmost/Exempt.lean`) for a machine
whose frontier visits stay small and flat, starting from the aside lane's kind
2 machine `---0LB_1LB0LC_1LA0RD_1RD1RC` (R visits 2, 2, 2, 3 at L = 6 to 12).
The frontier lane (`4x2-frontier.md`) takes the counters and movers, whose
visits grow with the input.

Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/flat/` on the Mac,
`~/scratch/flat` on jobe.

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean],
[open], [dead].

## Collatz watch

(none met yet)

## Log

### 1. The survey on N and T: 25 of 53 rank with a frontier exempt [ran]

`tcsweep.py` (`docket4x2/aside/`) over each machine's evtc closed set
(`docket4x2/evtc.py`, default runs 400, span 10, steps 20,000, seed 1),
`--sweep`, 20 s, with `--exempt 'ABCD:.*[0]'`, `'ABCD:[0].*'`, both; then
`fvp.c` (`docket4x2/halters/`, cap 20,000) at L = 6, 8, 10, 12 on every
machine that ranks with any of the three. jobe, 4 processes, about 15
minutes wall. Per machine: `../data/4x2-nt-exempt.tsv`.

- **25 of the 53 rank** (18 of the 42 N, 7 of the 11 T): 8 with the right
  frontier exempt (and with both), 4 with the left (and both), 13 only with
  both. With the 43 of the 55 A/AT holes (`4x2-aside-exempt.tsv`), **68 of
  the 108 holes reduce to `hE`.**
- 13 N machines are `noclosed`: their evtc set fails the closure check
  (the translated cyclers it found do not close up), so no rank was tried;
  a learnt closed set (the everywhere lane's) is what those need first. The
  other 15 leave 2 to 4,343 transitions.
- Halters H1 (`---0LB_1LC1LB_1RD0RA_1LB0RC`) and H4
  (`0LB---_1LC1LB_1RD0RD_1LA1RC`) are among the both-only 13, as in
  `4x2-halters.md` §1.
- Visits small and flat on the side that matters: `---1LB_0RC1RD_1RB0LC_1LA0LD`
  (T, both; L 6 throughout, R 1, 2, 2, 2), `---1LB_0RC1RD_1RB1RC_1LA0LD` (T,
  both; L 5, R 2, 2, 2, 3), `---0LB_1LC1RD_1RD1LD_1LA0RB` (N, both; L 4, R 2,
  3, 3, 4), `1LA0LB_0LC---_0RA1RD_0RD0RC` (T, right alone; L 0, R 4, 7, 7, 7),
  `1LA1LB_1RC0RC_1LD0RB_0LA---` (N, both; L 1, R 5, 6, 6, 7),
  `1LB---_1RC0LD_1LD0RD_1LA0RC` (N, right alone; R 8 throughout),
  `---0LB_1RB0RC_1LD1RC_0LB0LA` (N, right alone; R 12, 13, 15, 16, growing).
  Growing like counters: `---0LB_1RC1LC_1RD1LA_1LB0RD` R 16, 32, 32, 64 and
  `0LA0LB_1RB0RC_0RD---_1LA0RB` R 2, 4, 8, 12, among others.

### 2. Kind 2, `---0LB_1LB0LC_1LA0RD_1RD1RC`: what bounds the extensions [ran, hand]

Probe sources in `../docket4x2/flat/` (copied from the scratchpad; the N/T evtc sets come from `evtc.py`): `ext.c`/`ext2.c` (extension counts per run,
stopping at the gliders and at the right cycler `C:.*111[0]`), `gext.c`
(every left half with C on the right blank), `climb.c` (hill-climbing starts
for the most extensions), `tr3.py`/`tr4.py` (turns), `round.py`/`wgraph.py`
(one round with a given left half), `desc/desc.py` (a Descent check over
hand-built side automata, with bad cycles printed).

- **Only C reaches the right frontier after the first step.** Every write
  by a left-moving step has a 1 within two cells to its right, so A and B
  are on the right frontier only in a start configuration; D there is the
  glider `D:.*[0]` (in N); C there is the extension (`C0 -> 1LA`), and
  with `111` to its left it is the period-7 cycler of the evtc set (in N).
  So `hE` is about the configurations `C:.*w[0]` outside the cycler.
- **At most 3 extensions a run** outside N: every left half up to 16 cells
  with C on the right blank (`gext`: 1, 2 or 3 extensions, the 3s all
  ending in the D glider), every start of span up to 14, 300,000 random of
  span 40, and hill-climbing on spans 40 and 100 (`climb`, 4 seeds of
  100,000 tries) never get a fourth.
- **The second extension is structured.** At the first extension the left
  half is anything; at the second its tail after the last `00` is a no-`00`
  word ending in `1011`, `1101` or `0101` (`lh.c`, 989 and 4,332 distinct
  left halves); at the third, `0^k 111011`. From `[X 00] T C[0]` with `T`
  a no-`00` word, the next extension's tail is `11101` or `111011` (two
  rare others), and `111011` goes to the glider (`tmap.py`).
- **Tokens.** Every step of A, B and C writes the complement of what it
  reads; only `D1 -> 1RC` keeps a 1. The right sweep (D/C) parses `0 | 11`
  left to right (writing `1 | 10`) and turns at `10`; the extension is the
  turn whose 0 is the blank. The left sweep (B/C/A) parses `0 | 101` right
  to left (complementing) and turns at `11`, halts at `001`. So a right sweep
  passes the output of the left sweep before it only if that left sweep
  read an even number of `0` tokens and nothing else, and `111` is a wall no
  left sweep passes.
- **Right halves at right turns** after the first extension all match
  `0(1|010)*01(1|01|001)*` (7,704 distinct, random span 40): the last left
  sweep's output, then older cells with no `000`.
- **Window abstractions fail here as they did for the aside lane** (`desc.py`
  with exact-up-to-8 windows on both sides, plus the left and right sweep
  outcome monoids: 2.1M classes, 7 bad components). The shortest bad cycle
  is an extension, rounds that re-enter the trail of zeros, and a second
  extension landing in the first one's class: the abstraction lets a long
  left half shrink to an exact 8-cell one when cells are popped, so the
  growing trail of zeros the front leaves behind (which is what separates
  the first epoch from the second) is forgotten. [dead in that form]

What a proof needs is a regular set Q2 of configurations, closed under the
machine outside N, holding every configuration right after an extension,
then Q3 closed and holding everything after an extension from Q2, and Q4
with no extension outside N; g = 3 minus the level is then a Descent count.
Next try: compute Q2, Q3, Q4 by abstract regular model checking (forward
images of DFAs over configuration words, widened by merging states with the
same k-step future), then read side automata off the DFAs.

### 3. Cheap routes to `hE`, tried on all 68 and dead [ran]

- **Quick-halting exemptions (H3's route).** `hsx.py` on the 25 N/T machines
  that rank (the aside lane ran it on its 43): every frontier pattern of up to
  6 known cells whose configurations halt within 100 steps without reading a
  free cell, exempt on the left, right or both. No machine ranks (fewest class
  transitions left: 9 for `0LA1LB_1RC1LA_1RD0RB_1LB---`). [dead]
- **Settling exemptions** (`hsx2.py`): the same, with entering the evtc set
  counted as settling (patterns `.*u[x]v` and `u[x]v.*` matched on known
  cells), windows of up to 8 cells and 400 steps, on 17 near misses. No rank;
  the larger product automata leave more transitions. [dead]
- **Window Descent** (`desc/desc_gen.py`, generic `Utmost/Descent.lean` check
  in Python): side automata = the evtc patterns tracked exactly (a trie for
  exact halves, a suffix window for `.*u`) times windows `Win(K, J)`, `K + J`
  up to 4, marked = frontier outside N. Every one of the 68 has a bad
  component (`dg_batch.out`). [dead at these sizes]
- **Is the count of remaining visits regular?** For kind 2, `f(u, q, s, v)`,
  the number of extensions left before N or a halt, tabulated exactly on all
  `u`, `v` up to 11 and 7 cells (`ftab.c`): 16, 34, 69, 93 distinct rows for
  `u` of 6, 8, 10, 11 cells and linear rank 16, 34, 56, 73. Neither the
  Myhill-Nerode count nor the rational rank settles, so no exact level exists
  over finite side automata or as a rational series: any certificate for kind
  2 has to overestimate, like H2's in the frontier lane. [ran]
- **The right end alone does not bound it.** Tracking the last `K` cells
  exactly and letting the left part re-enter in phase D or C at will
  (`block.py`), kind 2 extends forever for every `K` up to 8: the bound of 3
  comes from what the left part can send back, not from the right end. [ran]
- **None of the 68 has a regular remaining-visit count** (`ftab2.c`,
  `fscreen.out`; 45 of the 68 tabulated before I stopped it): distinct rows
  and columns of `f` on `u`, `v` of 6, 8, 10, 11 cells grow on every machine,
  the flat ones too (kind 2: rows 17, 36, 73, 100; `0LB---_1LC0RD_1LB0LA_1LC1RB`,
  at most 3 visits: rows 37, 133, 252, 431). So for these machines a class
  function `g` over finite side automata with `g` = remaining visits does not
  exist; a Descent certificate has to overestimate, which means finding the
  invariant by hand. [ran]

### 4. Kind 2 as two stacks of tokens [hand]

The structure a hand proof would start from. Write both halves nearest-first. A
left-moving step pops the left half and pushes the right half; a right-moving
step the reverse.

- **Runs.** Only `C` changes direction. A *left run* begins with `C0` (pushes
  1 onto the right half) and then repeats units: `A` pops 1 (pushes 0), `B`
  pops `0^a 1` (pushes `1^a 0`), `C` pops 0 (pushes 1, next unit) or 1 (the
  turn). `A` popping 0 halts. A *right run* begins with the turn `C1` (pushes
  0 onto the left half) and pops tokens from `D`: `0` (pushes 1), `1 1`
  (pushes `1 0`), until `D1 C0` (`1 0`, pushes 1), where the next left run
  starts; `C` on the blank is the extension, `D` on the blank the glider.
- **What a left run leaves on the right.** A left run of `k` units with `B`
  reading `a_1 .. a_k` zeros leaves the right half
  `(0 1^{a_k} 0 1) ... (0 1^{a_1} 0 1) R_old`. No block has `000`, and each
  ends in 1, so a right half that has once been blank never holds `000` again:
  after the first extension no right half has `000` (the [ran] fact of §2).
- **What a right run leaves on the left.** A right run popping
  `x_1 .. x_r (1 0)` with `x` in `{0, 11}` leaves the left half
  `1 τ(x_r) .. τ(x_1) 0 L_old` with `τ(0) = 1`, `τ(11) = 01`: no `00` inside
  the layer, so a `00` in the left half sits where a right run began. That is
  the "tail after the last 00 has no 00" of §2.
- **A right run passes at most one block.** From `D` it passes
  `0 1^a 0 1` exactly when `a` is even, and ends there in phase `C`, which turns
  on the `0` that starts any further block. So an extension needs the left run
  before it to be one unit with `a` even, and the older right half
  `R_old` to parse from `C` to the end, `R_old` in `(1 0* 1)*`.
- **A left run passes a right-run layer** `1 t_1 .. t_r 0` (tokens `1`, `01`)
  only if every second token is `01`; `B` takes the odd ones, `C` turns on a
  `1` in even position. At the layer's `0`, phase `C` goes to `A` on the
  older left half (halting on a 0) and phase `B` continues into it.

So kind 2 is a pair of token stacks exchanging layers through two transducers,
the same kind of object as H4's word system (`4x2-h4.md`), and the bound of 3
extensions should come from a parity argument on the layers: the layer
under an extension has to be a single even block, and every later extension
has to pass all of the material the earlier ones left. That argument is not
made yet. [open]
