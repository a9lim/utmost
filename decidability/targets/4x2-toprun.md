# (4, 2): groups T and AT, the visits on tails (2026-12-28)

The 81 holes of groups T (23) and AT (58) in `../data/4x2-holes-groups.tsv`:
83 open sides of `../data/4x2-tailsfree-pass.tsv`, less the 25 of
`../data/4x2-lex-pass.tsv`. Each passes the walk family's W and A with the
tails left free; what it lacks is that a visit on a tail ends. The starting
point is `4x2-rounds.md` sections 7 to 9 (ExtentLex, what is left of its
111 sides) and its untested idea, a top-run component. Scratch is in the
session scratchpad, `toprun/` (`sides.tsv`: machine, side, group).

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean.

## Log

### 1. Learnt classes labelled by growth: the precision the table lacked [ran]

On `---0LB_1LA0LC_1RC0RD_1LB1RC` L (real growth 0 before a later sub-visit
on 400 tails, `classify.py`), Extent fails at every K with "a sub-visit
after unbounded growth": `A:101|1 -> B:010|1`, because `A` on `1 X` visits
`B` on `X` and, back in `D`, `B` again on what that left, so in the table
the growth of `A` is at least twice that of `B`, and `B`'s at least `A`'s
(through `B` on `0 Y`, which visits `A` on `Y`): any positive growth on the
cycle compounds to the cap. Really `B` on `0 1 ...` comes back in `D` with
growth 0 or 1, and when 1, the second `B` does not grow. A hand class
automaton ("all 1s" against "has a 0") does not separate them.

`learn_dfa` labels a suffix by the states its visits come back in, not by
how much they grow. With the label (return state, growth) for each
left-entered state (`glearn.py`, scratch; otherwise RPNI as in
`extcert.learn_dfa`), 300 sampled tails, depth 1: 23 classes, and
**Extent's own check passes at K = 3, sim 3**, no weights, no second
stratum. So on this side the obstacle was only that the classes did not
see growth.

Over all 83 sides, depth 1 only (labels of the visits on the suffix, not of
the words they leave), K = 3 and 5, sim 3 and 0, weights none, 0s or 1s,
6 s a candidate (`gsweep.py`, 10 minutes on the Mac, 6 processes): **5
sides, 4 machines** pass Extent's own check:

| side | classes | K | sim |
|---|---|---|---|
| `---0LB_1LA0LC_1RC0RD_1LB1RC` L and R | 23, 17 | 3 | 3 |
| `0LA0RB_0RC0RD_1RB1LA_1LB---` R | 9 | 3 | 3 |
| `0LA0RB_0RC1LA_1RB0RD_1LC---` R | 9 | 3 | 3 |
| `1LA0RB_0RC0RA_0LD1RB_1LC---` R (real growth 7) | 31 | 3 | 3 |

The failures: on 40-odd sides every candidate times out (the learnt DFAs
have 50 to 85 classes, and extcert's table at K = 3 over 85 classes takes
more than 100 s), on most of the rest "not closed" or "a sub-visit after
unbounded growth". Coarser labels (growth capped at 2, at 1, sign only, or
none, which is `learn_dfa`) on `---0LB_0LC1LB_1LA0RD_1RD1RC` R give 77,
63, 52 classes and time out alike: the sampled tails are diverse, and
RPNI's greedy merge keeps many classes. Depth 2 (labels of the words left
too) gives 115 to 182 classes and is not closed on 300 tails.

### 2. What the visits on tails look like, by number [ran]

`gsurvey.py`: the first 300 tails of each of the 83 sides, every
left-entered state, visits that come back within 100,000 steps. Most
growth of a whole visit, most depth past the word's extent, most sub-visits
one cell makes: total growth 1 or 2 on 41 sides, 3 to 5 on 19, 6 to 36 on
23; a cell makes at most 2 sub-visits on 50 sides, 3 on 23, 4 to 6 on 10.
So most visits are carries (the word lengthens by a cell or two at its far
end) and the cell process is short.

### 3. Rank certificates over refined side automata (the N lane's route) [ran]

The N lane (`4x2-neither.md` section 3, on its branch) added
`utmost rank SPEC --refine PATTERN`: the closed set over the product of its
side automata and a pattern's, and a rank over that, an ordinary Mitm and
rank certificate that the class run takes as `certs=`, no new Lean. Copied
`src/rank_cmd.rs` from that worktree (the only file that differs) and built
it here. Patterns from the tails of each machine's T side (`rankpat.py`):
the commonest periodic top runs and periodic stretches of the first 300
tails, in tape order on the side the visits go to (`A:(rev b)*[.]` for L,
`A:[.](b)*` for R), alone and as a top run over a body.

First 12 machines, up to 10 patterns each, 15 s a pattern: **0 pass**,
every one "no rank found" at the time limit, among them
`---0LB_1LA0LC_1RC0RD_1LB1RC`, which section 1's classes decide. The N
lane's machines are bouncers over their input, where a rank counts sweeps;
here the rank would have to count the work left in a counter (a carry that
runs through a word the length of the counter), which a small weighted
automaton found by search does not. Not pursued further on the Mac.

### 4. In Lean: the four of section 1 [lean, kernel]

`docket4x2/growcert.py` is the generator (`learn`, the growth-labelled
RPNI; `--search`, `--emit`, `--proved`), `../data/4x2-grow-pass.tsv` the
pass list (one side a machine, extcert's eight columns), and
`../data/4x2-grow-proved.tsv` the theorems for the next fold-in. The
certificates are plain Extent certificates (`Generated.ExtentGrow.Part<p>`,
`Utmost.Extent.decide`, `Extent.decided`), so nothing new in Lean and no
chunk invalidated. `lake build ExtentGrowBatch`: 2 parts, 10 s and 18 s on
the Mac. `#print axioms` on `g1_decided` to `g4_decided`: `propext`,
`Quot.sound`.
