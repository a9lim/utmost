# Arbitrary-input survey (2026-12-24)

Reconnaissance of the decidability side: how many machines does each class
really contain, and which of them are hard on finite inputs? Nothing here is a
proof about a class. It sizes the work and shows what the hard machines look
like. The certificate format the survey's third rung produces is described in
[`certificates.md`](certificates.md).

## What was run

`utmost enum M N` counts one transition table per orbit of
`S_m × S_{n-1} × Z_2` (relabel states, relabel non-blank symbols, reflect the
tape). Every state is a possible start state under `DecidedBy`, so the whole
state group applies; the blank symbol is the only distinguished label.

`utmost survey M N` runs each orbit representative with at least one halt
transition from every start configuration up to a span, where a configuration
of span `L` is a state, `L` cells and a head among them, the cells being
exactly the hull of the head and the non-blank cells. Each run ends as one of:

- **halted**, with its step count;
- **no halt reachable**: no state with a halt transition is reachable from the
  start state in the state graph, so no tape can make it halt;
- **cycle**: the configuration repeats exactly;
- **translated cycle**: the head reaches a new extreme twice in the same state
  with the same tape behind it, so the run repeats shifted forever;
- **closed set**: the run enters a regular set of configurations that is closed
  under the step relation and contains no halting configuration. Each set is a
  `Mitm` certificate that passed, inside the survey, the same check the Lean
  kernel runs;
- **unresolved** at the step cap.

A machine is *open* if any of its runs is unresolved.

Closed sets are found per machine, when a run reaches the step cap outside the
sets already known:

1. the least closed set grown from the configuration the run has reached, among
   sets described by which windows of `w` cells may follow which, at the
   smallest `w` that avoids every halting transition (`--windows`);
2. failing that, once per machine, the greatest closed sets over a handful of
   fixed side automata, in both orientations: windows of depth 0 and up, and
   automata learned from the machine's halting behaviour on small
   configurations (`--experiments`). One side is fixed and the other derived.

```bash
utmost enum 2 3
utmost survey 2 3 --max-span 8 --max-steps 4000 --out open_2x3.tsv
utmost survey 4 2 --max-span 8 --max-steps 4000 --windows 0 --experiments 0 --out open_4x2.tsv
utmost survey 4 2 --max-span 8 --from open_4x2.tsv --out residue_4x2.tsv
```

`--windows 0 --experiments 0` turns the third rung off; `--from` re-surveys the
machines listed in an earlier output.

## Measurements

| Class | Orbits | Orbits with a halt | Max span | Runs | Open, first two rungs | Open, all rungs | Open at a raised cap |
|---|---:|---:|---:|---:|---:|---:|---:|
| `(2, 2)` | 1,681 | 625 | 10 | 7.0 × 10⁶ | 0 | 0 | 0 |
| `(3, 2)` | 403,361 | 153,929 | 10 | 2.6 × 10⁹ | 152 (span 8) | **0** | 0 |
| `(2, 3)` | 604,999 | 230,599 | 8 | 1.7 × 10¹⁰ | 1,061 (span 6) | 6 | **0** |
| `(4, 2)` | 145,577,049 | 55,958,553 | 8 | 2.6 × 10¹¹ | 109,518 | 107 | **44** |

The rung columns are at a 4,000-step cap. The last column re-runs the open
machines at a higher cap: 2,000,000 steps for `(2, 3)`, and 200,000 for
`(4, 2)` with two machines taken to 6,000,000.

- **`(3, 2)`**: all 2,600,784,384 start configurations of span at most 10 are
  classified.
- **`(2, 3)`**: all 17,146,880,442 start configurations of span at most 8 are
  classified. At the 4,000-step cap six machines keep 787 unresolved runs
  between them; all six are slow halters, listed below.
- **`(4, 2)`**: the first two rungs ran over the whole class on `jobe` (24
  cores, about nine minutes) and left 109,518 machines open. The third rung
  was then run on those. 44 machines remain; they are in
  [`data/4x2_open_span8.tsv`](data/4x2_open_span8.tsv).

The orbit counts are checked three ways in `cargo test --release` for `(2, 2)`,
`(2, 3)` and `(3, 2)`: orderly generation, brute-force minimality over every
table, and Burnside's lemma.

## What the classes look like

**`(2, 2)` is flat.** Every run of every machine is settled at spans up to 10,
and the slowest halting run grows quadratically (139 steps at span 10).

**`(3, 2)` has nothing left at span 10.** The last machine to fall was
`1LB---_1RC0LB_1RB1RA`, a bouncer that turns on the parity of a run of 1s. No
window of cells sees a parity, so growing a set from the run fails at every
window; a one-state left automaton with the right side derived from it
certifies it with five right states.

**`(2, 3)` has exponential halters and, at span 8, nothing else.** The six
machines open at the 4,000-step cap, with their slowest halting run at spans 1
to 8:

| Machine | Slowest run by span | Factor |
|---|---|---:|
| `1LA0RA1LB_2RA0RB---` | 1, 12, 95, 514, 2373, 10184, 42187, 171726 | 4 |
| `---0LA1RB_2RB1LA0LB` | 2, 15, 68, 269, 1050, 4139, 16448, 65625 | 4 |
| `1LB---2RA_1RA2LB1RB` | 29, 70, 135, 215, 757, 2870, 11191, 44216 | 4 |
| `1LA1RB---_1LB2LA0RB` | 1, 4, 17, 78, 331, 1352, 5445, 21826 | 4 |
| `1LA---2RB_1LB2LA0RB` | 1, 6, 17, 76, 327, 1346, 5437, 21816 | 4 |
| `1LA0RB1LB_2RA0RA---` | 14, 45, 168, 375, 1042, 2049, 5084, 9483 | 2 |

The first of them runs a marker back and forth across a blank stretch that
doubles each time the marker consumes one `1` of a unary block, and halts when
the block is gone: from `A:21ᵏ[2]` it leaves `5·2ᵏ − 4` ones. Its tape use is
exponential in the input length, so no bounded-space argument reaches it.

**`(4, 2)` leaves 44 machines, and none of them looks Collatz-like.** Run from
one unresolved start for 300,000 steps:

- 41 grow in span like `√t` with a periodic tape between sweeps (periods 1 to
  5): bouncers. Three of them, each from the blank tape:

  ```text
  ---1LB_0LC1LA_1LD0RD_1RC1RB   t=299637   ..1..1..1..1..1..1..1..1..1..1..1..1..1..1..1..1C
  1LB---_1RC0RB_1LD1LC_1RB0LA   t=299722   ...1...1...1...1...1...1...1...1...1...1...1...1C
  ---0LB_1RC1LD_1LA0RB_1RC0LC   t=299593   .11.1.11.1.11.1.11.1.11.1.11.1.11.1.11.1.11.1.11.1C
  ```

- 3 grow like `log t`: counters.

  ```text
  0LB---_1RC0LC_0RD0LA_1LA0RC   t=278483   B.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1..1
  ```

One more machine looked open and was not: `---0LB_1LC0LA_0LD0LC_1RD1RB` halts
from `B:[0]1…101` in 149, 1174, 10083, 89300, 799345 steps at spans 4 to 8, a
factor of nine per cell. `(4, 2)` has exponential halters too.

The 41 are open because their closed sets need something the automata tried
here lack, most likely a count modulo the tape's period held on both sides at
once. That is a limit of the search, not evidence of difficulty.

**All 44 are settled at span 8 (later the same day).** A search for the fixed
side automaton (`utmost closed --search`, described in
[`certificates.md`](certificates.md)) certifies the example start of 43 of
them with 2 to 10 states, and the 44th, `0LB---_0RC0LC_1LA0RD_0RB1RD`, has a
least closed set at window 11. With those two sources as a further rung, every
one of the 44 × 4,608 start configurations of span at most 8 gets a verdict
within 200,000 steps: 41,805 runs end in a checked closed set, on 1 to 31
certificates per machine, and none is unresolved. Per-machine sizes are in
[`data/4x2_open_span8_search.tsv`](data/4x2_open_span8_search.tsv), written by
`cargo run --release --example search_open`. The rung is not in
`utmost survey` yet, so the table above still shows 44.

**Span 10 was run once for `(4, 2)`, and will not be widened.** With all three
rungs at a 4,000-step cap, `jobe` classified 1,260,634,281,984 start
configurations of span at most 10: 792,997,712,870 halt, 215,874,560,000
cannot reach a halting state, 61,081,380,357 cycle, 190,060,309,035 are
translated cycles, 620,076,689 end in a closed set, and 243,033 are
unresolved, on 153 machines
([`data/4x2_open_span10.tsv`](data/4x2_open_span10.tsv)). The side-automaton
search was then tried on one unresolved start of each and stopped after 150
machines: 101 certified, 49 not
([`data/4x2_open_span10_search_partial.tsv`](data/4x2_open_span10_search_partial.tsv)).
"Not" means that no side automaton of up to 10 states and no least closed set
up to window 12 contains that start. Any of the 49 may be a slow halter, as
the nine-fold machine was at span 8; which are is not known. A wider span or a
longer search adds rows of this kind without saying why a machine does what
it does, so these machines are being studied by hand instead
([`targets/4x2.md`](targets/4x2.md)).

**`(2, 3)`: one closed set per machine that catches every small run.** A
decider needs more than a verdict per run: one closed set for the machine,
with every configuration outside it halting or entering it
([`certificates.md`](certificates.md)). `utmost decide 2 3` looks for the
smallest such set that works on all start configurations up to span 6. At a
4,000-step cap one candidate works for 230,541 of the 230,599 machines: for
44,728 the empty set (everything halts), and for 80,840 some run starts
outside the set and enters it later. Of the other 58, 32 are settled at a
200,000-step cap with more candidates, and the last 26 by joining several
closed sets. The largest side automaton in the first pass has 256 states.

## What this does not show

- A machine with no open run up to span 8 or 10 can still misbehave on longer
  inputs. Nothing above is a statement about all finite tapes, so no class is
  decided by it.
- "Classified" means each run got a verdict. Cycle and translated-cycle
  verdicts come from the simulator's detectors and are not certificates in the
  Lean sense; closed-set verdicts are.
- The step caps were set by hand. A run that halts after the cap counts as
  open, as the nine-fold machine did at 200,000 steps.
- The `(4, 2)` reading is by eye over one run per machine. It finds no
  irregular growth among 44 machines at span 8; it does not exclude a
  Collatz-like machine that needs a longer input to show itself.

## Where it points

At span 8 every run of a `(2, 3)` machine that does not halt ends in a cycle,
a translated cycle or a closed regular set this search finds. That does not
make the halting sets regular: for four of the six exponential machines they
are not ([`halters/README.md`](halters/README.md)). What a decider needs is a
closed set that every non-halting run falls into and a rank that falls outside
it, and the six machines rule out any rank that is linear in the tape.
[`certificates.md`](certificates.md) describes the rank that works and the
kernel-checked proofs for the six.

The surveys have done what surveys can do. They sized the classes and showed
which machines are hard; they do not say why, and they prove nothing about a
class. The work from here is argument: structural theorems for families of
machines, and hand analysis of the hard ones.
