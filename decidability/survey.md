# Arbitrary-input survey (2026-12-24)

First reconnaissance of the decidability side: how many machines does each
class really contain, and how many of them are hard on finite inputs? Nothing
here is a proof. It sizes the work and shows what the hard machines look like.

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
- **unresolved** at the step cap.

A machine is *open* if any of its runs is unresolved. Open does not mean hard:
most open machines are bouncers that the two detectors cannot see.

```bash
utmost enum 2 3
utmost survey 2 3 --max-span 6 --max-steps 4000 --out open_2x3.tsv
utmost survey 4 2 --max-span 8 --max-steps 4000 --sample 500
```

## Measurements

| Class | Group order | Orbits | Orbits with a halt | Surveyed | Max span | Runs | Open machines |
|---|---:|---:|---:|---:|---:|---:|---:|
| `(2, 2)` | 4 | 1,681 | 625 | all | 10 | 7.0 × 10⁶ | **0** |
| `(3, 2)` | 12 | 403,361 | 153,929 | all | 8 | 5.3 × 10⁸ | **152** |
| `(2, 3)` | 8 | 604,999 | 230,599 | all | 6 | 1.5 × 10⁹ | **1,061** |
| `(4, 2)` | 48 | 145,577,049 | 55,958,553 | 1 in 500 (112,046) | 8 | 5.2 × 10⁸ | **239** in the sample |

All four at a 4,000-step cap. The `(4, 2)` sample rate of 0.21% puts the whole
class at roughly 120,000 open machines. A full `(4, 2)` pass at these settings
is about 3.3 CPU-hours.

The orbit counts are checked three ways in `cargo test --release` for `(2, 2)`,
`(2, 3)` and `(3, 2)`: orderly generation, brute-force minimality over every
table, and Burnside's lemma.

## What the classes look like

**`(2, 2)` is flat.** Every run of every machine is settled at spans up to 10,
and the slowest halting run grows quadratically (139 steps at span 10).

**`(3, 2)` is nearly flat.** The slowest fully settled machines are again
quadratic (213 steps at span 8). The 152 open machines have not been looked at
one by one.

**`(2, 3)` has exponential machines**, which neither smaller class shows among
its settled machines. Three examples:

- `---0LA1RB_2RB1LA0LB` halts from `B:[2]2…21` in 15, 68, 269, 1050, 4139,
  16448, 65625 steps at spans 2 to 8: a factor of four per cell.
- `1LA0RA1LB_2RA0RB---` runs a marker back and forth across a blank stretch
  that doubles each time the marker consumes one `1` of a unary block, and
  halts when the block is gone. From `A:21ᵏ[2]` it halts leaving `5·2ᵏ − 4`
  ones (6, 16, 36, 76, 156, 316, 636 for `k` = 1 to 7) after 25, 168, 851,
  3814, 16137, 66380, 269263 steps. Its tape use is exponential in the input
  length, so no bounded-space argument reaches it.
- `1LB1RB---_2RA0LB1LB` from the blank tape grows `1 . 1 . 1 …` leftward
  forever: an ordinary bouncer, open only because the detectors are simple.

Some `(2, 3)` runs counted as unresolved are slow halters past the cap, not
non-halters: the first machine's one unresolved run at span 6 is the
4139-step run above.

## What this does not show

- Open counts depend on the detectors and the cap. A bouncer detector or a
  closed-regular-set search would cut them sharply; neither exists yet.
- A machine with no open run up to span 6 or 8 can still misbehave on longer
  inputs. Nothing above is a statement about all finite tapes.
- No `(4, 2)` open machine has been examined, so the survey says nothing yet
  about whether a Collatz-like machine is among them.

## Where it points (untested)

A fixed machine is a string rewriting system on configurations, and deciding
its halting problem means splitting the configurations into those that halt and
those that do not. Two finite objects would certify such a split when the
halting set is regular: an automaton whose rejected configurations are closed
under the step relation and contain no halting configuration, and a ranking on
the accepted ones that every step lowers. The exponential machines above rule
out rankings that are linear in the tape; a ranking computed by a weighted
automaton (a matrix interpretation, as used for termination of string
rewriting) can be exponential and is still checked by finitely many local
inequalities. Whether one checker of that shape covers `(2, 3)` is the first
thing to find out.
