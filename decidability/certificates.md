# Certificates for one machine (2026-12-24)

What a Lean proof that one machine's halting problem is decidable is made of.
Both halves now exist and are kernel-checked. Read with
[`survey.md`](survey.md).

## The shape

`MachineDecidedBy M d` asks for a computable `d : Fin m → Tape n → Bool` with
`d q t = true ↔ HaltsFrom M q t` on every state and every finite-support tape.
The certificate has two parts:

1. a set `N` of configurations that is closed under the step relation and
   contains no halting configuration, so nothing in `N` halts;
2. a rank on the configurations outside `N` that falls at every step which
   neither halts nor enters `N`.

The decider is simulation: run the machine until it halts or enters `N`. Part 2
says that happens after finitely many steps, part 1 says which answer to give.
`Utmost.machineDecidedBy_of_rank` is this statement with both parts reduced to
boolean checks.

`N` does not have to be the set of all configurations that never halt, and for
some machines it cannot be. The first plan here was a regular `N` equal to the
non-halting set, with everything outside it halting. It fails on
`1LA0RA1LB_2RA0RB---`: from `A:1ᵘ[0]0ᵛ⁻¹22` that machine halts exactly when
`u ≥ v`, so its halting set is not regular
([`halters/README.md`](halters/README.md) has the argument, and the same for
three more of the six slow `(2, 3)` machines). A configuration that never
halts but is not in `N` is handled by the rank like any other: its run must
enter `N`. So `N` only has to be a closed regular set that every non-halting
run eventually falls into.

## Half 1: closed regular sets (built, kernel-checked)

`Utmost.Mitm` (in `lean/Utmost/Mitm.lean`, mirrored by `src/regular.rs`) is two
deterministic automata and a table:

- the left automaton reads the left half-tape from its far end toward the
  head, the right automaton the right half-tape likewise; both start in state
  0 and stay there on blanks, so the class of a half-tape does not depend on
  how many blanks are written out;
- `nonhalt a q s b` says whether the class (left state, machine state, head
  symbol, right state) is in `N`.

`Mitm.check` is finitely many boolean clauses: the automata are well formed,
no marked class is on a halting transition, and every step from a marked class
lands in a marked class whatever cell comes into view. `Mitm.not_halts_of_check`
proves that a certificate passing the check gives a set no configuration of
which halts. It uses `propext` and `Quot.sound` only.

Any regular set of configurations has this shape, since a regular language of
words `left · (q, s) · right` is a finite union of products of regular sets on
the two sides.

`utmost closed <SPEC> --lean <NAME>` emits a machine, a certificate, and
`theorem NAME_check : … := by decide +kernel`; with `--start` it also emits the
theorem that the machine never halts from that configuration.
`lean/Decidability/Samples.lean` holds four of them. The largest has a 26-state
left automaton, 16 right states and 3,328 classes, and its check takes the
kernel 1.7 s; the three small ones are instant.

### Finding the automata

The check is the only thing trusted, so the automata can come from anywhere.
Four sources are implemented, in increasing strength:

- **Windows on both sides, greatest closed set.** Weak: it cannot certify the
  simplest bouncer from the blank tape, because a window cannot tell the
  pattern the bouncer lays down from arbitrary cells further out.
- **Least closed set grown from one configuration**
  (`Mitm::local_closure`). Windows again, but only the windows the run
  produces are allowed, and everything else goes to a dead state. This is the
  closed position set of n-gram deciders. It certifies most bouncers at window
  1 or 2 and fails when the run depends on something no window sees, such as a
  parity.
- **One side fixed, the other derived** (`Mitm::from_left`,
  `Mitm::from_right`). Given the left automaton, the best right automaton and
  marking are computed, not guessed: the set of configurations that might halt
  is the least set closed under "its successor might halt" when the left
  half-tape is known only by its class, and that set is recognised by a small
  nondeterministic automaton whose reversal, made deterministic, is the right
  side. This is the direct finite-automata-reduction construction from the
  bbchallenge work on the five-state busy beaver (recalled, not re-read for
  this note), recast with two deterministic sides so that it fits
  `Mitm.check`. `cargo test` checks that
  the derived marking equals the greatest closed set over the two automata.
  A one-state left automaton is often enough.
- **One side searched, the other derived** (`search::search`,
  `utmost closed --start C --search K`). The smallest side automaton of up to
  `K` states whose derived certificate contains `C`, over left automata and
  right automata. The automaton is grown one transition at a time, and the
  transition defined next is always one that deciding whether `C` is suspect
  asks for. Two facts carry the search, both argued in `src/search.rs`:
  defining a transition only adds rules to the suspect automaton, so a partial
  automaton under which `C` is already suspect has no extension worth
  visiting; and once `C` is not suspect and asks for nothing undefined, sending
  every undefined transition to one absorbing state leaves it not suspect.
  `cargo test` checks the search against every automaton within its bound,
  up to three states, on random machines.

The fixed side is a window automaton or one learned from the machine itself:
two half-tapes get the same state when no experiment (a state, a head symbol
and a short half-tape on the other side) tells them apart by whether the
machine halts. That is the Myhill–Nerode construction with a halting oracle.
The oracle is a step-capped simulation and can be wrong, which costs states or
coverage and never soundness.

For a decider, one closed set has to catch every non-halting run of the
machine. `utmost decide <SPEC>` looks for the smallest certificate under which
every start configuration up to a span halts or enters the set within a step
cap. Its candidates are the derived and learned certificates above and two
more:

- **Alternation** (`decide::alternation`). Start from a one-state side, derive
  the other side, then derive the first side again from that, and so on. Each
  round can only grow the marked set.
- **Patching** (`decide::patched`). While some start configuration is
  undecided, find a closed set containing where its run has got to (a searched
  side automaton, or a least closed set over windows), take the union with
  what there is (`decide::union`: products of the side automata), and widen
  the union by deriving each side from the other. Machines whose non-halting
  runs end in several unrelated periodic sweeps need this.

The search is what the 44 `(4, 2)` machines of `survey.md` were waiting for:
43 fall to automata of 2 to 10 states, each in under half a second. The
automata it finds are short cycles with an absorbing state, such as "a `1` on
every other cell, counted from the far end" or "nothing but `1`s back to the
blanks": a property of the whole half-tape, which a window cannot hold. The
last machine has no
left automaton of up to 13 states and no right one of up to 15, and is
certified by the least closed set at window 11 instead.

`search::minimize` (`utmost closed … --minimize`) rewrites a certificate over
the smallest side automata that carry the same marked set. It turns that
window-11 set from 2049 states a side into 63 by 34, which the kernel checks
in under ten seconds.

## Half 2: a rank outside `N` (built, kernel-checked)

### What a rank is

A rank is a list of *levels*, compared lexicographically. A level is a
weighted automaton over the certificate's own side automata, with natural
number weights:

- a dimension `d`, a row vector `l0` and a column vector `r0`;
- a `d × d` matrix `AL[a, x]` for each left state `a` and symbol `x`, and
  `AR[b, x]` for each right state `b` and symbol;
- a `d × d` matrix `W[a, q, s, b]` for each class.

The left half-tape is folded into a row vector from its far end, multiplying
by `AL[class so far, next cell]`; the right half-tape into a column vector the
same way with `AR`. The level's value on a configuration of class
`(a, q, s, b)` is `l · W[a, q, s, b] · r`. With `d = 1` and all weights 1 this
is a function of the class alone; with `d ≥ 2` it can count cells, and with
entries of 2 it can grow exponentially in the tape length, which the six slow
machines need.

### The check

`Utmost.Rank.check` is one condition per class transition, like `Mitm.check`.
A step that moves right out of a class `(a, q, s, ·)` into a class
`(·, q', x, b')` gives two matrices: `X`, the source's `W` times `AR[b', x]`,
and `Y`, `AL[a, w]` times the target's `W`, where `w` is the symbol written.
The level is *weak* on the transition if `X ≥ Y` entrywise and *strict* if in
addition `X₀₀ > Y₀₀`. Shape conditions (`l0`, `r0` and the diagonal corner of
every `AL`, `AR` positive at index 0; blanks leave `l0` and `r0` alone) turn
that into `value(before) ≥ value(after)`, strictly for a strict transition,
whatever the rest of the tape holds. Left moves are the mirror image. A list
of levels passes on a transition if its first level is weak and either that
level is strict or the rest of the list passes. Transitions that start in `N`
or end in `N` need nothing.

`Utmost.Rank.reaches_of_check` proves that a certificate and a rank that pass
their checks send every configuration to a halt or into `N` in finitely many
steps, and `Utmost.machineDecidedBy_of_rank` that
`Rank.decide A levels M` then decides `M`. Both use `propext` and `Quot.sound`
only, and the decider is computable.

### Finding a rank

`utmost rank <SPEC>` (`src/rank.rs`) builds the list one level at a time. A
level must be weak on every class transition still *live* and strict on at
least one; the strict ones are then dead, and the next level only has to
handle the rest. Two sources:

- **Free levels.** Take the graph of live transitions between classes. The
  height of a class's strongly connected component is a level of dimension 1
  that is strict on every transition between components. No search.
- **Solved levels.** When the live graph is strongly connected, ask a SAT
  solver (`src/sat.rs`, in the crate, no dependency) for matrices of dimension
  `D` with entries up to `B`, trying `2:1, 2:2, 3:1, 3:2, 4:1` in turn.

The result is checked in Rust by the same conditions as the Lean check, and
`--lean NAME` emits the machine, the closed set, the rank and the theorems.

### The six slow machines

`lean/Decidability/M2N3Slow.lean` decides each of the six `(2, 3)` machines
whose halting time grows exponentially with the span. Each block is the
output of `utmost rank <machine> --lean slowN`.

| Machine | Side states | Classes (marked) | Class transitions | Levels | Search |
|---|---:|---:|---:|---:|---:|
| `1LA0RA1LB_2RA0RB---` | 4 × 4 | 96 (19) | 198 | 6 | 0.35 s |
| `---0LA1RB_2RB1LA0LB` | 1 × 3 | 18 (2) | 41 | 6 | 0.02 s |
| `1LB---2RA_1RA2LB1RB` | 6 × 16 | 576 (48) | 1,331 | 10 | 1.2 s |
| `1LA1RB---_1LB2LA0RB` | 3 × 1 | 18 (6) | 30 | 6 | 0.01 s |
| `1LA---2RB_1LB2LA0RB` | 3 × 1 | 18 (6) | 30 | 6 | 0.01 s |
| `1LA0RB1LB_2RA0RA---` | 13 × 13 | 1,014 (125) | 2,283 | 16 | 1.2 s |

Levels alternate between free ones and solved ones of dimension 2 with
entries 0 or 1, apart from a few of dimension 2 with entries up to 2 and one
of dimension 3. The kernel checks the whole module in 24 s.

The decider runs. For the first machine, on `A:1ᵘ[0]0ᵛ⁻¹22` with `u` from 0 to
6 down the rows and `v` from 1 to 6 across, `Rank.decide` evaluated by Lean
prints `H` where it answers "halts":

```text
. . . . . .
H . . . . .
H H . . . .
H H H . . .
H H H H . .
H H H H H .
H H H H H H
```

That is `u ≥ v`, the comparison of two unbounded counts that no regular set
expresses.

## What a cell needs beyond one machine

- **Every machine of the class.** `Utmost.decidedBy_of_representatives`
  (`lean/Utmost/Symmetry.lean`) reduces a class to its orbit representatives.
  `(2, 3)` has 230,599 of them with a halting transition.
- **Does the certificate family cover a class?** Evidence so far, none of it
  a proof about a class:
  - `(2, 2)`: `utmost rank 2 2` finds a closed set and a rank for all 625
    representatives in 0.1 s.
  - `(2, 3)`: `utmost decide` finds, for every one of the 230,599, a closed
    set under which all start configurations up to span 6 halt or enter the
    set (three passes at rising effort; the last 26 machines need patching).
    `utmost rank 2 3 --sample 100` finds a rank for 2,345 of a 1-in-100 sample
    of 2,346 in 11 s; the remaining machine, `1LA---1RB_2LA2RB1LB`, gets one
    once the patched closed set is tried, which the command now does.
- **One certificate per machine is the wrong scale for `(2, 3)`.** A quarter
  of a million certificates is hours of kernel time and a great deal of
  emitted text, and it would explain nothing. The plan is the other way
  round: general arguments for whole families of machines (by direction
  counts, by which state reaches which, and so on), each proved once, with
  certificates of this kind for the machines no general argument reaches.
  [`targets/2x3.md`](targets/2x3.md) has the state of that.
