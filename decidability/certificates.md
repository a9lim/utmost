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

Three machines of cell `(4, 2)` have no rank of this kind whatever `N` is.
For them the certificate has a third part, a set the rank is excused from;
see [A third part](#a-third-part-an-exempt-set-built-kernel-checked) below.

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

## A third part: an exempt set (built, kernel-checked)

Added 2026-12-25.

### Why

`---0LB_1RB1RC_1LA0RD_1LA1RD` goes from `B:[0]0 1ⁿ` on a blank tape to
`B:[0]0 1^((3n+3)/2)` when `n` is odd and halts when `n` is even. It always
halts, after as many rounds as 2 divides `n + 3`, and a round uses up
nothing: it moves one cell into the blank half-tape. A tuple of
weighted-automaton values cannot fall along chains like that, so no closed
set and rank decide the machine
([`targets/4x2-open.md`](targets/4x2-open.md), section 6, has the argument,
and the same for `---0LB_1RB1RC_0LD0RD_1LA1RD` and
`---1LB_0RC0RB_1LD1RC_1LD1LA`). `utmost rank` agrees as far as a search can:
on the first machine it stops with 16 class transitions that no level makes
strict.

### The shape

The certificate gets a third part:

3. a set `E` of configurations, each of which is proved, by an argument of
   its own, to halt or enter `N`.

The rank now has to fall only at steps between configurations outside both
`N` and `E`. The decider is the same simulation. It ends because outside
`N ∪ E` the rank falls, so a run halts, enters `N`, or enters `E`, and from
`E` the separate argument takes over. Nothing asks the run to stay in `E` or
the rank to behave there.

`E` is a second marking of the classes of the closed set's own side automata,
so the rank check stays a boolean. What becomes of the configurations of `E`
is a hypothesis each machine supplies, with a proof by its macro rules.

### In Lean

`lean/Utmost/Exempt.lean`, an additive module. `machineDecidedBy_of_rank` is
unchanged.

- `Mitm.mark A E` is `A` with the classes of `E` marked in place of its own,
  and `Mitm.exempt A E` is `A` with both marked.
- `Rank.reaches_of_exempt` is the general statement: a rank that passes its
  check over any well-formed `Mitm`, and a proof that every configuration in
  a marked class reaches a stopping condition, show that every configuration
  reaches it. The marked set need not be closed.
- `machineDecidedBy_of_rank_exempt`:

  ```lean
  theorem machineDecidedBy_of_rank_exempt
      (hA : A.check M = true) (hR : Rank.check (A.exempt E) levels M = true)
      (hE : ∀ q t, (A.mark E).inN q t = true →
        Rank.Reaches M (Rank.settled A) (.running q t)) :
      MachineDecidedBy M
        (Rank.decideOfReaches A M (Rank.reaches_of_check_exempt hA hR hE))
  ```

  `Rank.Reaches M (Rank.settled A) c` says the run from `c` halts or enters
  `A`. `machineDecidedBy_of_rank_halting` is the case where every
  configuration of `E` halts.
- `Rank.decideOfReaches A M h` is the decider: simulation until the machine
  halts or enters `A`, for any proof `h` that this always happens. It is
  computable and uses no axioms.

The one change to `Rank.lean`: `step_falls` (a step between unmarked classes
lowers the rank) is now public and asks for a well-formed certificate, not a
checked one, since the marked set it is used with here is not closed.

`lean/Utmost/Blanks.lean` is the bridge from a class to a tape. A class fixes
the cells of a tape, not how many blanks its lists spell out, so
`haltsFrom_congr` and `Rank.reaches_settled_congr` say that tapes holding the
same cells halt together and enter the closed set together.

### Finding it

`utmost rank <SPEC> --exempt PATTERN` takes the third part as a pattern
`Q:LEFT[HEAD]RIGHT`, with regular expressions for the two half-tapes in tape
order and blanks beyond them (`src/pattern.rs`): `B:1*[0]01+` is state `B` on
a blank, ones and then blanks to the left, a blank and at least one 1 to the
right. The command takes the product of the closed set's side automata with
the pattern's, checks the closed set again over the product, and searches for
a rank with the pattern's classes exempted. It runs the pattern's start
configurations up to the survey span and refuses if one neither halts nor
enters the closed set in the time allowed; that is a test and not a proof.
`--lean NAME` emits the set as `NAMEExempt` and a theorem
`NAME_decided_of_exempt` with the hypothesis left to be proved.

### The three machines

`lean/Decidability/M4N2Free.lean`. Each emitted block is the output of
`utmost rank <machine> --exempt <pattern> --splits 1 --lean mK`.

| Machine | Exempt set | Side states | Classes (closed, exempt) | Class transitions | Levels | Search |
|---|---|---:|---:|---:|---:|---:|
| `---0LB_1RB1RC_1LA0RD_1LA1RD` (#2) | `B:1*[0]01+` | 3 × 4 | 96 (3, 2) | 156 | 9 | 0.01 s |
| `---0LB_1RB1RC_0LD0RD_1LA1RD` (#4) | `B:1*[0]01+` | 3 × 4 | 96 (3, 2) | 156 | 13 | 0.02 s |
| `---1LB_0RC0RB_1LD1RC_1LD1LA` (#27) | `B:.*[1]111` | 2 × 5 | 80 (10, 2) | 119 | 6 | 0.7 s |

`m2_decided`, `m4_decided` and `m27_decided` are `MachineDecidedBy` for each,
from every state and every finite tape, on `propext` and `Quot.sound` only.
The kernel checks the module in a few seconds.

What is proved about each exempt set:

- **#2 and #4.** Every `B:1ᵃ[0]0 1ᵇ` with `b ≥ 1` on a tape that is otherwise
  blank halts (`Loop.exempt_halts`). The macro rules are a round
  `B:L[0]0 1^(b+3) → B:111L[0]0 1^(b+1)`, a halt at `b = 2`, and a reset
  `B:1ᵃ[0]01 → B:[0]0 1^(a+3)`; the induction is on a power of 2 that does not
  divide `n + 3`. The two machines differ in what `C` does on a blank, to the
  same effect, so the proof is given once for the transitions they share.
- **#27.** Every `B:L[1]111`, for every left word `L`, halts or enters the
  closed set (`M27.exempt_settles`). One pass takes it to `D` on the nearest
  cell of `L` with a block of ones behind it, and what `D` finds decides the
  next move: a blank is filled, a single one halts the machine, three ones
  give another pass, and `0 1 1` starts the loop, in which a block of `m` ones
  before a blank becomes `(5m + 5)/3` when `m` leaves 2 on division by 3. The
  loop ends after as many rounds as 3 divides `2m + 5`, by a halt or by
  filling the blank, and then the left word is shorter. The proof is an
  induction on the left word around an induction on that power of 3.

The decider runs. For #27 on `B:1ᵐ[1]111` with a blank tape and `m` from 0 to
20, `Rank.decideOfReaches` evaluated by Lean prints `H` where it answers
"halts":

```text
. H H . H H . H . . H . . H H . H . . H .
```

That is `2ᵏ·u/3ᵏ ≡ 1 (mod 3)` with `u = 2m + 5` and `k` the number of times 3
divides `u`, the set the hand analysis gives, which is not ultimately
periodic in `m`.

### How the exempt set has to be chosen

- **It has to meet every chain the rank cannot follow, and no more.** For #2
  and #4 those chains run only on a tape that is blank outside the loop. With
  anything else to the left, each reset uses up one blank of the left word,
  which a level can count. So the exempt set needs blank surroundings only,
  and any one cut through the loop does: `B:[0]01+`, `B:[0]0111+` and
  `B:1*[0]01` each leave a rank as well (15, 13 and 22 levels; run, not
  proved in Lean).
- **A loop can be free in a context that is not blank.** In #27 the restart
  turns on the blank before the block and leaves it there, so the chain
  `m ↦ (5m + 5)/3` runs before any left word. With `B:1*[1]111` exempted
  (blank left only) the search finds no rank and stops with 35 transitions
  live; with `B:.*[1]111` it finds one in under a second. A search that fails
  after an exemption is worth reading for this: the transitions left live say
  where the loop still runs.
- **The exempt set need not halt.** On `B:1ᵐ[1]111` with a blank left some
  configurations halt and the rest run into the closed set, and the halting
  ones are not a regular set. A third part made of halting configurations
  could not cut that loop with any automaton. "Halts or enters `N`" is enough
  for the decider, which only needs the simulation to end, and it is what the
  induction proves without saying which.
- **The cost moves into the proof by hand.** The wider the exempt set, the
  more of the machine the macro rules have to explain. For #27 the proof of
  `exempt_settles` is an analysis of every configuration `D` can meet on its
  way left; the rank covers how an arbitrary configuration gets to one of
  them.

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
