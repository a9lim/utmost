# Certificates for one machine (2026-12-24)

What a Lean proof that one machine's halting problem is decidable is made of,
which half exists, and what the other half has to do. Read with
[`survey.md`](survey.md).

## The shape

`MachineDecidedBy M d` asks for a computable `d : Fin m → Tape n → Bool` with
`d q t = true ↔ HaltsFrom M q t` on every state and every finite-support tape.
Split the configurations into a set `N` and its complement:

1. `N` is closed under the step relation and contains no halting
   configuration, so nothing in `N` halts (`Utmost.not_halts_of_invariant`);
2. everything outside `N` halts.

If membership in `N` is computable, `d = not ∘ N` is the decider.
`Utmost.Mitm.machineDecidedBy_of_check` is this statement with half 1 reduced
to a boolean check and half 2 left as a hypothesis.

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
Three sources are implemented, in increasing strength:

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

The fixed side is a window automaton or one learned from the machine itself:
two half-tapes get the same state when no experiment (a state, a head symbol
and a short half-tape on the other side) tells them apart by whether the
machine halts. That is the Myhill–Nerode construction with a halting oracle.
The oracle is a step-capped simulation and can be wrong, which costs states or
coverage and never soundness.

What this still misses is in `survey.md`: 41 `(4, 2)` bouncers and three
counters. A search over small side automata in canonical order, with the
derived side computed for each, is the natural next source, and as far as I
recall it is the search the bbchallenge decider ran.

## Half 2: everything outside `N` halts (open)

For a decider, `N` has to be the whole non-halting set, and then every
configuration outside it must be shown to halt. `Utmost.halts_of_measure`
reduces that to a measure into a well-founded order that every step lowers
outside `N`. Nothing finds or checks such a measure yet. What is known about
the measure it has to be:

- It cannot be linear in the tape. Six `(2, 3)` machines halt in time that
  grows four-fold or two-fold per input cell, and one of them uses
  exponential space.
- It has to be checkable by finitely many local conditions, like the check
  above, to be usable for hundreds of thousands of machines.

Two candidates, neither tried:

- **Weighted automata** (synthesis). A ranking computed by an automaton with
  natural-number matrices on its transitions can be exponential in the tape
  length and is still verified transition by transition. This is the matrix
  interpretation method from termination of string rewriting, restricted to a
  regular set of start words. Whether small matrices exist for the six
  exponential machines is the first experiment.
- **Lexicographic or ordinal ranks** read off the tape's block structure. The
  doubling machine consumes one cell of a unary block per round, which is a
  rank of the form `ω · (block length) + (position in the round)`.

## What a cell needs beyond one machine

- **Every configuration, not spans up to 8.** A certificate covers all tapes
  or it is not a certificate; the survey only says where to look.
- **Every machine of the class.** `(2, 3)` has 604,999 orbits, 230,599 of them
  with a halt transition. Either a Lean proof that the symmetry group preserves
  decidability, so that orbit representatives are enough, or certificates for
  all 13⁶ tables.
- **A kernel budget.** The one measurement so far is 13,312 check clauses in
  1.7 s. A quarter of a million certificates at a tenth of that each is about
  ten hours of kernel time, which is acceptable if split across modules; the
  checker's list lookups are the obvious thing to speed up first.
- **Machines whose non-halting set is not regular.** None has shown up in
  `(2, 3)` at span 8, which is encouraging and is not a proof that none exists.
