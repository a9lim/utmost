# Grill Tag simulates Genera Tag: Lean proof notes

Working notes for `lean/Utmost/GeneraToGrill.lean` (target:
`Utmost.GeneraToGrill.halts_iff`). Started 2026-12-25. Appended as the work
goes; newest at the bottom. Someone else should be able to resume from this.

## 0. Setup (read so far)

- Models (not edited): `lean/Utmost/GrillTag.lean` (`grill`, `GrillTag.step`,
  `runAt`, `Halts`), `lean/Utmost/GeneraTag.lean` (`Genera`, `gen`, `step`,
  `Halts`, `Normal`), `lean/Utmost/Simulation.lean` (`iter`, `iter_add`).
- Construction: `universality/scripts/lab214/genera.py` (`enc_e`, `enc_l`,
  `enc_r`, `adjust`, `runs`); wiki "Computational class" of Grill Tag.
- Files of this piece: `lean/Utmost/GeneraToGrill.lean`,
  `lean/Utmost/GeneraToGrill/`, this note,
  `universality/scripts/grill/genera-to-grill/`.
- Build: `cd lean && lake build Utmost.GeneraToGrill` only.

## 1. Plan (16:20)

Phases of a pointer, all modulo `N = 14a`: `ph pos` is `0` or `7a`. A block
"starts aligned at pos" when `P % N = ph pos`, and "starts shifted" when
`P % N = ph pos + 3a`.

Files:

- `GeneraToGrill/Queue.lean` — generic Grill Tag, any program. `out runs u p`
  (what reading `u` from pointer `p` appends), `iter_block`
  (`iter step |u| ⟨u ++ v, p⟩ = ⟨v ++ out u p, p + |u|⟩`), `out_append`,
  `out_zeros`, `out_grill_dead`, `out_grill3`, `out_grill7`; `Dead runs u p`
  (recursive: every one of `u` is read at a run of 0), `dead_append`,
  `dead_zeros`, `dead_grill`, `drain` (by a weight: 3 per one, 1 per zero),
  `word_nil_of_le` (empty stays empty). **Builds.**
- `GeneraToGrill/Program.lean` — `unit k = 28 (k + 1)`, `adjust`, `tail`,
  `core k y z` (Encoding E with `z` trailing zeros), `encE`, `encL`, `encR`,
  `word`, `wordLR b w` (L and R by turns, `b` = first is R), `fixed`, `pair`,
  `half G pos j` (closed form of one half of the program, by ranges of `j`),
  `run`, `runs = (List.range (14a)).map run`. Facts: `runs_ne_nil`,
  `runAt_runs`, `half_R/L/E` (the listed runs), `half_even`, `half_late`
  (`j ≥ 3a` gives 0), `phase_step`, `phase_add/add2/add3/halt`,
  `even_of_phase`, `runAt_even`, `runAt_live`, `runAt_shift`. **Builds.**
- `GeneraToGrill/Symbol.lean` — one-symbol lemmas (next).
- `GeneraToGrill.lean` — generations, invariant, `halts_iff`.

Proof outline of `halts_iff`:

1. E generation: `P % N = ph pos` gives `out (word w) P = wordLR false
   (gen w pos).1` and `(P + |word w|) % N = ph (gen w pos).2`.
2. LR generation: `P % N = ph pos`, `halt ∉ v` gives `out (wordLR b v) P =
   word v` and `(P + |wordLR b v|) % N = ph (par v pos)` (`par` flips once
   per symbol; it is the identity on a `gen` output, which has even length).
3. Invariant, while no generation `≤ n` has the halt symbol: at some time
   `T ≥ n` the configuration is `⟨word w_n, P⟩` with `P % N = ph pos_n`.
4. Grill halts ⇒ Genera halts: if no generation `≤ K` had the halt symbol,
   the word at `T ≥ K` would be `word w_K ≠ []`, but empty stays empty.
   Constructive: the search for a halting generation `≤ K` is decidable.
5. Genera halts ⇒ Grill halts: first halting generation `m ≥ 1`, exactly one
   halt symbol, `w_m = A ++ h :: B`. Read `wordLR A` and the halt block; the
   word is then `wordLR B ++ word A ++ core h (tail h)` at a shifted pointer,
   which is dead (`dead_*` one-symbol lemmas), so it drains.

Trap met: inside `namespace Utmost.GeneraToGrill`, bare `step` and `Config`
resolve to the Turing machine's (`Utmost.step`), so `GrillTag.step` and
`GrillTag.Config` are written in full. `nomatch h, x` parses as two
discriminants; use `nofun`.

## 2. One-symbol lemmas build (16:35)

`GeneraToGrill/Symbol.lean` builds with no warnings: `out_encE` (E at `pos`
appends `encL y0 ++ encR y1`), `out_encL`, `out_encR` (both append
`core k y (tail G y)`, at either position), `core_tail` (that is `encE G y`
when `y ≠ halt`), `length_encE/L/R`, and `dead_core`, `dead_encE`,
`dead_encL`, `dead_encR` at a pointer `3a` late. `encR` starts with
`zeros 1` (the script's single `0`), so that `out_zeros` applies.

Style that worked: every pointer fact is closed by `omega` with
`ha : unit k = 28 * (k + 1) := rfl` in context; `rw [lemma (by omega)]`
elaborates the side goal after unification, so the awkward pointer terms
that `out_append` leaves never have to be written out.

Left: `GeneraToGrill.lean` (generations, invariant, the theorem) and the
`decide` checks against the script.

## 3. `halts_iff` builds (16:50)

`lean/Utmost/GeneraToGrill.lean` builds: `cd lean && lake build
Utmost.GeneraToGrill` → `Build completed successfully (10 jobs).` No `sorry`.
Statement as asked:

```lean
theorem halts_iff (G : Genera k) (w : List (Fin k)) (h : G.Normal w) :
    GrillTag.Halts (runs G) (word G w) ↔ G.Halts w
```

Main-file lemmas: `out_word`, `out_wordLR`, `generation`, `reach`,
`first_halt`, `dead_word`, `dead_wordLR`, `split_single`, `halting_LR`,
`halting_generation`, `halts_of_first`.

Still to do: axiom audit; `decide` checks of the definitions against
`genera.py` on a tiny system.

## 4. Axiom audit (16:55)

`#print axioms Utmost.GeneraToGrill.halts_iff` first showed
`Classical.choice`. Source: `omega` closing a goal that is a conjunction
(`if_pos (by omega)` for `17 ≤ j ∧ (j - 17) / 28 < k` in `half_R`, `half_L`).
Replaced by `if_pos ⟨by omega, by omega⟩`. Now:

```
'Utmost.GeneraToGrill.halts_iff' depends on axioms: [propext, Quot.sound]
'Utmost.GeneraToGrill.runs_ne_nil' depends on axioms: [propext, Quot.sound]
'Utmost.GeneraToGrill.runs' does not depend on any axioms
'Utmost.GeneraToGrill.word' does not depend on any axioms
```

`by_cases` on `G.halt ∈ …` picks the `Decidable` instance, so `first_halt`
is constructive.

Next: `decide` checks against `genera.py` (generated `Check.lean`).

## 5. Checks against the script (17:10)

`universality/scripts/grill/genera-to-grill/emit_check.py` imports
`lab214/genera.py` and writes `lean/Utmost/GeneraToGrill/Check.lean`: one
system of three symbols (0 odd, 1 the halt symbol with even width, 2 even;
`a = 112`, 1568 runs), all by `decide +kernel` (no axioms beyond the
kernel's):

- `runs G0` equals `g.runs()`, all 1568 entries;
- `encE`, `encL`, `encR` of each of the three symbols equal `g.enc_e`,
  `g.enc_l`, `g.enc_r`, compared as binary numerals behind a leading one
  (`code`, injective);
- 2352 steps of `GrillTag.step` on `word G0 [0, 2]` give the queue and
  pointer of the Python loop, and that queue is `wordLR G0 false
  [0, 2, 0, 0]`.

`lake build Utmost.GeneraToGrill.Check` passes, about a minute (the 2352
kernel steps). It is imported by nothing.

Differences from the script, all covered by those checks: `encE` has its
trailing zeros in one `zeros` (the script appends `7a` more for even
width); `runs` is a closed form by index (`run`, `half`) where the script
writes into an array; `encR` starts with `zeros 1`.

Run by `#eval` with the model's own `step` (scratch file, not kept): `G0`
from `[0]` has the halt symbol in generation 2 and Grill Tag empties the
word after 18,648 steps; from `[2]`, generation 1, 8,008 steps. The Python
loop gives the same two counts. A system with `0 → (0, 0)` is not empty
after 200,000 steps.

Dead end worth a line: a first harness used `Std.Queue.enqueueAll`, which
enqueues a list so that its *last* element leaves first. It reversed every
block and the word "drained" in 1008 steps. The construction was not at
fault.

## 6. Final state

- `cd lean && lake build Utmost.GeneraToGrill` →
  `Build completed successfully (10 jobs).`, no warnings (each file also
  compiled alone with `lake env lean`, no output), zero `sorry`.
- `#print axioms Utmost.GeneraToGrill.halts_iff` → `[propext, Quot.sound]`.
- Not added to `lean/Utmost.lean`.
- Model files: nothing wrong found. `Genera.Normal` is exactly what the
  proof uses: `ne_nil` (the word is never empty), `start` (generation 0 has
  no halt symbol, so the first halting generation has a predecessor),
  `single` at the first halting generation only. The halt symbol's width
  never matters. The one awkwardness is the name clash noted in section 1.
