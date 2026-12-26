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

## 7. Padding run 1, and spaced words (2026-12-25, 19:20)

A second piece of work on the same files, for the three-state, eight-symbol
machine of `recut-3-states.md`. That machine simulates Grill Tag only on
spaced words (every 1 followed by a 0) and on programs whose weight (a run
`n` costs `n + 1`) is a power of two; `lean/Utmost/GrillTagSpaced.lean` has
the definitions. Wanted here, in `Utmost.GeneraToGrill`:

```lean
def runsPad (G : Genera k) (p : Nat) : List Nat   -- `runs G`, `p` added at index 1
theorem runsPad_zero (G : Genera k) : runsPad G 0 = runs G
theorem weight_runsPad (G : Genera k) (p : Nat) :
    GrillTag.weight (runsPad G p) = GrillTag.weight (runs G) + p
theorem halts_iff_pad (G : Genera k) (p : Nat) (w : List (Fin k)) (h : G.Normal w) :
    GrillTag.Halts (runsPad G p) (word G w) ↔ G.Halts w
theorem spaced_word (G : Genera k) (w : List (Fin k)) : GrillTag.spaced (word G w) = true
```

`runs`, `word`, `runs_ne_nil`, `halts_iff` keep their statements
(`GrillTagUniversality.lean` and `Universality/M2N14.lean` use them).

### 7.1 Approach chosen (19:25)

The existing proof reads the program in three ways only, all in
`Program.lean`: `runAt_even` (a one at an even pointer), `runAt_live` (an
offset below `7a` from the start of a half; used by `runAt_R/L/E` in
`Symbol.lean` at offsets `28y + 17 …`, `a + 28y + 13 …`, `2a + 14y + 3 …`,
all at least 17), and `runAt_shift` (`3a` late). Everything after that takes
the program as an opaque list in `out`, `Dead` and `GrillTag.step`.

So: a structure `Fit G rs : Prop` with those three families as fields
(`live` with the side condition `2 ≤ j`, which keeps index 1 out), every
lemma of `Symbol.lean` and `GeneraToGrill.lean` that mentions `runs G`
restated for any `rs` with `hrs : Fit G rs`, and the theorem proved once as
`Fit.halts_iff`. Then `halts_iff` is the instance `fit_runs G` and
`halts_iff_pad` the instance `fit_runsPad G p`. The mechanical edit is
`(G : Genera k)` to `{G : Genera k} {rs : List Nat} (hrs : Fit G rs)`,
`runs G` to `rs`, and `foo G …` to `foo hrs …` at the calls.

Not chosen: a trajectory argument (the padded program and `runs G` take the
same steps because no 1 is ever read at index 1). It needs the shape of the
whole run, the dead phase included, as an invariant; the generalization gets
the same thing from the proof that already exists.

`runsPad G p = bump p (runs G)`, where `bump p (a :: b :: l) = a :: (b + p)
:: l` on any list. Its length, weight and `getD` away from index 1 are case
splits, so `runAt (runsPad G p) q = runAt (runs G) q` when
`q % (14a) ≠ 1`, and a program that agrees with a fitting one away from
index 1 fits (`Fit.of_agree`).

New file `GeneraToGrill/Pad.lean` (imports `Program.lean` and
`GrillTagSpaced.lean`): `bump`, `runsPad`, `runsPad_zero`, `weight_runsPad`,
`fit_runsPad`, the `spaced` lemmas and `spaced_word`. `halts_iff_pad` goes
in `GeneraToGrill.lean` beside `halts_iff`.

### 7.2 `Fit`, `runsPad`, the weight and `spaced_word` build (19:35)

`lake build Utmost.GeneraToGrill.Pad` → `Build completed successfully (10
jobs).`, no warning, first try.

- `Program.lean` (added at the end, nothing else changed but the header):
  `structure Fit G rs : Prop` with fields `even`, `live` (offsets `2 ≤ j <
  7a`), `shift`; `fit_runs G : Fit G (runs G)` from the three existing
  lemmas; `Fit.of_agree`: if `runAt rs' q = runAt rs q` whenever
  `q % (14a) ≠ 1`, then `Fit G rs → Fit G rs'`. The three side conditions
  are `omega` after `Nat.mod_mod_of_dvd` (even) and `phase_step` (live,
  shift).
- `Pad.lean` (new): `bump`, `bump_zero`, `length_bump`, `getD_bump`,
  `weight_bump` (all `rfl` by cases, or `omega`); `runsPad`, `runsPad_zero`,
  `runsPad_length`, `weight_runsPad`, `runAt_runsPad`, `fit_runsPad`;
  `spaced_zeros_append`, `spaced_one_grill`
  (`spaced (true :: (grill n ++ u)) = spaced u`, the induction that carries
  the grill lemma), `spaced_grill_append`, `spaced_core_append`,
  `spaced_word`. `GrillTag.spaced` unfolds by `rfl` on constructor-headed
  lists, so each step is a `show` and the hypothesis.

Left: restate `Symbol.lean` and `GeneraToGrill.lean` for a fitting program;
`halts_iff_pad`; axioms; `Check.lean`; full build.

### 7.3 `halts_iff_pad` builds (19:45)

`lake build Utmost.GeneraToGrill` → `Build completed successfully (12
jobs).`, no warning. The restatement went through without a single proof
changing shape: in `Symbol.lean` 18 lemmas and in `GeneraToGrill.lean` 9
take `{G} {rs} (hrs : Fit G rs)` where they took `(G : Genera k)`, say `rs`
where they said `runs G`, and call each other with `hrs` for `G`. The three
uses of the program are now `hrs.even (by omega)`, `hrs.shift hP (by omega)`
and `hrs.live hP (by omega) (by omega)`; the new `2 ≤ j` goal of `live` is
closed by `omega` at all three places (`runAt_R`, `runAt_L`, `runAt_E`).
Lemmas that never mention the program (`length_enc*`, `core_tail`,
`phase_enc*`, `wordLR_append`, `par_gen`, `first_halt`, `split_single`, …)
are untouched.

```lean
theorem Fit.halts_iff {G : Genera k} {rs : List Nat} (hrs : Fit G rs) (w : List (Fin k))
    (h : G.Normal w) : GrillTag.Halts rs (word G w) ↔ G.Halts w
theorem halts_iff (G : Genera k) (w : List (Fin k)) (h : G.Normal w) :
    GrillTag.Halts (runs G) (word G w) ↔ G.Halts w := (fit_runs G).halts_iff w h
theorem halts_iff_pad (G : Genera k) (p : Nat) (w : List (Fin k)) (h : G.Normal w) :
    GrillTag.Halts (runsPad G p) (word G w) ↔ G.Halts w := (fit_runsPad G p).halts_iff w h
```

`GeneraToGrill.lean` now imports `GeneraToGrill/Pad.lean`, and through it
`GrillTagSpaced.lean`, so one import of `Utmost.GeneraToGrill` gives all
five declarations.

### 7.4 Axioms (19:50)

Scratch file with `lake env lean` (not kept):

```
'Utmost.GeneraToGrill.halts_iff_pad' depends on axioms: [propext, Quot.sound]
'Utmost.GeneraToGrill.spaced_word' depends on axioms: [propext]
'Utmost.GeneraToGrill.weight_runsPad' depends on axioms: [propext, Quot.sound]
'Utmost.GeneraToGrill.halts_iff' depends on axioms: [propext, Quot.sound]
'Utmost.GeneraToGrill.runsPad_zero' does not depend on any axioms
'Utmost.GeneraToGrill.runsPad' does not depend on any axioms
'Utmost.GeneraToGrill.Fit.halts_iff' depends on axioms: [propext, Quot.sound]
'Utmost.GeneraToGrill.fit_runsPad' depends on axioms: [propext, Quot.sound]
'Utmost.GeneraToGrill.runs_ne_nil' depends on axioms: [propext, Quot.sound]
```

The same file checks each of the five target statements, and the old
`halts_iff`, verbatim as an `example` closed by the declaration.

Small thing met: `bump` first had two overlapping cases
(`a :: b :: l` and a catch-all `l`), and then the *definition* `runsPad`
depended on `propext`, which the match compiler uses for the overlap. With
three disjoint cases (`[]`, `[a]`, `a :: b :: l`) it depends on nothing,
like `runs`. `GrillTag.spaced` in `GrillTagSpaced.lean` has overlapping
cases and does depend on `propext` as a definition (`#print axioms
Utmost.GrillTag.spaced` → `[propext]`); that file is not mine to edit, and
`propext` is within the bar, but it is why `spaced_word` shows `propext`.

By `#eval` on the three-symbol system of `Check.lean`: `(runsPad G0 5).take 4
= [0, 5, 0, 0]`, length 1568, `weight (runs G0) = 11144`,
`weight (runsPad G0 5) = 11149`, `spaced (word G0 [0, 2, 0]) = true`.

Left: `Check.lean`, the full build.

### 7.5 Final state (19:55)

- `cd lean && lake build Utmost.GeneraToGrill` → `Build completed
  successfully (12 jobs).`
- `cd lean && lake build Utmost.GeneraToGrill.Check` → `Build completed
  successfully (13 jobs).`, 58 s; `Check.lean` is unchanged (it uses the
  definitions only).
- `cd lean && lake build` (the default targets) → `Build completed
  successfully (132 jobs).`, no warning line; `GrillTagUniversality.lean`
  and `Universality/M2N14.lean` rebuilt on the new `GeneraToGrill` without
  an edit. Each of the four files of this piece also compiles alone with
  `lake env lean` and no output. No `sorry`, `admit`, `native_decide` or
  axiom.
- Files: `GeneraToGrill/Pad.lean` new; `GeneraToGrill/Program.lean` gained
  `Fit`, `fit_runs`, `Fit.of_agree` at the end; `GeneraToGrill/Symbol.lean`
  and `GeneraToGrill.lean` restated for a fitting program. `Queue.lean` and
  `Check.lean` untouched. Not committed.
- Not done here, for the assembly: choosing `p`. `weight (runs G) <
  2 ^ weight (runs G)` (`Nat.lt_two_pow_self`), so
  `p = 2 ^ weight (runs G) - weight (runs G)` gives a power of two by
  `weight_runsPad`, and it is a computable term. A smaller exponent would
  need a computable upper bound on the weight in terms of `k`.
