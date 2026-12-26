import Utmost.GeneraToGrill.Symbol
import Utmost.GeneraToGrill.Pad

/-!
# Grill Tag simulates Genera Tag

The compilation of <https://esolangs.org/wiki/Grill_Tag>, "Computational
class": a Genera Tag system with positions modulo 2 and productions of
length two becomes a Grill Tag program of `14 a` runs, `a = 28 (k + 1)` for
`k` symbols, and a word becomes the concatenation of its symbols' blocks in
Encoding E. `universality/2x14.md` has the account and
`universality/scripts/lab214/genera.py` the construction as a program.

* `runs G` is the program and `word G w` the encoded word
  (`GeneraToGrill/Program.lean`).
* `halts_iff`: on a start word that is `Normal`, the program empties the
  encoded word exactly when some generation has the halt symbol.
* `halts_iff_pad`: the same for `runsPad G p`, the program with `p` added to
  its run at index 1 (`GeneraToGrill/Pad.lean`). No one is ever read at that
  run, so a machine that wants programs of a certain size can have them:
  `weight_runsPad`. The encoded word is spaced, `spaced_word`
  (`Utmost/GrillTagSpaced.lean` has what these are for).

The proof is written once, for any program `rs` that has the runs the
simulation reads (`Fit G rs`, `GeneraToGrill/Program.lean`), as
`Fit.halts_iff`. `runs G` and `runsPad G p` both fit.

## The proof

A generation of Genera Tag is two passes of Grill Tag over its queue. The
word in Encoding E, read with the pointer at `7 a` times the position,
appends the next generation's word with its symbols by turns in Encodings L
and R (`out_word`); that word, read, appends itself in Encoding E
(`out_wordLR`). The blocks are `7 a` bits long, or `14 a` (E) and `21 a`
(L, R) for a symbol of even width, so the pointer at the end is `7 a` times
the new position (`generation`). While no generation has the halt symbol the
Grill Tag word is therefore the encoding of a Genera Tag word again and
again, and it is never empty (`reach`).

The halt symbol's block in Encoding L or R is `10 a` bits long. Everything
behind it is read `3 a` late, where every run is 0: the rest of that word,
the Encoding E blocks that the symbols before it appended, and what the halt
block itself appended. The configuration is dead and its word empties
(`halting_LR`). This needs one halt symbol and no more in that generation,
which `Genera.Normal` gives for the first generation that has one.

The search for a first generation with the halt symbol among the first `n`
is decidable (`first_halt`), so the proof uses no classical axiom.
-/

namespace Utmost.GeneraToGrill

open GrillTag

variable {k : Nat}

/-! ## Words -/

/-- The position `p`, flipped once for each symbol of the word. -/
def par {α : Type} : List α → Bool → Bool
  | [], p => p
  | _ :: v, p => par v (!p)

theorem wordLR_append (G : Genera k) (b : Bool) (u v : List (Fin k)) :
    wordLR G b (u ++ v) = wordLR G b u ++ wordLR G (par u b) v := by
  induction u generalizing b with
  | nil => rfl
  | cons y u ih => simp only [List.cons_append, wordLR, par, ih, List.append_assoc]

theorem word_ne_nil (G : Genera k) {w : List (Fin k)} (h : w ≠ []) : word G w ≠ [] := by
  cases w with
  | nil => exact absurd rfl h
  | cons y w =>
    intro h0
    have ha : unit k = 28 * (k + 1) := rfl
    have hl := congrArg List.length h0
    simp only [word, List.length_append, length_encE, List.length_nil] at hl
    split at hl <;> omega

/-- A generation's word has two symbols for each symbol of the last. -/
theorem par_gen (G : Genera k) (w : List (Fin k)) (p q : Bool) : par (G.gen w p).1 q = q := by
  induction w generalizing p with
  | nil => rfl
  | cons y w ih =>
    show par (G.gen w (p ^^ G.odd y)).1 (!!q) = q
    rw [Bool.not_not]
    exact ih _

theorem gen_ne_nil (G : Genera k) {w : List (Fin k)} (h : w ≠ []) (p : Bool) :
    (G.gen w p).1 ≠ [] := by
  cases w with
  | nil => exact absurd rfl h
  | cons y w => exact List.cons_ne_nil _ _

/-! ## The two passes of a generation -/

/-- A word in Encoding E, read at the position `pos`, appends the next
    generation's word in Encodings L and R, and leaves the pointer at the
    next generation's position. -/
theorem out_word {G : Genera k} {rs : List Nat} (hrs : Fit G rs) (w : List (Fin k)) {P : Nat}
    {pos : Bool} (hP : P % (14 * unit k) = ph k pos) :
    out rs (word G w) P = wordLR G false (G.gen w pos).1 ∧
      (P + (word G w).length) % (14 * unit k) = ph k (G.gen w pos).2 := by
  induction w generalizing P pos with
  | nil => exact ⟨rfl, hP⟩
  | cons y w ih =>
    have ha : unit k = 28 * (k + 1) := rfl
    obtain ⟨h1, h2⟩ := ih (phase_encE G y (c := 0) hP (by omega))
    constructor
    · show out rs (encE G y ++ word G w) P =
        encLR G false (G.prod y pos).1 ++ (encLR G (!false) (G.prod y pos).2 ++
          wordLR G (!!false) (G.gen w (pos ^^ G.odd y)).1)
      rw [out_append, out_encE hrs y hP, h1, List.append_assoc]
      rfl
    · show (P + (encE G y ++ word G w).length) % _ = ph k (G.gen w (pos ^^ G.odd y)).2
      rw [List.length_append, ← Nat.add_assoc]
      exact h2

/-- A word in Encodings L and R without the halt symbol, read at either
    position, appends the same word in Encoding E. -/
theorem out_wordLR {G : Genera k} {rs : List Nat} (hrs : Fit G rs) (v : List (Fin k))
    (hv : G.halt ∉ v) (b : Bool) {P : Nat} {pos : Bool} (hP : P % (14 * unit k) = ph k pos) :
    out rs (wordLR G b v) P = word G v ∧
      (P + (wordLR G b v).length) % (14 * unit k) = ph k (par v pos) := by
  induction v generalizing b P pos with
  | nil => exact ⟨rfl, hP⟩
  | cons y v ih =>
    have ha : unit k = 28 * (k + 1) := rfl
    have hy : y ≠ G.halt := fun h => hv (by rw [← h]; exact List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := ih (fun h => hv (List.mem_cons_of_mem _ h)) (!b)
      (phase_encLR G b hy (c := 0) hP (by omega))
    constructor
    · show out rs (encLR G b y ++ wordLR G (!b) v) P = encE G y ++ word G v
      rw [out_append, out_encLR hrs b y hP, core_tail G y hy, h1]
    · show (P + (encLR G b y ++ wordLR G (!b) v).length) % _ = ph k (par v (!pos))
      rw [List.length_append, ← Nat.add_assoc]
      exact h2

/-- One generation without the halt symbol: from the encoding of a word,
    with the pointer at its position, to the encoding of the next. -/
theorem generation {G : Genera k} {rs : List Nat} (hrs : Fit G rs) (c : Genera.Config k)
    (hne : c.word ≠ []) (hh : G.halt ∉ (G.step c).word) {P : Nat}
    (hP : P % (14 * unit k) = ph k c.pos) :
    ∃ T P', 0 < T ∧
      iter (GrillTag.step rs) T ⟨word G c.word, P⟩ = ⟨word G (G.step c).word, P'⟩ ∧
      P' % (14 * unit k) = ph k (G.step c).pos := by
  obtain ⟨h1, h2⟩ := out_word hrs c.word hP
  obtain ⟨h3, h4⟩ := out_wordLR hrs (G.gen c.word c.pos).1 hh false h2
  rw [par_gen] at h4
  refine ⟨(word G c.word).length + (wordLR G false (G.gen c.word c.pos).1).length, _, ?_, ?_, h4⟩
  · have := List.length_pos_iff.2 (word_ne_nil G hne)
    omega
  · rw [iter_add, iter_word, h1, iter_word, h3]
    rfl

/-! ## While no generation has the halt symbol -/

theorem iter_succ_last {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = f (iter f n x) :=
  iter_add f n 1 x

theorem gens_ne_nil (G : Genera k) {w : List (Fin k)} (h : w ≠ []) (n : Nat) :
    (iter G.step n (Genera.init w)).word ≠ [] := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [iter_succ_last]
    exact gen_ne_nil G ih _

/-- If no generation up to the `n`th has the halt symbol, Grill Tag reaches
    the encoding of the `n`th, with the pointer at its position, after at
    least `n` steps. -/
theorem reach {G : Genera k} {rs : List Nat} (hrs : Fit G rs) {w : List (Fin k)} (hw : w ≠ [])
    (n : Nat) (hn : ∀ i, i ≤ n → G.halt ∉ (iter G.step i (Genera.init w)).word) :
    ∃ T P, n ≤ T ∧
      iter (GrillTag.step rs) T (GrillTag.init (word G w)) =
        ⟨word G (iter G.step n (Genera.init w)).word, P⟩ ∧
      P % (14 * unit k) = ph k (iter G.step n (Genera.init w)).pos := by
  induction n with
  | zero => exact ⟨0, 0, Nat.le_refl _, rfl, Nat.zero_mod _⟩
  | succ n ih =>
    obtain ⟨T, P, hT, hc, hP⟩ := ih fun i hi => hn i (by omega)
    have hh := hn (n + 1) (Nat.le_refl _)
    rw [iter_succ_last] at hh
    obtain ⟨T', P', hT', hc', hP'⟩ := generation hrs _ (gens_ne_nil G hw n) hh hP
    refine ⟨T + T', P', by omega, ?_, ?_⟩
    · rw [iter_add, hc, hc', iter_succ_last]
    · rw [iter_succ_last]
      exact hP'

/-- Among the first generations there is a first with the halt symbol, or
    none has it. -/
theorem first_halt (G : Genera k) (w : List (Fin k)) (n : Nat) :
    (∃ m, m ≤ n ∧ (∀ i, i < m → G.halt ∉ (iter G.step i (Genera.init w)).word) ∧
        G.halt ∈ (iter G.step m (Genera.init w)).word) ∨
      ∀ i, i ≤ n → G.halt ∉ (iter G.step i (Genera.init w)).word := by
  induction n with
  | zero =>
    by_cases h : G.halt ∈ (iter G.step 0 (Genera.init w)).word
    · exact Or.inl ⟨0, Nat.le_refl _, fun i hi => absurd hi (Nat.not_lt_zero _), h⟩
    · refine Or.inr fun i hi => ?_
      rw [Nat.le_zero.1 hi]
      exact h
  | succ n ih =>
    rcases ih with ⟨m, hm, h1, h2⟩ | h
    · exact Or.inl ⟨m, by omega, h1, h2⟩
    · by_cases h' : G.halt ∈ (iter G.step (n + 1) (Genera.init w)).word
      · exact Or.inl ⟨n + 1, Nat.le_refl _, fun i hi => h i (by omega), h'⟩
      · refine Or.inr fun i hi => ?_
        rcases Nat.lt_or_eq_of_le hi with hi | hi
        · exact h i (by omega)
        · rw [hi]
          exact h'

/-! ## The halt symbol -/

/-- `3 a` late, a word in Encoding E is dead, and what follows it is read
    `3 a` late too. -/
theorem dead_word {G : Genera k} {rs : List Nat} (hrs : Fit G rs) (v : List (Fin k)) {P : Nat}
    {pos : Bool} (hP : P % (14 * unit k) = ph k pos + 3 * unit k) :
    Dead rs (word G v) P ∧
      ∃ pos', (P + (word G v).length) % (14 * unit k) = ph k pos' + 3 * unit k := by
  induction v generalizing P pos with
  | nil => exact ⟨trivial, pos, hP⟩
  | cons y v ih =>
    have ha : unit k = 28 * (k + 1) := rfl
    obtain ⟨h1, pos', h2⟩ := ih (phase_encE G y hP (by omega))
    refine ⟨(dead_append ..).2 ⟨dead_encE hrs y hP, h1⟩, pos', ?_⟩
    show (P + (encE G y ++ word G v).length) % _ = _
    rw [List.length_append, ← Nat.add_assoc]
    exact h2

/-- The same for a word in Encodings L and R without the halt symbol. -/
theorem dead_wordLR {G : Genera k} {rs : List Nat} (hrs : Fit G rs) (v : List (Fin k))
    (hv : G.halt ∉ v) (b : Bool) {P : Nat} {pos : Bool}
    (hP : P % (14 * unit k) = ph k pos + 3 * unit k) :
    Dead rs (wordLR G b v) P ∧
      ∃ pos', (P + (wordLR G b v).length) % (14 * unit k) = ph k pos' + 3 * unit k := by
  induction v generalizing b P pos with
  | nil => exact ⟨trivial, pos, hP⟩
  | cons y v ih =>
    have ha : unit k = 28 * (k + 1) := rfl
    have hy : y ≠ G.halt := fun h => hv (by rw [← h]; exact List.mem_cons_self ..)
    obtain ⟨h1, pos', h2⟩ := ih (fun h => hv (List.mem_cons_of_mem _ h)) (!b)
      (phase_encLR G b hy hP (by omega))
    refine ⟨(dead_append ..).2 ⟨dead_encLR hrs b y hP, h1⟩, pos', ?_⟩
    show (P + (encLR G b y ++ wordLR G (!b) v).length) % _ = _
    rw [List.length_append, ← Nat.add_assoc]
    exact h2

/-- A word with one occurrence of `a` splits around it. -/
theorem split_single {α : Type} [DecidableEq α] (a : α) (l : List α) (hm : a ∈ l)
    (hc : l.count a ≤ 1) : ∃ A B, l = A ++ a :: B ∧ a ∉ A ∧ a ∉ B := by
  induction l with
  | nil => exact absurd hm List.not_mem_nil
  | cons x l ih =>
    by_cases hx : x = a
    · subst hx
      refine ⟨[], l, rfl, List.not_mem_nil, ?_⟩
      rw [List.count_cons_self] at hc
      exact List.count_eq_zero.1 (by omega)
    · have hm' : a ∈ l := by
        rcases List.mem_cons.1 hm with h | h
        · exact absurd h.symm hx
        · exact h
      rw [List.count_cons_of_ne hx] at hc
      obtain ⟨A, B, rfl, hA, hB⟩ := ih hm' hc
      refine ⟨x :: A, B, rfl, fun h => ?_, hB⟩
      rcases List.mem_cons.1 h with h | h
      · exact hx h.symm
      · exact hA h

/-- A word in Encodings L and R with the halt symbol once: Grill Tag empties
    it. -/
theorem halting_LR {G : Genera k} {rs : List Nat} (hrs : Fit G rs) (A B : List (Fin k))
    (hA : G.halt ∉ A) (hB : G.halt ∉ B) (b : Bool) {P : Nat} {pos : Bool}
    (hP : P % (14 * unit k) = ph k pos) :
    ∃ T, (iter (GrillTag.step rs) T ⟨wordLR G b (A ++ G.halt :: B), P⟩).word = [] := by
  obtain ⟨h1, h2⟩ := out_wordLR hrs A hA b hP
  have h3 := out_encLR hrs (par A b) G.halt h2
  have h4 := phase_encLR_halt G (par A b) h2
  obtain ⟨d1, pos1, h5⟩ := dead_wordLR hrs B hB (!par A b) h4
  obtain ⟨d2, pos2, h6⟩ := dead_word hrs A h5
  have d3 := dead_core hrs G.halt (tail G G.halt) h6
  have hd : Dead rs
      (wordLR G (!par A b) B ++ word G A ++ core k G.halt.val (tail G G.halt))
      (P + (wordLR G b A).length + (encLR G (par A b) G.halt).length) := by
    refine (dead_append ..).2 ⟨(dead_append ..).2 ⟨d1, d2⟩, ?_⟩
    rw [List.length_append, ← Nat.add_assoc]
    exact d3
  obtain ⟨T, hT⟩ := drain _ _ _ hd
  refine ⟨(wordLR G b A).length + ((encLR G (par A b) G.halt).length + T), ?_⟩
  rw [wordLR_append]
  show (iter (GrillTag.step rs) _
    ⟨wordLR G b A ++ (encLR G (par A b) G.halt ++ wordLR G (!par A b) B), P⟩).word = []
  rw [iter_add, iter_block, h1, iter_add, List.append_assoc, iter_block, h3]
  exact hT

/-- The generation that brings the halt symbol in, once: Grill Tag empties
    the encoding of the word before it. -/
theorem halting_generation {G : Genera k} {rs : List Nat} (hrs : Fit G rs)
    (c : Genera.Config k) (hm : G.halt ∈ (G.step c).word)
    (hc : (G.step c).word.count G.halt ≤ 1) {P : Nat} (hP : P % (14 * unit k) = ph k c.pos) :
    ∃ T, (iter (GrillTag.step rs) T ⟨word G c.word, P⟩).word = [] := by
  obtain ⟨h1, h2⟩ := out_word hrs c.word hP
  obtain ⟨A, B, hAB, hA, hB⟩ := split_single G.halt _ hm hc
  replace hAB : (G.gen c.word c.pos).1 = A ++ G.halt :: B := hAB
  rw [hAB] at h1
  obtain ⟨T, hT⟩ := halting_LR hrs A B hA hB false h2
  refine ⟨(word G c.word).length + T, ?_⟩
  rw [iter_add, iter_word, h1]
  exact hT

/-- If the `m`th generation is the first with the halt symbol, Grill Tag
    halts. -/
theorem halts_of_first {G : Genera k} {rs : List Nat} (hrs : Fit G rs) (w : List (Fin k))
    (h : G.Normal w) (m : Nat)
    (hlt : ∀ i, i < m → G.halt ∉ (iter G.step i (Genera.init w)).word)
    (hm : G.halt ∈ (iter G.step m (Genera.init w)).word) :
    GrillTag.Halts rs (word G w) := by
  cases m with
  | zero => exact absurd hm h.start
  | succ n =>
    have hc := h.single (n + 1) hlt
    obtain ⟨T, P, _, hT, hP⟩ := reach hrs h.ne_nil n fun i hi => hlt i (by omega)
    rw [iter_succ_last] at hm hc
    obtain ⟨T', hT'⟩ := halting_generation hrs _ hm hc hP
    refine ⟨T + T', ?_⟩
    rw [iter_add, hT]
    exact hT'

/-! ## The theorem -/

/-- Grill Tag simulates Genera Tag, by any program that fits: on a start
    word that is `Normal`, the program empties the encoded word exactly when
    some generation of `G` has the halt symbol. -/
theorem Fit.halts_iff {G : Genera k} {rs : List Nat} (hrs : Fit G rs) (w : List (Fin k))
    (h : G.Normal w) : GrillTag.Halts rs (word G w) ↔ G.Halts w := by
  constructor
  · rintro ⟨K, hK⟩
    rcases first_halt G w K with ⟨m, _, _, hm⟩ | hno
    · exact ⟨m, hm⟩
    · obtain ⟨T, P, hT, hc, _⟩ := reach hrs h.ne_nil K hno
      have he := word_nil_of_le rs hT _ hK
      rw [hc] at he
      exact absurd he (word_ne_nil G (gens_ne_nil G h.ne_nil K))
  · rintro ⟨n, hn⟩
    rcases first_halt G w n with ⟨m, _, hlt, hm⟩ | hno
    · exact halts_of_first hrs w h m hlt hm
    · exact absurd hn (hno n (Nat.le_refl _))

/-- Grill Tag simulates Genera Tag: on a start word that is `Normal`, the
    program `runs G` empties the encoded word exactly when some generation of
    `G` has the halt symbol. -/
theorem halts_iff (G : Genera k) (w : List (Fin k)) (h : G.Normal w) :
    GrillTag.Halts (runs G) (word G w) ↔ G.Halts w :=
  (fit_runs G).halts_iff w h

/-- The same with run 1 of the program lengthened by `p`: that run is never
    read on a one. -/
theorem halts_iff_pad (G : Genera k) (p : Nat) (w : List (Fin k)) (h : G.Normal w) :
    GrillTag.Halts (runsPad G p) (word G w) ↔ G.Halts w :=
  (fit_runsPad G p).halts_iff w h

end Utmost.GeneraToGrill
