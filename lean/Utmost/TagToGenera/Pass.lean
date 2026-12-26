import Utmost.TagToGenera.Levels

/-!
# From 2-tag systems to Genera Tag: passes

The run of `pass` (`Utmost/TagToGenera/Levels.lean`) against the run of the
tag system. A word of leaves and a position stand for the tag word `tagOf`:
the tag symbols among the leaves, in order, less the first one at position 1.

A symbol at an even index of a tag word is read whatever is appended later,
since a step removes two symbols from the front. So the symbols a pass reads
are `evens` of the word it starts on, and:

- `mem_halt_pass`, `count_halt_pass`: `pass` makes one halt leaf for each
  halting symbol in `evens (tagOf c)`;
- `tagOf_pass`: if there is none, and the tag run never gets shorter than two
  symbols, the tag system reaches `tagOf (pass S c)` in at least one step.

From these, for a tag system that is never short on `w`:
`tag_halts_of_pass`, `pass_halts_of_tag` (halting, both ways) and
`count_halt_iter` (the first word with a halt leaf has as many as the tag
word had halting symbols at even indices).
-/

namespace Utmost

namespace TagToGenera

/-! ## A pass of a tag system -/

section TagPass

variable {α : Type}

theorem evens_append_even : ∀ (v w : List α), v.length % 2 = 0 →
    evens (v ++ w) = evens v ++ evens w
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | a :: b :: v, w, h => by
    have := evens_append_even v w (by simp only [List.length_cons] at h; omega)
    simp [this]

theorem evens_append_odd : ∀ (v w : List α), v.length % 2 = 1 →
    evens (v ++ w) = evens v ++ odds w
  | [], _, h => by simp at h
  | [_], _, _ => by simp
  | a :: b :: v, w, h => by
    have := evens_append_odd v w (by simp only [List.length_cons] at h; omega)
    simp [this]

theorem mem_evens_append {a : α} : ∀ (v w : List α), a ∈ evens v → a ∈ evens (v ++ w)
  | [], _, h => by simp at h
  | [b], w, h => by
    have : a = b := by simpa using h
    simp [this]
  | b :: c :: v, w, h => by
    have h' : a = b ∨ a ∈ evens v := by simpa using h
    cases h' with
    | inl h' => simp [h']
    | inr h' =>
      have := mem_evens_append v w h'
      simp [this]

theorem evens_map {β : Type} (f : α → β) : ∀ l : List α, evens (l.map f) = (evens l).map f
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have := evens_map f l
    simp [this]

theorem countP_eq_zero_of {p : α → Bool} {l : List α} (h : ∀ a ∈ l, p a = false) :
    l.countP p = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : p a = false := h a (by simp)
    have := ih fun b hb => h b (by simp [hb])
    simp [ha, this]

theorem of_countP_eq_zero {p : α → Bool} {l : List α} (h : l.countP p = 0) :
    ∀ a ∈ l, p a = false := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · cases hp : p b with
      | false => rfl
      | true =>
        rw [if_pos hp] at h
        omega
    · exact ih (by omega) b hb

theorem neverShort_run {S : TwoTag α} {w : List α} (hs : S.NeverShort w) (j : Nat) :
    S.NeverShort (S.run j w) := by
  intro i
  rw [← TwoTag.run_add]
  exact hs (j + i)

/-- One pass over a word, if the run from it never gets short and no symbol
    at an even index is a halting symbol: the productions of the symbols at
    even indices, less the first symbol if the word has odd length. -/
theorem run_pass {S : TwoTag α} {u : List α} (hs : S.NeverShort u)
    (hu : ∀ a ∈ evens u, (S.prod a).isSome = true) :
    ∃ n, 0 < n ∧ S.run n u = ((evens u).flatMap S.out).drop (u.length % 2) := by
  have h2 : 2 ≤ u.length := hs 0
  rcases Nat.mod_two_eq_zero_or_one u.length with h | h
  · refine ⟨u.length / 2, by omega, ?_⟩
    rw [h, TwoTag.run_pass_even S u h hu]
    rfl
  · have hne : u ≠ [] := by
      intro e
      simp [e] at h2
    obtain ⟨v, c, rfl⟩ : ∃ v c, u = v ++ [c] :=
      ⟨u.dropLast, u.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    have hv : v.length = 2 * (v.length / 2) := by
      simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
    have hev : evens (v ++ [c]) = evens v ++ [c] := by
      rw [evens_append_even v [c] (by omega)]
      rfl
    have hv' : ∀ a ∈ evens v, (S.prod a).isSome = true := fun a ha =>
      hu a (by rw [hev]; simp [ha])
    have hc : (S.prod c).isSome = true := hu c (by rw [hev]; simp)
    have h₁ := (TwoTag.run_pass_even_acc S (v.length / 2) v [c] hv hv').1
    have hlen := hs (v.length / 2)
    rw [h₁] at hlen
    cases hX : (evens v).flatMap S.out with
    | nil =>
      rw [hX] at hlen
      simp at hlen
    | cons d rest =>
      refine ⟨v.length / 2 + 1, by omega, ?_⟩
      rw [TwoTag.run_add, h₁, hX, hev, List.flatMap_append, hX, h]
      show S.step (c :: d :: rest) = _
      rw [TwoTag.step_cons_cons S c d rest hc]
      simp

/-- A halting symbol at an even index is reached. -/
theorem halts_of_read_halt (S : TwoTag α) : ∀ (v acc : List α),
    (∃ a ∈ evens v, S.prod a = none) → ∃ n, S.isHalted (S.run n (v ++ acc)) = true
  | [], _, h => by
    obtain ⟨a, ha, _⟩ := h
    simp at ha
  | [b], acc, h => by
    obtain ⟨a, ha, hp⟩ := h
    have : a = b := by simpa using ha
    subst this
    refine ⟨0, ?_⟩
    cases acc with
    | nil => rfl
    | cons d acc => simp [TwoTag.run, TwoTag.isHalted, hp]
  | b :: c :: v, acc, h => by
    cases hb : S.prod b with
    | none => exact ⟨0, by simp [TwoTag.run, TwoTag.isHalted, hb]⟩
    | some p =>
      obtain ⟨a, ha, hp⟩ := h
      have ha' : a ∈ evens v := by
        have h' : a = b ∨ a ∈ evens v := by simpa using ha
        cases h' with
        | inl e =>
          rw [e, hb] at hp
          cases hp
        | inr h' => exact h'
      obtain ⟨n, hn⟩ := halts_of_read_halt S v (acc ++ p) ⟨a, ha', hp⟩
      refine ⟨n + 1, ?_⟩
      have hstep : S.step (b :: c :: v ++ acc) = v ++ (acc ++ p) := by
        simp [TwoTag.step, hb]
      show S.isHalted (S.run n (S.step (b :: c :: v ++ acc))) = true
      rw [hstep]
      exact hn

/-- A halted word of at least two symbols starts with a halting symbol. -/
theorem read_halt_of_isHalted (S : TwoTag α) (u : List α) (h2 : 2 ≤ u.length)
    (hh : S.isHalted u = true) : ∃ a ∈ evens u, S.prod a = none := by
  match u, h2 with
  | a :: b :: rest, _ =>
    refine ⟨a, by simp, ?_⟩
    simpa [TwoTag.isHalted] using hh

end TagPass

variable {k : Nat}

/-! ## The tag word of a word of leaves -/

/-- The tag symbols of a word of leaves, in order. -/
def tags : List (Leaf k) → List (Fin k)
  | [] => []
  | .tag a :: L => a :: tags L
  | .eps :: L => tags L
  | .halt :: L => tags L

theorem tags_append (L L' : List (Leaf k)) : tags (L ++ L') = tags L ++ tags L' := by
  induction L with
  | nil => rfl
  | cons l L ih => cases l <;> simp [tags, ih]

theorem tags_replicate_eps (n : Nat) : tags (List.replicate n (Leaf.eps : Leaf k)) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, tags, ih]

theorem tags_map_tag (w : List (Fin k)) : tags (w.map Leaf.tag) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [tags, ih]

theorem tags_leaves (S : TwoTag (Fin k)) (a : Fin k) : tags (leaves S a) = S.out a := by
  unfold leaves TwoTag.out
  cases S.prod a with
  | none => rfl
  | some p => simp [tags_map_tag]

theorem count_halt_replicate_eps (n : Nat) :
    (List.replicate n (Leaf.eps : Leaf k)).count .halt = 0 := by
  simp [List.count_replicate]

theorem count_halt_leaves (S : TwoTag (Fin k)) (a : Fin k) :
    (leaves S a).count .halt = if (S.prod a).isNone then 1 else 0 := by
  unfold leaves
  cases S.prod a with
  | none => rfl
  | some p =>
    have : Leaf.halt ∉ p.map Leaf.tag := by simp
    simp [List.count_eq_zero.mpr this]

/-- The tag symbols after a pass: the productions of the symbols read. -/
theorem tags_passWord (S : TwoTag (Fin k)) (L : List (Leaf k)) (p : Bool) :
    tags (passWord S L p) = (evens ((tags L).drop p.toNat)).flatMap S.out := by
  induction L generalizing p with
  | nil => simp [passWord, tags]
  | cons l L ih =>
    cases l with
    | tag a =>
      cases p with
      | false =>
        simp [passWord, passBlk, Leaf.isTag, tags, tags_append, tags_replicate_eps, tags_leaves,
          ih, odds]
      | true =>
        simp [passWord, passBlk, Leaf.isTag, tags, tags_append, tags_replicate_eps, ih]
    | eps => simp [passWord, passBlk, Leaf.isTag, tags, tags_append, tags_replicate_eps, ih]
    | halt => simp [passWord, passBlk, Leaf.isTag, tags, tags_append, tags_replicate_eps, ih]

/-- The halt leaves after a pass: one for each halting symbol read. -/
theorem count_halt_passWord (S : TwoTag (Fin k)) (L : List (Leaf k)) (p : Bool) :
    (passWord S L p).count .halt =
      (evens ((tags L).drop p.toNat)).countP (fun a => (S.prod a).isNone) := by
  induction L generalizing p with
  | nil => simp [passWord, tags]
  | cons l L ih =>
    cases l with
    | tag a =>
      cases p with
      | false =>
        simp [passWord, passBlk, Leaf.isTag, tags, List.count_append, count_halt_replicate_eps,
          count_halt_leaves, ih, odds, List.countP_cons]
        omega
      | true =>
        simp [passWord, passBlk, Leaf.isTag, tags, List.count_append, count_halt_replicate_eps,
          ih]
    | eps =>
      simp [passWord, passBlk, Leaf.isTag, tags, List.count_append, count_halt_replicate_eps, ih]
    | halt =>
      simp [passWord, passBlk, Leaf.isTag, tags, List.count_append, count_halt_replicate_eps, ih]

/-- The position after a word of leaves moves once for each tag symbol. -/
theorem endPos_eq (L : List (Leaf k)) (p : Bool) :
    endPos L p = (p ^^ decide ((tags L).length % 2 = 1)) := by
  induction L generalizing p with
  | nil => simp [endPos, tags]
  | cons l L ih =>
    cases l with
    | tag a =>
      rcases Nat.mod_two_eq_zero_or_one (tags L).length with h | h
      · have h' : ((tags L).length + 1) % 2 = 1 := by omega
        cases p <;> simp [endPos, Leaf.isTag, tags, ih, h, h']
      · have h' : ((tags L).length + 1) % 2 = 0 := by omega
        cases p <;> simp [endPos, Leaf.isTag, tags, ih, h, h']
    | eps => simp [endPos, Leaf.isTag, tags, ih]
    | halt => simp [endPos, Leaf.isTag, tags, ih]

/-- The tag word a word of leaves and a position stand for: the tag symbols
    in order, less the first if the position is 1. -/
def tagOf (c : List (Leaf k) × Bool) : List (Fin k) := (tags c.1).drop c.2.toNat

theorem tagOf_start (w : List (Fin k)) : tagOf (start w) = w := by
  simp [tagOf, start, tags_map_tag]

theorem count_halt_pass (S : TwoTag (Fin k)) (c : List (Leaf k) × Bool) :
    (pass S c).1.count .halt = (evens (tagOf c)).countP (fun a => (S.prod a).isNone) :=
  count_halt_passWord S c.1 c.2

/-- A pass makes a halt leaf exactly when it reads a halting symbol. -/
theorem mem_halt_pass (S : TwoTag (Fin k)) (c : List (Leaf k) × Bool) :
    Leaf.halt ∈ (pass S c).1 ↔ ∃ a ∈ evens (tagOf c), S.prod a = none := by
  rw [← List.count_pos_iff, count_halt_pass, List.countP_pos_iff]
  constructor
  · rintro ⟨a, ha, hp⟩
    exact ⟨a, ha, by simpa using hp⟩
  · rintro ⟨a, ha, hp⟩
    exact ⟨a, ha, by simp [hp]⟩

/-- A pass that reads no halting symbol is at least one step of the tag
    system, if the run from the tag word never gets short. -/
theorem tagOf_pass (S : TwoTag (Fin k)) (c : List (Leaf k) × Bool)
    (hs : S.NeverShort (tagOf c)) (hu : ∀ a ∈ evens (tagOf c), (S.prod a).isSome = true) :
    ∃ n, 0 < n ∧ S.run n (tagOf c) = tagOf (pass S c) := by
  obtain ⟨n, hn, hrun⟩ := run_pass hs hu
  refine ⟨n, hn, ?_⟩
  rw [hrun]
  have h2 : 2 ≤ (tagOf c).length := hs 0
  obtain ⟨L, p⟩ := c
  simp only [tagOf, pass, tags_passWord, endPos_eq] at h2 ⊢
  congr 1
  rw [List.length_drop] at h2 ⊢
  rcases Nat.mod_two_eq_zero_or_one (tags L).length with h | h
  · cases p
    · simp [h]
    · have : ((tags L).length - 1) % 2 = 1 := by
        simp only [Bool.toNat_true] at h2
        omega
      simp [h, this]
  · cases p
    · simp [h]
    · have : ((tags L).length - 1) % 2 = 0 := by omega
      simp [h, this]

/-- What a pass does, by cases: it reads a halting symbol and makes a halt
    leaf, or it reads none and the tag system follows. -/
theorem pass_cases (S : TwoTag (Fin k)) (c : List (Leaf k) × Bool)
    (hs : S.NeverShort (tagOf c)) :
    (Leaf.halt ∈ (pass S c).1 ∧ ∃ a ∈ evens (tagOf c), S.prod a = none) ∨
      (Leaf.halt ∉ (pass S c).1 ∧ ∃ n, 0 < n ∧ S.run n (tagOf c) = tagOf (pass S c)) := by
  rcases Nat.eq_zero_or_pos ((pass S c).1.count .halt) with h0 | hpos
  · refine Or.inr ⟨List.count_eq_zero.mp h0, tagOf_pass S c hs ?_⟩
    rw [count_halt_pass] at h0
    intro a ha
    have := of_countP_eq_zero h0 a ha
    cases hp : S.prod a with
    | none => simp [hp] at this
    | some p => rfl
  · have hm := List.count_pos_iff.mp hpos
    exact Or.inl ⟨hm, (mem_halt_pass S c).mp hm⟩

/-! ## The two runs -/

section Runs

variable (S : TwoTag (Fin k)) (w : List (Fin k))

theorem halt_not_mem_start : Leaf.halt ∉ (start w).1 := by
  simp [start]

/-- While no word of leaves has a halt leaf, the tag run goes through the tag
    words of the run of `pass`. -/
theorem tagOf_iter (hs : S.NeverShort w) (n : Nat)
    (hn : ∀ i, i ≤ n → Leaf.halt ∉ (iter (pass S) i (start w)).1) :
    ∃ j, S.run j w = tagOf (iter (pass S) n (start w)) := by
  induction n with
  | zero => exact ⟨0, (tagOf_start w).symm⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ := ih fun i hi => hn i (by omega)
    have hs' : S.NeverShort (tagOf (iter (pass S) n (start w))) := by
      rw [← hj]
      exact neverShort_run hs j
    rcases pass_cases S _ hs' with ⟨hm, _⟩ | ⟨_, m, _, hm⟩
    · have hfree := hn (n + 1) (Nat.le_refl _)
      rw [iter_succ'] at hfree
      exact absurd hm hfree
    · exact ⟨j + m, by rw [TwoTag.run_add, hj, hm, iter_succ']⟩

/-- The first word of leaves with a halt leaf has as many as the tag word
    before it has halting symbols at even indices. -/
theorem count_halt_iter (hs : S.NeverShort w)
    (h1 : ∀ j, (evens (S.run j w)).countP (fun a => (S.prod a).isNone) ≤ 1) (n : Nat)
    (hn : ∀ i, i < n → Leaf.halt ∉ (iter (pass S) i (start w)).1) :
    (iter (pass S) n (start w)).1.count .halt ≤ 1 := by
  cases n with
  | zero =>
    have := List.count_eq_zero.mpr (halt_not_mem_start w)
    show (start w).1.count .halt ≤ 1
    omega
  | succ n =>
    obtain ⟨j, hj⟩ := tagOf_iter S w hs n fun i hi => hn i (by omega)
    rw [iter_succ', count_halt_pass, ← hj]
    exact h1 j

/-- The tag system halts, or the first `n + 1` words of leaves have no halt
    leaf. -/
theorem tag_halts_or_free (hs : S.NeverShort w) (n : Nat) :
    S.Halts w ∨ ∀ i, i ≤ n → Leaf.halt ∉ (iter (pass S) i (start w)).1 := by
  induction n with
  | zero =>
    refine Or.inr fun i hi => ?_
    have : i = 0 := by omega
    subst this
    exact halt_not_mem_start w
  | succ n ih =>
    rcases ih with ih | ih
    · exact Or.inl ih
    · obtain ⟨j, hj⟩ := tagOf_iter S w hs n ih
      have hs' : S.NeverShort (tagOf (iter (pass S) n (start w))) := by
        rw [← hj]
        exact neverShort_run hs j
      rcases pass_cases S _ hs' with ⟨_, hr⟩ | ⟨hm, _⟩
      · obtain ⟨m, hm⟩ := halts_of_read_halt S _ [] hr
        refine Or.inl ⟨j + m, ?_⟩
        rw [TwoTag.run_add, hj]
        rw [List.append_nil] at hm
        exact hm
      · refine Or.inr fun i hi => ?_
        rcases Nat.lt_or_ge n i with hi' | hi'
        · have : i = n + 1 := Nat.le_antisymm hi hi'
          subst this
          rw [iter_succ']
          exact hm
        · exact ih i hi'

/-- If some word of leaves has a halt leaf, the tag system halts. -/
theorem tag_halts_of_pass (hs : S.NeverShort w)
    (h : ∃ n, Leaf.halt ∈ (iter (pass S) n (start w)).1) : S.Halts w := by
  obtain ⟨n, hn⟩ := h
  rcases tag_halts_or_free S w hs n with h | h
  · exact h
  · exact absurd hn (h n (Nat.le_refl _))

/-- If the tag system halts, some word of leaves has a halt leaf. -/
theorem pass_halts_of_tag (hs : S.NeverShort w) (h : S.Halts w) :
    ∃ n, Leaf.halt ∈ (iter (pass S) n (start w)).1 := by
  have aux : ∀ n, (∃ i, Leaf.halt ∈ (iter (pass S) i (start w)).1) ∨
      ∃ j, n ≤ j ∧ S.run j w = tagOf (iter (pass S) n (start w)) := by
    intro n
    induction n with
    | zero => exact Or.inr ⟨0, Nat.le_refl _, (tagOf_start w).symm⟩
    | succ n ih =>
      rcases ih with ih | ⟨j, hnj, hj⟩
      · exact Or.inl ih
      · have hs' : S.NeverShort (tagOf (iter (pass S) n (start w))) := by
          rw [← hj]
          exact neverShort_run hs j
        rcases pass_cases S _ hs' with ⟨hm, _⟩ | ⟨_, m, hm0, hm⟩
        · exact Or.inl ⟨n + 1, by rw [iter_succ']; exact hm⟩
        · exact Or.inr ⟨j + m, by omega, by rw [TwoTag.run_add, hj, hm, iter_succ']⟩
  obtain ⟨K, hK⟩ := h
  rcases aux (K + 1) with h | ⟨j, hKj, hj⟩
  · exact h
  · -- the tag run halted before step `j`, so the word it is at is halted
    have hrun : S.run j w = S.run K w := by
      rw [show j = K + (j - K) from by omega, TwoTag.run_add, TwoTag.run_of_isHalted _ _ _ hK]
    have hh : S.isHalted (tagOf (iter (pass S) (K + 1) (start w))) = true := by
      rw [← hj, hrun]
      exact hK
    have h2 : 2 ≤ (tagOf (iter (pass S) (K + 1) (start w))).length := by
      rw [← hj]
      exact hs j
    refine ⟨K + 1 + 1, ?_⟩
    rw [iter_succ', mem_halt_pass]
    exact read_halt_of_isHalted S _ h2 hh

end Runs

end TagToGenera

end Utmost
