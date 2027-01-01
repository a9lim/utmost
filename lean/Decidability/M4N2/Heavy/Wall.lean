import Utmost.HeavyReturn

/-!
# Excursions that come back give `hret`

`Utmost.HeavyReturn.reaches_left_walk` asks for `hret`: until the run settles, whenever the head
is right of `P` it is at `≤ P` again later. This file reduces that to one statement about the
machine alone, with no run and no `P` in it (`hret_of_exc`): from every configuration whose state
some move to the right enters, the run reaches a halting instruction or a cell left of its start.
At the first time the head is right of `P` after being at `≤ P`, it has just moved right, so the
run from there is such a configuration, and its return is the return `hret` wants.

The per-machine excursion lemmas are written with `RP` (`(q, p, t)` reaches `(q', p', t')` with
positions) and `HP` (`(q, p, t)` reaches a halting instruction), built from single steps
(`RP.stepL`, `RP.stepR`, `HP.of_halt`) and `RP.trans`.

The theorems use `propext` and `Quot.sound` at most.
-/

namespace Decidability.M4N2.Heavy.Wall

open Utmost

variable {m n : Nat} [NeZero n]

/-- `(q, t)` with its head on cell `p` reaches `(q', t')` with its head on `p'`. -/
def RP (M : TM m n) (q : Fin m) (p : Int) (t : Tape n) (q' : Fin m) (p' : Int) (t' : Tape n) :
    Prop :=
  ∃ k, PConf.iter M k (PConf.ofTape q p t) = PConf.ofTape q' p' t'

/-- `(q, t)` with its head on cell `p` reaches a halting instruction. -/
def HP (M : TM m n) (q : Fin m) (p : Int) (t : Tape n) : Prop :=
  ∃ k, PConf.halting M (PConf.iter M k (PConf.ofTape q p t))

theorem RP.trans {M : TM m n} {q q' q'' : Fin m} {p p' p'' : Int} {t t' t'' : Tape n}
    (h1 : RP M q p t q' p' t') (h2 : RP M q' p' t' q'' p'' t'') : RP M q p t q'' p'' t'' := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨b + a, by rw [PConf.iter_add, ha, hb]⟩

theorem HP.of_RP {M : TM m n} {q q' : Fin m} {p p' : Int} {t t' : Tape n}
    (h1 : RP M q p t q' p' t') (h2 : HP M q' p' t') : HP M q p t := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨b + a, by rw [PConf.iter_add, ha]; exact hb⟩

theorem HP.of_halt {M : TM m n} {q : Fin m} {p : Int} {t : Tape n}
    (h : M.trans q t.head = .halt) : HP M q p t :=
  ⟨0, (PConf.ofTape_trans M q p t).trans h⟩

/-- One step to the left. -/
theorem RP.stepL {M : TM m n} {q q' : Fin m} {s w : Fin n} {p : Int} {l r : List (Fin n)}
    (h : M.trans q s = .step w .L q') :
    RP M q p ⟨l, s, r⟩ q' (p - 1) ⟨l.tail, l.headD (blank n), w :: r⟩ := by
  refine ⟨1, ?_⟩
  show PConf.next M (PConf.ofTape q p ⟨l, s, r⟩) = _
  rw [PConf.next_ofTape (t := ⟨l, s, r⟩) h]
  have e : p + Dir.delta .L = p - 1 := by show p + -1 = p - 1; omega
  have hm : Tape.move .L ({ (⟨l, s, r⟩ : Tape n) with head := w }) =
      ⟨l.tail, l.headD (blank n), w :: r⟩ := by cases l <;> rfl
  rw [e, hm]

/-- One step to the right. -/
theorem RP.stepR {M : TM m n} {q q' : Fin m} {s w : Fin n} {p : Int} {l r : List (Fin n)}
    (h : M.trans q s = .step w .R q') :
    RP M q p ⟨l, s, r⟩ q' (p + 1) ⟨w :: l, r.headD (blank n), r.tail⟩ := by
  refine ⟨1, ?_⟩
  show PConf.next M (PConf.ofTape q p ⟨l, s, r⟩) = _
  rw [PConf.next_ofTape (t := ⟨l, s, r⟩) h]
  have e : p + Dir.delta .R = p + 1 := rfl
  have hm : Tape.move .R ({ (⟨l, s, r⟩ : Tape n) with head := w }) =
      ⟨w :: l, r.headD (blank n), r.tail⟩ := by cases r <;> rfl
  rw [e, hm]

/-- An excursion that comes back is a time with the head left of its start. -/
theorem exc_of_RP {M : TM m n} {q q' : Fin m} {p : Int} {t t' : Tape n}
    (h : RP M q p t q' (p - 1) t') :
    ∃ k, PConf.halting M (PConf.iter M k (PConf.ofTape q p t)) ∨
      (PConf.iter M k (PConf.ofTape q p t)).p < p := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, Or.inr ?_⟩
  rw [hk]
  show p - 1 < p
  omega

theorem exc_of_HP {M : TM m n} {q : Fin m} {p : Int} {t : Tape n} (h : HP M q p t) :
    ∃ k, PConf.halting M (PConf.iter M k (PConf.ofTape q p t)) ∨
      (PConf.iter M k (PConf.ofTape q p t)).p < p := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, Or.inl hk⟩

/-- **`hret` from excursions.** If from every configuration whose state a move to the right
    enters the run reaches a halting instruction or a cell left of its start, then from `(q, t)`
    with its head on `p ≤ P`, whenever the head is right of `P` before the run settles, it is at
    `≤ P` later or the run has settled. -/
theorem hret_of_exc {A : Mitm} {M : TM m n}
    (hexc : ∀ (q' : Fin m) (p' : Int) (t' : Tape n), HeavyReturn.EnteredR M q' →
      ∃ k, PConf.halting M (PConf.iter M k (PConf.ofTape q' p' t')) ∨
        (PConf.iter M k (PConf.ofTape q' p' t')).p < p')
    {q : Fin m} {t : Tape n} {p P : Int} (hpP : p ≤ P) :
    ∀ i, (∀ j, j ≤ i → Rank.settled A (run M j (.running q t)) = false) →
      (∀ j, j ≤ i → p - t.left.length ≤ (PConf.iter M j (PConf.ofTape q p t)).p) →
      P < (PConf.iter M i (PConf.ofTape q p t)).p →
      ∃ k, i < k ∧ (Rank.settled A (run M k (.running q t)) = true ∨
        (PConf.iter M k (PConf.ofTape q p t)).p ≤ P) := by
  intro i hns _ hi
  -- the last time at or before `i` with the head at `≤ P`
  obtain ⟨j, hji, hjP, hlast⟩ := LowCell.exists_last (P := fun j =>
    (PConf.iter M j (PConf.ofTape q p t)).p ≤ P) (t := i) ⟨0, Nat.zero_le _, hpP⟩
  have hjP' : (PConf.iter M j (PConf.ofTape q p t)).p ≤ P := hjP
  have hji' : j < i := by
    rcases Nat.lt_or_ge j i with h | h
    · exact h
    · have e : j = i := Nat.le_antisymm hji h
      rw [e] at hjP'
      exact (by omega : False).elim
  -- no halting instruction before `i`
  have hnh : ∀ j', j' < i → ¬ PConf.halting M (PConf.iter M j' (PConf.ofTape q p t)) := by
    intro j' hj' hh
    have hs := HeavyReturn.settled_of_halting A M hh
    rw [hns (j' + 1) hj'] at hs
    exact Bool.false_ne_true hs
  -- the step from `j` moved right
  have hR : (PConf.iter M (j + 1) (PConf.ofTape q p t)).p =
      (PConf.iter M j (PConf.ofTape q p t)).p + 1 := by
    rcases LowCell.iter_p_succ (hnh j hji') with h | h
    · exact (hlast (j + 1) (Nat.lt_succ_self j) hji'
        (show (PConf.iter M (j + 1) (PConf.ofTape q p t)).p ≤ P by omega)).elim
    · exact h
  have hgt : P < (PConf.iter M (j + 1) (PConf.ofTape q p t)).p := by
    have h1 : ¬ (PConf.iter M (j + 1) (PConf.ofTape q p t)).p ≤ P :=
      hlast (j + 1) (Nat.lt_succ_self j) hji'
    exact Int.not_le.mp h1
  have hent : HeavyReturn.EnteredR M (PConf.iter M (j + 1) (PConf.ofTape q p t)).q :=
    ⟨_, _, _, LowCell.trans_of_right (hnh j hji') hR⟩
  -- the configuration at `j + 1` is a zipper's
  obtain ⟨q', p', t', _, hz⟩ := LowCell.iter_ofTape M (j + 1) q p t
    (fun i' hi' => hnh i' (by omega))
  have hq' : (PConf.iter M (j + 1) (PConf.ofTape q p t)).q = q' := by rw [hz]; rfl
  have hp' : (PConf.iter M (j + 1) (PConf.ofTape q p t)).p = p' := by rw [hz]; rfl
  rw [hq'] at hent
  obtain ⟨k, hk⟩ := hexc q' p' t' hent
  have eK : PConf.iter M (k + (j + 1)) (PConf.ofTape q p t) =
      PConf.iter M k (PConf.ofTape q' p' t') := by rw [PConf.iter_add, hz]
  rcases hk with hh | hlt
  · rw [← eK] at hh
    have hs := HeavyReturn.settled_of_halting A M hh
    refine ⟨k + (j + 1) + 1, ?_, Or.inl hs⟩
    rcases Nat.lt_or_ge i (k + (j + 1) + 1) with h | h
    · exact h
    · rw [hns _ h] at hs
      exact (Bool.false_ne_true hs).elim
  · rw [← eK] at hlt
    have hle : (PConf.iter M (k + (j + 1)) (PConf.ofTape q p t)).p ≤ P := by omega
    refine ⟨k + (j + 1), ?_, Or.inr hle⟩
    rcases Nat.lt_or_ge i (k + (j + 1)) with h | h
    · exact h
    · exact (hlast (k + (j + 1)) (by omega) h hle).elim

/-! ## Excursions cell by cell, on two symbols

`Ret M X u s u'`: `X` on the first cell of `u`, whatever lies to its left, comes back one cell
left of where it started, in `s`, with `u'` from its old cell on. `Hlt M X u`: it halts first.
The composition lemmas build an excursion from its first step, the excursions it makes further
right, and the step that leaves to the left. #18, #40 and #44 state their excursion rules with
them (each file sets `Ret := Wall.Ret machine`). -/

abbrev Sym := Fin 2

/-- The head of a half-tape, blank beyond its end. -/
def hd0 (l : List Sym) : Sym := l.headD (blank 2)

theorem sym_cases (x : Sym) : x = 0 ∨ x = 1 := by
  revert x; decide

theorem hd0_nil : hd0 [] = 0 := rfl

/-- `X` on the first cell of `u`, whatever lies left, comes back one cell left in `s`, with `u'`
    from its old cell on. -/
def Ret (M : TM m 2) (X : Fin m) (u : List Sym) (s : Fin m) (u' : List Sym) : Prop :=
  ∀ (l : List Sym) (p : Int), RP M X p ⟨l, hd0 u, u.tail⟩ s (p - 1) ⟨l.tail, hd0 l, u'⟩

/-- `X` on the first cell of `u` halts before it comes back. -/
def Hlt (M : TM m 2) (X : Fin m) (u : List Sym) : Prop :=
  ∀ (l : List Sym) (p : Int), HP M X p ⟨l, hd0 u, u.tail⟩

/-- Leave to the left at once. -/
theorem ret_L {M : TM m 2} {X s : Fin m} {x z : Sym} {u : List Sym} (hx : hd0 u = x)
    (h : M.trans X x = .step z .L s) : Ret M X u s (z :: u.tail) := by
  intro l p
  rw [hx]
  exact RP.stepL h

/-- Right, an excursion, then left. -/
theorem ret_RL {M : TM m 2} {X X' s s' : Fin m} {x y z : Sym} {u v : List Sym}
    (hx : hd0 u = x) (h1 : M.trans X x = .step y .R X') (hs : Ret M X' u.tail s v)
    (h2 : M.trans s y = .step z .L s') : Ret M X u s' (z :: v) := by
  intro l p
  rw [hx]
  have hm := hs (y :: l) (p + 1)
  rw [show p + 1 - 1 = p by omega] at hm
  exact (RP.stepR h1).trans (hm.trans (RP.stepL h2))

/-- Right, an excursion, right, an excursion, then left. -/
theorem ret_RRL {M : TM m 2} {X X' X'' s s' s'' : Fin m} {x y z z' : Sym} {u v v' : List Sym}
    (hx : hd0 u = x) (h1 : M.trans X x = .step y .R X') (hs : Ret M X' u.tail s v)
    (h2 : M.trans s y = .step z .R X'') (hs' : Ret M X'' v s' v')
    (h3 : M.trans s' z = .step z' .L s'') : Ret M X u s'' (z' :: v') := by
  intro l p
  rw [hx]
  have hm := hs (y :: l) (p + 1)
  have hm' := hs' (z :: l) (p + 1)
  rw [show p + 1 - 1 = p by omega] at hm hm'
  exact (RP.stepR h1).trans (hm.trans ((RP.stepR h2).trans (hm'.trans (RP.stepL h3))))

theorem hlt_now {M : TM m 2} {X : Fin m} {x : Sym} {u : List Sym} (hx : hd0 u = x)
    (h : M.trans X x = .halt) : Hlt M X u := by
  intro l p
  exact HP.of_halt (by rw [show (Tape.mk l (hd0 u) u.tail).head = x from hx]; exact h)

theorem hlt_R {M : TM m 2} {X X' : Fin m} {x y : Sym} {u : List Sym} (hx : hd0 u = x)
    (h1 : M.trans X x = .step y .R X') (hs : Hlt M X' u.tail) : Hlt M X u := by
  intro l p
  rw [hx]
  exact HP.of_RP (RP.stepR h1) (hs (y :: l) (p + 1))

theorem hlt_RR {M : TM m 2} {X X' X'' s : Fin m} {x y z : Sym} {u v : List Sym}
    (hx : hd0 u = x) (h1 : M.trans X x = .step y .R X') (hs : Ret M X' u.tail s v)
    (h2 : M.trans s y = .step z .R X'') (hs' : Hlt M X'' v) : Hlt M X u := by
  intro l p
  rw [hx]
  have hm := hs (y :: l) (p + 1)
  rw [show p + 1 - 1 = p by omega] at hm
  exact HP.of_RP ((RP.stepR h1).trans (hm.trans (RP.stepR h2))) (hs' (z :: l) (p + 1))

end Decidability.M4N2.Heavy.Wall
