import Universality.M2N17

/-!
# `TransformSpec` for the `(2,17)` candidate: work in progress

Lemmas towards `M2N17.TransformSpec`. Nothing here is imported elsewhere.
-/

namespace Utmost

namespace M2N17

open List (replicate)

/-! ## `locate` -/

theorem locate_cons_lt (f : List Nat) (P : Prog) (u : Nat) (h : u < f.length) :
    locate (f :: P) u = some (0, u) := by
  simp [locate, h]

theorem locate_cons_ge (f : List Nat) (P : Prog) (u : Nat) :
    locate (f :: P) (f.length + 1 + u) = (locate P u).map fun p => (p.1 + 1, p.2) := by
  have h1 : ¬ (f.length + 1 + u < f.length) := by omega
  have h2 : ¬ (f.length + 1 + u = f.length) := by omega
  have h3 : f.length + 1 + u - f.length - 1 = u := by omega
  simp only [locate, h1, h2, if_false, h3]

section Compile

variable {k : Nat} (S : TwoTag (Fin k))

theorem length_seg (b : Fin k) : (seg S b).length = 3 := by
  unfold seg; split <;> rfl

theorem length_flatMap_seg (p : List (Fin k)) : (p.flatMap (seg S)).length = 3 * p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [List.flatMap_cons, length_seg, ih]; omega

theorem length_famBody (i : Nat) : (famBody S i).length = 3 * (prodAt S i).length + 2 := by
  rw [famBody, List.length_append, length_flatMap_seg]; rfl

theorem length_fam (i : Nat) : (fam S i).length = 3 * (prodAt S i).length + 4 := by
  have := length_famBody S i
  simp [fam, List.length_tail]; omega

theorem base_succ (i : Nat) : base S (i + 1) = base S i + (fam S i).length + 1 := by
  rw [length_fam]; rfl

theorem base_ge (i : Nat) : 8 ≤ base S i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [base_succ]; omega

theorem base_mono {i j : Nat} (h : i ≤ j) : base S i ≤ base S j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [base_succ]; omega

/-- Past `n` families of symbols. -/
theorem locate_range (rest : Prog) (n i u : Nat) :
    locate ((List.range' i n).map (fam S) ++ rest) (base S (i + n) - base S i + u)
      = (locate rest u).map fun p => (p.1 + n, p.2) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have hb := base_succ S i
    have hm := base_mono S (show i + 1 ≤ i + 1 + n by omega)
    have e : base S (i + (n + 1)) - base S i + u
        = (fam S i).length + 1 + (base S (i + 1 + n) - base S (i + 1) + u) := by
      have : i + (n + 1) = i + 1 + n := by omega
      rw [this]; omega
    rw [List.range'_succ, List.map_cons, List.cons_append, e, locate_cons_ge, ih (i + 1),
      Option.map_map]
    rfl

/-- Inside the family of symbol `j`. -/
theorem locate_fam (rest : Prog) (n i j off : Nat) (hj : i ≤ j) (hjn : j < i + n)
    (hoff : off < (fam S j).length) :
    locate ((List.range' i n).map (fam S) ++ rest) (base S j - base S i + off)
      = some (j - i, off) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.cons_append]
    by_cases hij : j = i
    · subst hij
      have : base S j - base S j + off = off := by omega
      rw [this, locate_cons_lt _ _ _ hoff]; simp
    · have hb := base_succ S i
      have hm := base_mono S (show i + 1 ≤ j by omega)
      have e : base S j - base S i + off
          = (fam S i).length + 1 + (base S j - base S (i + 1) + off) := by omega
      rw [e, locate_cons_ge, ih (i + 1) (by omega) (by omega)]
      simp only [Option.map_some]
      congr 2
      omega

end Compile

end M2N17

end Utmost
