import Decidability.M4N2.BDScan.Tape

/-!
# A terminating scan across the right word

Every successful return carries exactly one new cell. At a double
zero the second invocation, when needed, is still strictly shorter.
-/

namespace Decidability.M4N2.BDScan

open Utmost Variant Tag

inductive Eval : Variant → Word → Tag → Word → Prop where
  | one {v x} : Eval v (I :: x) (alter v d) (P x)
  | hit {x} : Eval swap (U x) b (H x)
  | again {x q y} : Eval keep (O :: x) q y → Eval keep (U x) q (O :: y)
  | pair {v x y} : Eval v x d y → Eval v (P x) b (J y)
  | nested {v x y q z} : Eval v x b y → Eval v y q z → Eval v (P x) (alter v q) (O :: z)

theorem len {v x q y} (h : Eval v x q y) : y.length = x.length + 1 := by
  induction h with
  | hit | one => rfl
  | again _ ih | pair _ ih => simp only [List.length_cons, ih]
  | nested _ _ ih jh => simp only [List.length_cons, jh, ih]

theorem sound {v x q y} (h : Eval v x q y) (l) :
    Reaches (machine v) (G x l) (out q y l) := by
  induction h generalizing l with
  | one => exact one _ _ _
  | hit => exact hit _ _
  | @again x q _ _ ih =>
    exact (again _ _).trans ((ih _).trans (consume keep q _ _))
  | pair _ ih => exact (pair _ _ _).trans ((ih _).trans (turn _ _ _))
  | nested _ _ ih jh => exact (pair _ _ _).trans ((ih _).trans
      ((start _ _ _).trans ((jh _).trans (consume _ _ _ _))))

theorem unique {v x q y} (h : Eval v x q y) :
    ∀ {r z}, Eval v x r z → q = r ∧ y = z := by
  induction h with
  | one | hit => intro _ _ g; cases g; exact ⟨rfl,rfl⟩
  | again _ ih =>
    intro _ _ g
    cases g with
    | again f =>
      obtain ⟨rfl,rfl⟩ := ih f
      exact ⟨rfl,rfl⟩
  | pair _ ih =>
    intro _ _ g
    cases g with
    | pair f =>
      obtain ⟨_,rfl⟩ := ih f
      exact ⟨rfl,rfl⟩
    | nested f _ => cases (ih f).1
  | nested _ _ ih jh =>
    intro _ _ g
    cases g with
    | pair f => cases (ih f).1
    | nested f r =>
      obtain ⟨_,rfl⟩ := ih f
      obtain ⟨rfl,rfl⟩ := jh r
      exact ⟨rfl,rfl⟩

def Total (v : Variant) (x l : Word) : Prop := Settles v (G x l) ∨ ∃ q y, Eval v x q y

theorem totalN (v n) (x l : Word) (hn : x.length < n) : Total v x l := by
  induction n generalizing x l with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n ih =>
    match x with
    | [] => exact .inl ⟨1,rfl⟩
    | i :: x =>
      rcases bit i with rfl | rfl
      · match x with
        | [] => exact .inl ⟨1,rfl⟩
        | j :: x =>
          change x.length + 2 < n+1 at hn
          rcases bit j with rfl | rfl
          · rcases ih x (U l) (by omega) with g | ⟨q,y,g⟩
            · exact .inl (Rank.reaches_of_reaches (pair _ _ _) g)
            cases q with
            | d => exact .inr ⟨_,_,.pair g⟩
            | b =>
              have hl := len g
              rcases ih y (I :: l) (by omega) with h | ⟨q,z,h⟩
              · exact .inl (Rank.reaches_of_reaches
                  ((pair _ _ _).trans ((sound g _).trans (start _ _ _))) h)
              exact .inr ⟨_,_,.nested g h⟩
          cases v with
          | swap => exact .inr ⟨_,_,.hit⟩
          | keep =>
            rcases ih (O :: x) (I :: l) (by rw [List.length_cons]; omega) with g | ⟨q,y,g⟩
            · exact .inl (Rank.reaches_of_reaches (again _ _) g)
            exact .inr ⟨_,_,.again g⟩
      exact .inr ⟨_,_,.one⟩

theorem total (v x l) : Total v x l := totalN v (x.length+1) x l (Nat.lt_succ_self _)

end Decidability.M4N2.BDScan
