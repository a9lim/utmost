import Decidability.M4N2.Narrow.N43.Tape

/-!
# Termination of a single scan

D starts as F with one extra zero on the right. A return in C
can trigger another call on a strictly shorter word. In B, two
zeros on input simply add 01 to the output.
-/

namespace Decidability.M4N2.Narrow.N43

open Tag Utmost

inductive Eval : Word → Tag → Word → Prop where
  | hit {x} : Eval (U x) b (I :: x)
  | one {x q y} : Eval x q y → Eval (I :: x) c (wrap q y)
  | pair {x y} : Eval x b y → Eval (P x) b (U y)
  | nested {x y q z} : Eval x c y → Eval y q z → Eval (P x) c (wrap q z)

theorem len {x q y} (h : Eval x q y) : (wrap q y).length = x.length + 2 := by
  induction h with
  | hit => rfl
  | @one x q y _ ih =>
    change (wrap q y).length + 1 = _
    rw [ih]
    rfl
  | @pair x y _ ih => exact congrArg (· + 2) ih
  | @nested x y q z _ _ ih jh =>
    change y.length + 1 = x.length + 2 at ih
    change (wrap q z).length + 1 = x.length + 4
    omega

theorem sound {x q y} (h : Eval x q y) (l) : Reaches machine (D x l) (ret q y l) := by
  induction h generalizing l with
  | hit => exact (pair _ _).trans ((hit _ _).trans (leftB _ _))
  | one _ ih => exact (one _ _).trans ((ih _).trans (shift _ _ _))
  | pair _ ih => exact (pair _ _).trans ((ih _).trans (leftB _ _))
  | nested _ _ ih jh =>
    exact (pair _ _).trans ((ih _).trans ((jh _).trans (shift _ _ _)))

def Total (x l : Word) : Prop := Settles (D x l) ∨ ∃ q y, Eval x q y

theorem totalN (n) (x l : Word) (hn : x.length < n) : Total x l := by
  induction n generalizing x l with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n ih =>
    match x with
    | [] => exact .inl ⟨2,rfl⟩
    | i :: x =>
      rcases bit i with rfl | rfl
      · match x with
        | [] => exact .inl ⟨2,rfl⟩
        | j :: x =>
          rcases bit j with rfl | rfl
          · change x.length + 2 < n+1 at hn
            rcases ih x (U l) (by omega) with g | ⟨q,y,g⟩
            · exact .inl (Rank.reaches_of_reaches (pair _ _) g)
            cases q with
            | b => exact .inr ⟨_,_,.pair g⟩
            | c =>
              have hl : y.length + 1 = x.length + 2 := len g
              rcases ih y (I :: l) (by omega) with h | ⟨q,z,h⟩
              · exact .inl (Rank.reaches_of_reaches ((pair _ _).trans (sound g _)) h)
              exact .inr ⟨_,_,.nested g h⟩
          exact .inr ⟨_,_,.hit⟩
      change x.length + 1 < n+1 at hn
      rcases ih x (I :: l) (by omega) with h | ⟨q,y,h⟩
      · exact .inl (Rank.reaches_of_reaches (one _ _) h)
      exact .inr ⟨_,_,.one h⟩

theorem total (x l) : Total x l := totalN (x.length+1) x l (Nat.lt_succ_self _)

end Decidability.M4N2.Narrow.N43
