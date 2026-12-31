import Decidability.M4N2.Gliders.M3.Tape

/-!
# Termination and shape of M3's right scan

A scan crossing 00 can launch a second scan on its first return.
The returned word has exactly one more cell than its input, so both
calls are strictly smaller than the original. Every return starts
with zeros followed by 110. Their parity determines the exit state.
-/

namespace Decidability.M4N2.Gliders.M3

open Utmost Tag

inductive Eval : Word → Tag → Word → Prop where
  | hit {x} : Eval (U x) b (H x)
  | one {x q y} : Eval x q y → Eval (I :: x) (flip q) (O :: y)
  | pair {x y} : Eval x d y → Eval (P x) b (J y)
  | nested {x y q z} : Eval x b y → Eval y q z → Eval (P x) (flip q) (O :: z)

theorem len {x q y} (h : Eval x q y) : y.length = x.length + 1 := by
  induction h with
  | hit => rfl
  | one _ ih | pair _ ih => simp only [List.length_cons, ih]
  | nested _ _ ih jh => simp only [List.length_cons, jh, ih]

theorem sound {x q y} (h : Eval x q y) (l) : Reaches machine (G x l) (out q y l) := by
  induction h generalizing l with
  | hit => exact hit _ _
  | one _ ih => exact (one _ _).trans ((ih _).trans (consume _ _ _))
  | pair _ ih => exact (pair _ _).trans ((ih _).trans (turn _ _))
  | nested _ _ ih jh => exact (pair _ _).trans ((ih _).trans
      ((start _ _).trans ((jh _).trans (consume _ _ _))))

inductive Normal : Word → Prop where
  | root {x} : Normal (H x)
  | more {x} : Normal x → Normal (P x)

def Shape : Tag → Word → Prop
  | b, x => Normal x
  | d, x => ∃ y, x = O :: y ∧ Normal y

theorem shift {q x} (h : Shape q x) : Shape (flip q) (O :: x) := by
  cases q with
  | b => exact ⟨_,rfl,h⟩
  | d =>
    obtain ⟨_,rfl,h⟩ := h
    exact Normal.more h

theorem shape {x q y} (h : Eval x q y) : Shape q y := by
  induction h with
  | hit => exact Normal.root
  | one _ ih | nested _ _ _ ih => exact shift ih
  | pair _ ih =>
    obtain ⟨_,rfl,_⟩ := ih
    exact Normal.root

def Total (x l : Word) : Prop := Settles (G x l) ∨ ∃ q y, Eval x q y

theorem totalN (n) (x l : Word) (hn : x.length < n) : Total x l := by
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
          rcases bit j with rfl | rfl
          · change x.length + 2 < n+1 at hn
            rcases ih x (U l) (by omega) with g | ⟨q,y,g⟩
            · exact .inl (Rank.reaches_of_reaches (pair _ _) g)
            cases q with
            | d => exact .inr ⟨_,_,.pair g⟩
            | b =>
              have hl := len g
              rcases ih y (I :: l) (by omega) with h | ⟨q,z,h⟩
              · exact .inl (Rank.reaches_of_reaches
                  ((pair _ _).trans ((sound g _).trans (start _ _))) h)
              exact .inr ⟨_,_,.nested g h⟩
          exact .inr ⟨_,_,.hit⟩
      change x.length + 1 < n+1 at hn
      rcases ih x (I :: l) (by omega) with h | ⟨q,y,h⟩
      · exact .inl (Rank.reaches_of_reaches (one _ _) h)
      exact .inr ⟨_,_,.one h⟩

theorem total (x l) : Total x l := totalN (x.length+1) x l (Nat.lt_succ_self _)

end Decidability.M4N2.Gliders.M3
