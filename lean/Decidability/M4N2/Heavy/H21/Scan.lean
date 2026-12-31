/-!
# Right scans of #21 (`---0LB_1RC0LD_1RB0RB_0LA1LB`)

Start in B on the zero of 0w. Stop on the blank right half, or
cross the starting cell to the left in B or D. A D return has a
leading zero which we omit. Thus the payload grows by one cell
on B returns and preserves length on D returns. Even the second
call in the nested rule uses a shorter input.
-/

namespace Decidability.M4N2.Heavy.H21

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev L (w : Word) := O :: w
abbrev K (w : Word) := I :: O :: w
abbrev S (w : Word) := O :: O :: w
abbrev T (w : Word) := O :: O :: O :: w

inductive Out where
  | stop
  | b (w : Word)
  | d (w : Word)

open Out

inductive Scan : Word → Out → Prop where
  | nil : Scan [] stop
  | one : Scan [i] stop
  | hit : Scan (O :: I :: w) (d (K w))
  | pair : Scan (I :: I :: w) (b (T w))
  | cut : Scan w stop → Scan (i :: O :: w) stop
  | passD : Scan w (d x) → Scan (S w) (d (K x))
  | passB : Scan w (b x) → Scan (S w) (b (K x))
  | emit : Scan w (d x) → Scan (K w) (b (T x))
  | endB : Scan w (b x) → Scan x stop → Scan (K w) stop
  | twice : Scan w (b x) → Scan x (b y) → Scan (K w) (d y)
  | again : Scan w (b x) → Scan x (d y) → Scan (K w) (b (K y))

def Size (w : Word) : Out → Prop
  | stop => True
  | b x => x.length = w.length + 1
  | d x => x.length = w.length

theorem Scan.size {w u} (p : Scan w u) : Size w u := by
  induction p with
  | nil | one | cut | endB => trivial
  | hit | pair => rfl
  | passD _ g | passB _ g | emit _ g =>
    simp only [Size, K, S, T, List.length_cons] at *
    omega
  | twice _ _ g h | again _ _ g h =>
    simp only [Size, K, List.length_cons] at *
    omega

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

theorem scans (w : Word) : ∃ u, Scan w u := by
  generalize he : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    match w with
    | [] => exact ⟨_, .nil⟩
    | [_] => exact ⟨_, .one⟩
    | i :: j :: w =>
      have l : w.length + 2 = n := he
      rcases bit j with rfl | rfl
      · obtain ⟨u, p⟩ := prev _ (by show w.length < n; omega) w rfl
        cases u with
        | stop => exact ⟨_, .cut p⟩
        | d x =>
          rcases bit i with rfl | rfl
          · exact ⟨_, .passD p⟩
          · exact ⟨_, .emit p⟩
        | b x =>
          rcases bit i with rfl | rfl
          · exact ⟨_, .passB p⟩
          have lx : x.length = w.length + 1 := p.size
          obtain ⟨v, h⟩ := prev _ (by show x.length < n; omega) x rfl
          cases v with
          | stop => exact ⟨_, .endB p h⟩
          | b => exact ⟨_, .twice p h⟩
          | d => exact ⟨_, .again p h⟩
      · rcases bit i with rfl | rfl
        · exact ⟨_, .hit⟩
        · exact ⟨_, .pair⟩

end Decidability.M4N2.Heavy.H21
