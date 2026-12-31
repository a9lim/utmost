import Decidability.M4N2.Heavy.H29.Clean

/-!
# Total right scans of #29

All inputs and returns omit a leading zero. The length of a returned
word is exactly the length of the input, so even the nested call is
strictly shorter. The number of adjacent 11s cannot increase. On
equality, the scan obeys the more restrictive rules of `Clean`.
-/

namespace Decidability.M4N2.Heavy.H29

open Phase

inductive Out where
  | stop
  | ret (q : Phase) (x : Word)

open Out

def back : Phase → Phase
  | a => b
  | b => d
  | d => a

inductive Scan : Word → Out → Prop where
  | nil : Scan [] stop
  | one : Scan [i] stop
  | oi : Scan (O :: I :: w) (ret d (K w))
  | ii : Scan (I :: I :: w) (ret b (S w))
  | cut : Scan w stop → Scan (i :: O :: w) stop
  | k : Scan w (ret q x) → Scan (K w) (ret (spin q) (S x))
  | sd : Scan w (ret d x) → Scan (S w) (ret d (K x))
  | sa : Scan w (ret a x) → Scan (S w) stop
  | endB : Scan w (ret b x) → Scan (L x) stop → Scan (S w) stop
  | sb : Scan w (ret b x) → Scan (L x) (ret q y) → Scan (S w) (ret (back q) (L y))

variable {q : Phase} {u : Out} {w x : Word}

def Size (w : Word) : Out → Prop
  | stop => True
  | ret _ x => x.length = w.length

theorem Scan.size (p : Scan w u) : Size w u := by
  induction p with
  | nil | one | cut | sa | endB => trivial
  | oi | ii => rfl
  | k _ g | sd _ g => exact congrArg Nat.succ (congrArg Nat.succ g)
  | sb _ _ g h =>
    simp only [Size, S, L, List.length_cons] at *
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
        | ret q x =>
          rcases bit i with rfl | rfl
          · cases q with
            | a => exact ⟨_, .sa p⟩
            | d => exact ⟨_, .sd p⟩
            | b =>
              have lx : x.length = w.length := p.size
              have lt : (L x).length < n := by change x.length+1 < n; omega
              obtain ⟨v, h⟩ := prev _ lt (L x) rfl
              cases v with
              | stop => exact ⟨_, .endB p h⟩
              | ret => exact ⟨_, .sb p h⟩
          · exact ⟨_, .k p⟩
      · rcases bit i with rfl | rfl
        · exact ⟨_, .oi⟩
        · exact ⟨_, .ii⟩

def pairs : Word → Nat
  | [] => 0
  | i :: w => pairs w + if i == I && w.head? == some I then 1 else 0

theorem pairs_L (w) : pairs (L w) = pairs w := Nat.add_zero _
theorem pairs_K (w) : pairs (K w) = pairs w := Nat.add_zero _

/-- A single trailing blank covers the case where 01 exhausts the
word. It is used only in the certificate, never in the tape semantics. -/
def Cert (w : Word) : Out → Prop
  | stop => True
  | ret q x => pairs x ≤ pairs w ∧
      (pairs x = pairs w → Clean (w ++ [O]) q (x ++ [O]))

theorem Scan.cert (p : Scan w u) : Cert w u := by
  induction p with
  | nil | one | cut | sa | endB => trivial
  | @oi w =>
    match w with
    | [] => exact ⟨Nat.le_refl _, fun _ => .base⟩
    | i :: w =>
      rcases bit i with rfl | rfl
      · exact ⟨Nat.le_refl _, fun _ => .base⟩
      · change pairs (I :: w) ≤ pairs (I :: w) + 1 ∧
          (pairs (I :: w) = pairs (I :: w) + 1 → _)
        exact ⟨Nat.le_succ _, fun h => False.elim (Nat.ne_of_lt (Nat.lt_succ_self _) h)⟩
  | @ii w =>
    have l : pairs w ≤ pairs (I :: w) := Nat.le_add_right _ _
    have lt : pairs (S w) < pairs (I :: I :: w) := Nat.lt_succ_of_le l
    exact ⟨Nat.le_of_lt lt, fun h => False.elim (Nat.ne_of_lt lt h)⟩
  | k _ g => exact ⟨g.1, fun h => .k (g.2 h)⟩
  | sd _ g => exact ⟨g.1, fun h => .sd (g.2 h)⟩
  | @sb w x q y _ _ g h =>
    have l : pairs x ≤ pairs w := g.1
    have m : pairs y ≤ pairs x := h.1
    refine ⟨Nat.le_trans m l, ?_⟩
    intro e
    change pairs y = pairs w at e
    have gx := g.2 (by omega)
    have hy := h.2 (show pairs y = pairs x by omega)
    obtain ⟨rfl, _⟩ := gx.shape.afterB hy
    exact .sb gx hy

end Decidability.M4N2.Heavy.H29
