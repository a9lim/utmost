/-!
# Three letters for #7

On the right use X = 1, Y = 01, Z = 001. These are precisely the
nonempty blocks ending at a 1 up to the next two zeroes.

Scan from D. In a B return keep the full word. In a C return remove
the first Y or Z and record it in the phase. The auxiliary scan V on
w starts in D on 0011w. It follows C returns on their shortened words.
An A return cannot be passed through either continuation, so the rules
record only B and C returns.
-/

namespace Decidability.M4N2.Heavy.H7

inductive Letter where
  | X | Y | Z
  deriving DecidableEq, Repr

open Letter

abbrev Word := List Letter

inductive Phase where
  | b | cy | cz | v
  deriving DecidableEq, Repr

open Phase

inductive Scan : Phase → Word → Word → Prop where
  | x : Scan b [X] [Y]
  | xy : Scan b (X :: Y :: w) (Y :: X :: w)
  | xz : Scan b (X :: Z :: w) (Y :: Y :: w)
  | y : Scan cz [Y] []
  | yy : Scan cz (Y :: Y :: w) (X :: w)
  | yz : Scan cz (Y :: Z :: w) (Y :: w)
  | xxb : Scan b w z → Scan cy (X :: X :: w) z
  | xxy : Scan cy w z → Scan b (X :: X :: w) (Y :: Y :: z)
  | xxz : Scan cz w z → Scan b (X :: X :: w) (Y :: Z :: z)
  | yxy : Scan cy w z → Scan cz (Y :: X :: w) (Y :: z)
  | yxz : Scan cz w z → Scan cz (Y :: X :: w) (Z :: z)
  | zx : Scan v w z → Scan b (Z :: X :: w) z
  | zy : Scan v w z → Scan b (Z :: Y :: w) (X :: z)
  | zz : Scan v w z → Scan b (Z :: Z :: w) (X :: X :: z)
  | vb : Scan b w z → Scan cz (Y :: z) u → Scan v w (Y :: Z :: u)
  | vy : Scan cy w z → Scan v z u → Scan v w (X :: X :: u)
  | vz : Scan cz w z → Scan v z u → Scan v w (X :: X :: X :: u)

def Bundle (w : Word) : Prop := ∃ n z, w = List.replicate n X ++ Y :: Z :: z

def Form : Phase → Word → Prop
  | b, w => (∃ z, w = Y :: z) ∨ Bundle w
  | v, w => Bundle w
  | _, _ => True

theorem Bundle.x {w} (h : Bundle w) : Bundle (X :: w) := by
  obtain ⟨n, z, rfl⟩ := h
  exact ⟨n+1, z, by rw [List.replicate_succ, List.cons_append]⟩

theorem Scan.form {q w z} (h : Scan q w z) : Form q z := by
  induction h with
  | x | xy | xz | xxy | xxz => exact Or.inl ⟨_, rfl⟩
  | zx _ ih => exact Or.inr ih
  | zy _ ih => exact Or.inr (Bundle.x ih)
  | zz _ ih => exact Or.inr (Bundle.x (Bundle.x ih))
  | vb => exact ⟨0, _, rfl⟩
  | vy _ _ _ ih => exact Bundle.x (Bundle.x ih)
  | vz _ _ _ ih => exact Bundle.x (Bundle.x (Bundle.x ih))
  | _ => trivial

end Decidability.M4N2.Heavy.H7
