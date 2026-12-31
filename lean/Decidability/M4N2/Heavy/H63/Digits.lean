import Decidability.M4N2.Heavy.H63.Prefix

/-!
# The two modes of the three-letter transduction

A main pass stops at the first unpaired i and copies the remainder.
A tail pass reads a sequence of hh pairs, emitting iii per pair.
The modes are relational. At an h in main mode the number of h's
up to the next i or j selects exactly one of the two branches.
-/

namespace Decidability.M4N2.Heavy.H63

inductive Letter where
  | h | i | j
  deriving DecidableEq, Repr

inductive Mode where
  | main | tail

open Letter Mode

abbrev Digits := List Letter

def encode : Digits → Word
  | [] => []
  | h :: v => H (encode v)
  | i :: v => K (encode v)
  | j :: v => J (encode v)

inductive Move : Mode → Digits → Digits → Prop where
  | hit : Move main (i :: v) (h :: v)
  | skip : Move main v x → Move main (j :: v) (j :: x)
  | one : Move tail v x → Move main (h :: v) (i :: h :: x)
  | two : Move tail v x → Move main (h :: h :: v) (j :: i :: i :: x)
  | pair : Move tail v x → Move tail (h :: h :: v) (i :: i :: i :: x)
  | left : Move main v x → Move tail (i :: v) x
  | right : Move main v x → Move tail (j :: v) (i :: x)

example : Move main [h,h,h,i,i,i] [i,h,i,i,i,h,i] :=
  .one (.pair (.left .hit))

def DigitTermination : Prop := ∀ v, Acc (fun x w => Move main w x) v

variable {w x : Word} {s : Mode} {v y : Digits}

/-- A tail reads 2n zeros and one K. Each hh adds 6 zeros and
each j contributes 2 more before its K. -/
def Spec : Mode → Word → Word → Prop
  | main, u, z => Flat u z
  | tail, u, z =>
      ∃ n w x, n%3 ≠ 2 ∧ u = zeros (2*n) (K w) ∧ z = ks n x ∧ Flat w x

theorem Move.sound (g : Move s v y) : Spec s (encode v) (encode y) := by
  induction g with
  | hit => exact Flat.first
  | skip _ f => exact Flat.even 0 (by decide) f
  | left _ f => exact ⟨0, _, _, by decide, rfl, rfl, f⟩
  | right _ f => exact ⟨1, _, _, by decide, rfl, rfl, f⟩
  | one _ f =>
    obtain ⟨n, w, x, r, a, b, p⟩ := f
    rw [encode, encode, encode, a, b]
    exact Flat.odd n (by omega) p
  | two _ f =>
    obtain ⟨n, w, x, r, a, b, p⟩ := f
    rw [encode, encode, encode, encode, encode, a, b]
    have z := Flat.even (n+2) (by omega) p
    rw [show 2*(n+2)+2 = 2*n+6 by omega] at z
    exact z
  | pair _ f =>
    obtain ⟨n, w, x, r, a, b, p⟩ := f
    rw [encode, encode, encode, encode, encode, a, b]
    refine ⟨n+3, _, _, by omega, ?_, rfl, p⟩
    rw [show 2*(n+3) = 2*n+6 by omega]
    rfl

theorem encH (e : encode v = H w) : ∃ t, v = h :: t ∧ encode t = w := by
  match v with
  | [] | i :: _ | j :: _ => cases e
  | h :: t =>
    change H (encode t) = H w at e
    exact ⟨t, rfl, by simpa [H, L] using e⟩

theorem encK (e : encode v = K w) : ∃ t, v = i :: t ∧ encode t = w := by
  match v with
  | [] | h :: _ | j :: _ => cases e
  | i :: t =>
    change K (encode t) = K w at e
    exact ⟨t, rfl, by simpa [K] using e⟩

theorem encJ (e : encode v = J w) : ∃ t, v = j :: t ∧ encode t = w := by
  match v with
  | [] | h :: _ | i :: _ => cases e
  | j :: t =>
    change J (encode t) = J w at e
    exact ⟨t, rfl, by simpa [J, L, K] using e⟩

def Lift (s : Mode) (w x : Word) : Prop :=
  ∀ ⦃v⦄, encode v = w → ∃ y, Move s v y ∧ encode y = x

theorem liftTail (n) (r : n%3 ≠ 2) (g : Lift main w x) :
    Lift tail (zeros (2*n) (K w)) (ks n x) := by
  induction n using Nat.strongRecOn with
  | _ n prev =>
    intro v e
    match n with
    | 0 =>
      obtain ⟨_, rfl, a⟩ := encK e
      obtain ⟨_, f, b⟩ := g a
      exact ⟨_, .left f, b⟩
    | 1 =>
      obtain ⟨_, rfl, a⟩ := encJ e
      obtain ⟨_, f, b⟩ := g a
      exact ⟨_, .right f, congrArg K b⟩
    | 2 => exact False.elim (r rfl)
    | m+3 =>
      rw [show 2*(m+3) = 2*m+6 by omega] at e
      obtain ⟨_, rfl, a⟩ := encH e
      obtain ⟨_, rfl, b⟩ := encH a
      obtain ⟨_, f, c⟩ := prev m (by omega) (by omega) b
      exact ⟨_, .pair f, congrArg (fun w => K (K (K w))) c⟩

theorem Flat.lift (g : Flat w x) : Lift main w x := by
  induction g with
  | first =>
    intro v e
    match v with
    | [] | h :: _ | j :: _ => cases e
    | i :: _ => cases e; exact ⟨_, .hit, rfl⟩
  | even n r _ ih =>
    intro v e
    match n with
    | 0 =>
      obtain ⟨_, rfl, a⟩ := encJ e
      obtain ⟨_, f, b⟩ := ih a
      exact ⟨_, .skip f, congrArg J b⟩
    | 1 => exact False.elim (r rfl)
    | m+2 =>
      rw [show 2*(m+2)+2 = 2*m+6 by omega] at e
      obtain ⟨_, rfl, a⟩ := encH e
      obtain ⟨_, rfl, b⟩ := encH a
      obtain ⟨_, f, c⟩ := liftTail m (by omega) ih b
      exact ⟨_, .two f, congrArg (fun w => J (K (K w))) c⟩
  | odd n r _ ih =>
    intro v e
    obtain ⟨_, rfl, a⟩ := encH e
    obtain ⟨_, f, b⟩ := liftTail n (by omega) ih a
    exact ⟨_, .one f, congrArg (fun w => K (H w)) b⟩

theorem Emitted.encoded (g : Emitted w) : ∃ v, encode v = w := by
  have add (n v) : ∃ u, encode u = ks n (encode v) := by
    induction n with
    | zero => exact ⟨v, rfl⟩
    | succ n ih =>
      obtain ⟨t, p⟩ := ih
      exact ⟨i :: t, congrArg K p⟩
  induction g with
  | last => exact ⟨[h], rfl⟩
  | even n _ ih =>
    obtain ⟨v, rfl⟩ := ih
    obtain ⟨u, g⟩ := add n v
    exact ⟨j :: u, congrArg J g⟩
  | odd n _ ih =>
    obtain ⟨v, rfl⟩ := ih
    obtain ⟨u, g⟩ := add n v
    exact ⟨i :: h :: u, congrArg (fun w => K (H w)) g⟩

theorem termination_iff_digits : Termination ↔ DigitTermination := by
  constructor
  · intro t v
    have g := t (encode v)
    generalize he : encode v = w at g
    induction g generalizing v with
    | intro w _ ih =>
      constructor
      intro y p
      exact ih (encode y) (he ▸ p.sound) _ rfl
  · intro t
    apply termination_iff.mpr
    intro w e
    obtain ⟨v, rfl⟩ := e.encoded
    clear e
    have g := t v
    induction g with
    | intro v _ ih =>
      constructor
      intro x p
      obtain ⟨y, f, rfl⟩ := Flat.lift p rfl
      exact ih y f

end Decidability.M4N2.Heavy.H63
