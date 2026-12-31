import Utmost.Local
import Utmost.Sweep

/-!
# T2 and the scan from B

Read each tape half nearest first. A successful scan from B with
a leading 1 returns in D reading the original right word. The
prefix 101 on the left puts 010 on the right, and each new
leading zero inserts another 1 between the two zeros.
-/

namespace Decidability.M4N2.Gliders.T2

/-- Standard-format TM (4, 2): `---0LB_1RC0LC_1LA0RD_1LB1RD` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

open Utmost

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev A (w : Word) := O :: I :: w
abbrev X (w : Word) := I :: O :: I :: w
abbrev Y (w : Word) := O :: I :: I :: w
abbrev T (w : Word) := O :: I :: O :: w
abbrev J (w : Word) := I :: I :: w
abbrev G (w : Word) := A (Y w)

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

def ones : Nat → Word → Word
  | 0, w => w
  | k+1, w => I :: ones k w

def pending (k : Nat) (r : Word) := O :: ones (k+2) (O :: r)

def B (w r : Word) : Config 4 2 := .running 1 (Tape.atL w r)
def D (w r : Word) : Config 4 2 := .running 3 (Tape.atR w r)

def Ret (w x : Word) := ∀ r, Reaches machine (B w r) (D x r)
def Pending (w x : Word) :=
  ∀ k r, Reaches machine (B w (pending k r)) (D (X (ones k x)) r)

theorem up (x r) : Reaches machine (D x (I :: r)) (D (I :: x) r) :=
  ⟨1, by cases r <;> rfl⟩

theorem down (x r) : Reaches machine (D x (O :: r)) (B x (I :: r)) :=
  ⟨1, by cases x <;> rfl⟩

theorem drift (x r) : Reaches machine (D (O :: x) (O :: r)) (D (A x) r) :=
  ⟨3, by cases r <;> rfl⟩

theorem pushOne (k x) : ones k (I :: x) = ones (k+1) x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (List.cons I) ih

theorem runOnes (k x r) : Reaches machine (D x (ones k r)) (D (ones k x) r) := by
  induction k generalizing r with
  | zero => exact Reaches.refl _ _
  | succ k ih =>
    rw [← pushOne k r]
    exact (ih (I :: r)).trans (up _ _)

theorem two (w) : Ret (J w) (A w) := fun r => ⟨5, by cases r <;> rfl⟩
theorem cross (w r) : Reaches machine (B (X w) r) (B w (T r)) :=
  ⟨3, by cases w <;> rfl⟩
theorem insert (w r) : Reaches machine (B (O :: w) (O :: r)) (B w (A r)) :=
  ⟨3, by cases w <;> rfl⟩

theorem strip (w r) : Reaches machine (B (X (J w)) r) (B (X (I :: w)) (I :: r)) :=
  ⟨13,rfl⟩

theorem finish (k x r) :
    Reaches machine (D x (ones (k+2) (O :: r))) (D (X (ones k x)) r) :=
  (runOnes (k+2) x (O :: r)).trans ((down (J (ones k x)) r).trans
    ((two _ (I :: r)).trans (up _ r)))

theorem waitTwo (w) : Pending (J w) (Y w) := fun k r =>
  (two w _).trans ((drift (I :: w) _).trans (finish k (Y w) r))

theorem waitZero {w x} (h : Pending w x) : Pending (O :: w) (I :: x) := by
  intro k r
  rw [pushOne]
  exact (insert w _).trans (h (k+1) r)

theorem cascade {w x y} (h : Ret w x) (g : Ret x y) (k r) :
    Reaches machine (B w (O :: ones (k+1) (O :: r))) (D (X (ones k y)) r) :=
  (h _).trans ((down _ _).trans ((g _).trans (finish k y r)))

theorem waitNested {w x y} (h : Ret w x) (g : Ret x y) : Pending w (I :: y) := by
  intro k r
  rw [pushOne]
  exact cascade h g (k+1) r

theorem frontZero {w x} (h : Pending w x) : Ret (X (O :: w)) (X x) := fun r =>
  (cross _ _).trans ((insert w _).trans (h 0 r))

theorem frontOne {w x} (h : Ret (X (I :: w)) x) :
    Ret (X (J w)) (I :: x) := fun r =>
  (strip w r).trans ((h _).trans (up _ r))

theorem frontNested {w x y} (h : Ret w x) (g : Ret x y) : Ret (X w) (X y) :=
  fun r => (cross _ _).trans (cascade h g 0 r)

end Decidability.M4N2.Gliders.T2
