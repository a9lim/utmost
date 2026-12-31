import Decidability.M4N2.Counters.T10.Tape

/-!
# Carry through a stack of three-cell digits

`pad k w` has k low zero digits in front of w. Incrementing the
lowest sets it to 010. The next increment clears it and passes
the carry up. For any positive number of low digits, the effect
of a complete carry on the remaining word w is to replace it
by 0x where H(w) returns x.
-/

namespace Decidability.M4N2.Counters.T10

open Utmost

def pad : Nat → Word → Word
  | 0, w => w
  | k+1, w => Z (pad k w)

theorem padZ (k w) : pad k (Z w) = pad (k+1) w := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Z ih

theorem padLen (k w) : (pad k w).length = 3*k + w.length := by
  induction k with
  | zero => exact (Nat.zero_add _).symm
  | succ k ih =>
    change (pad k w).length + 3 = _
    omega

theorem tick (w l) : Reaches machine (W (P w) l) (W (U w) l) :=
  (bump _ (J l)).trans (restart _ _)

theorem tickLast (l) : Reaches machine (W [] l) (W [O,I] l) :=
  (bumpLast (J l)).trans (restart _ _)

theorem fromOne {w x} (h : Ret w x) (l) :
    Reaches machine (W (D w) l) (W (Z (O :: x)) l) :=
  (read w (J l)).trans ((h (P (J l))).trans ((left2 _ _).trans (restart _ _)))

theorem fromLast (l) : Reaches machine (W [O,I] l) (W (Z [O,I]) l) :=
  (readLast (J l)).trans ((retNil (P (J l))).trans ((left2 _ _).trans (restart _ _)))

theorem carry (k) {w x} (h : Ret w x) (l) :
    Reaches machine (W (pad (k+1) w) l) (W (pad (k+1) (O :: x)) l) := by
  induction k generalizing w x with
  | zero => exact (tick (O :: w) l).trans (fromOne h l)
  | succ k ih =>
    rw [← padZ, ← padZ (k+1)]
    exact (ih (retPair (O :: w))).trans (ih (retD h))

theorem flipDigit (k w l) :
    Reaches machine (W (pad k (Z w)) l) (W (pad k (D w)) l) := by
  cases k with
  | zero => exact tick _ _
  | succ k => exact carry k (retPair (O :: w)) l

theorem enter (k w l) : ∃ t, Reaches machine (W (pad (k+1) w) l) (H w t) := by
  induction k generalizing w with
  | zero => exact ⟨P (J l), (flipDigit 0 w l).trans (read _ _)⟩
  | succ k ih =>
    rw [← padZ]
    obtain ⟨t,h⟩ := ih (D w)
    exact ⟨Z t, (flipDigit _ _ _).trans (h.trans (read w (O :: t)))⟩

theorem grow01 (k l) :
    Reaches machine (W (pad k [O,I]) l) (W (pad (k+1) [O,I]) l) := by
  cases k with
  | zero => exact fromLast _
  | succ k =>
    rw [← padZ (k+1)]
    exact carry k retLast l

theorem grow101 (k l) :
    Reaches machine (W (pad (k+1) [I,O,I]) l) (W (pad (k+2) [I,O,I]) l) := by
  rw [← padZ (k+1)]
  exact carry k retForkLast l

end Decidability.M4N2.Counters.T10
