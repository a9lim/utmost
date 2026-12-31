import Decidability.M4N2.Zigzags.T14.Tape

/-!
# Removing blocks from right-end visits of T14

A visit has left word 01000 (1000)^n w. Its next visit has the
same blocks followed by 1U(w). A leading 1 of w adds a block
immediately. A positive run of zeros adds one in two visits.
-/

namespace Decidability.M4N2.Zigzags.T14

open Utmost Phase

def zeros : Nat → Word → Word
  | 0, w => w
  | n+1, w => O :: zeros n w

def ones : Nat → Word → Word
  | 0, w => w
  | n+1, w => I :: ones n w

def front (w) := enter 1 w []
def visit (n w) := front (O :: P (blocks n w))

variable {w x : Word}

theorem Scan.front (h : Scan u w x) :
    Reaches machine (step machine (T14.front w)) (T14.front (O :: x)) := by
  have a : Reaches machine (step machine (T14.front w)) (aux w []) := ⟨1, rfl⟩
  exact (a.trans (h.sound [])).trans ⟨1, rfl⟩

theorem Ends.front (h : Ends u w) : Settles (T14.front w) :=
  Rank.reaches_of_reaches ⟨2, rfl⟩ (h [])

theorem Scan.block (h : Scan u w x) : Scan u (P w) (Z (I :: x)) :=
  .turn (.pair (.zero h))

theorem Ends.block (h : Ends u w) : Ends u (P w) :=
  h.zero.pair.turn

theorem Scan.blocks (h : Scan u w x) (n) :
    ∃ y, Scan u (T14.blocks n w) y ∧ I :: y = T14.blocks n (I :: x) := by
  induction n with
  | zero => exact ⟨_, h, rfl⟩
  | succ n ih =>
    obtain ⟨_, p, e⟩ := ih
    exact ⟨_, p.block, congrArg P e⟩

theorem Scan.visit (h : Scan u w x) (n) :
    Reaches machine (step machine (T14.visit n w)) (T14.visit n (I :: x)) := by
  obtain ⟨_, p, e⟩ := h.blocks n
  unfold T14.visit
  rw [← e]
  exact p.block.zero.front

theorem Ends.visit (h : Ends u w) (n) : Settles (T14.visit n w) := by
  have a : Ends u (blocks n w) := by
    induction n with
    | zero => exact h
    | succ n ih => exact ih.block
  exact a.block.zero.front

theorem Scan.prefix (h : Scan t w x) (k) :
    Scan u (zeros k (I :: w)) (ones k (Z x)) := by
  induction k with
  | zero => exact .turn h
  | succ k ih => exact .zero ih

theorem Ends.prefix (h : Ends t w) (k) : Ends u (zeros k (I :: w)) := by
  induction k with
  | zero => exact h.turn
  | succ k ih => exact ih.zero

theorem blocks_succ (n w) : blocks n (P w) = blocks (n+1) w := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg P ih

theorem Scan.immediate (h : Scan t w x) (n) :
    Reaches machine (step machine (T14.visit n (I :: w))) (T14.visit (n+1) x) := by
  have a := (Scan.turn h).visit n
  change Reaches machine _ (T14.front (O :: P (T14.blocks n (P x)))) at a
  rw [blocks_succ] at a
  exact a

theorem Scan.delayed (h : Scan t w x) (n k) :
    Reaches machine (step machine (T14.visit n (zeros (k+1) (I :: w))))
      (T14.visit (n+1) (O :: ones k (Z x))) := by
  have a := (h.prefix (k+1)).visit n
  exact a.trans ((show Reaches machine _ (step machine _) from ⟨1, rfl⟩).trans
    (Scan.one.immediate n))

end Decidability.M4N2.Zigzags.T14
