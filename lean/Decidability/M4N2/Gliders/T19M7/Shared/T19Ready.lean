import Decidability.M4N2.Gliders.T19M7.Shared.T19Common

/-!
# Where an extra bit may be needed

A bound on the leading zeros and the first block admits a refinement.
At three leading zeros and first block zero, the next pair of indices
can require the extra test only at (0,0), (1,0) or (1,1).
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Difference.Watched

open Utmost Program Blocks Invariant Small Common

variable {s i j k l r n m a : Nat} {w x y z u v t : Word}

/-- The final alternative is exactly the call site for the extra bit. -/
def Allowed (k m : Nat) (w : Word) : Prop :=
  k = 0 ∨ m > 0 ∨ (k = 1 ∧ ∃ i j v, w = pairBlock i (pairBlock j v) ∧
    (NeedExtra i j ∨ ∃ t, v = O :: t))

def Ready (x : Word) : Prop :=
  ∃ k m w, x = put O (2*k+1) (mark (pairBlock m w)) ∧ Allowed k m w

theorem fixed_ready (s i : Nat) (v : Word) : Ready (Small.fixed s i v) :=
  ⟨s,1,_,rfl,.inr (.inl (by decide))⟩

theorem Ready.bound (p : Ready w) : Bound w := by
  obtain ⟨k,m,u,rfl,g⟩ := p
  refine ⟨k,m,u,rfl,?_⟩
  rcases g with rfl | d | ⟨rfl,_⟩
  · exact .inl (by decide)
  · exact .inr d
  · exact .inl (by decide)

theorem ready_one (i : Nat) (v : Word) : Ready (three 1 i 1 0 v) := by
  refine ⟨1,i,_,rfl,?_⟩
  cases i with
  | zero => exact .inr (.inr ⟨rfl,1,0,v,rfl,.inl (.inr (.inl ⟨rfl,rfl⟩))⟩)
  | succ i => exact .inr (.inl (by omega))

def First (x : Word) : Prop :=
  ∃ k m w, T x = val (put O (2*k) (mark (pairBlock m w))) ∧ Allowed k m w

theorem zero (i l : Nat) (v : Word) : First (three 0 0 i l v) := by
  unfold First
  rw [zero_case,zero_layer]
  exact ⟨i+1,1,_,by rw [Nat.mul_succ]; rfl,.inr (.inl (by decide))⟩

theorem one (j l : Nat) (v : Word) : First (three 0 j 1 l v) := by
  cases j with
  | zero => exact zero 1 l v
  | succ j =>
    unfold First
    rw [positive,zero_layer]
    match j with
    | 0 => exact ⟨1,1,_,rfl,.inr (.inl (by decide))⟩
    | 1 => exact ⟨1,0,_,rfl,.inr (.inr ⟨rfl,1,1,_,rfl,.inl (.inr (.inr ⟨rfl,rfl⟩))⟩)⟩
    | 2 => exact ⟨1,0,_,rfl,.inr (.inr ⟨rfl,0,1,_,rfl,.inr ⟨_,rfl⟩⟩)⟩
    | j+3 =>
      exact ⟨1,0,_,rfl,.inr (.inr ⟨rfl,0,0,_,rfl,.inl (.inl ⟨rfl,rfl⟩)⟩)⟩

theorem middle (j i l : Nat) (v : Word) : First (intermediate j i l v) := by
  match j with
  | 0 => exact one i l (delta v)
  | 1 => exact zero i 1 (pairBlock l (delta v))
  | 2 => exact zero 0 i (pairBlock 1 (pairBlock l (delta v)))
  | j+3 => exact zero 0 0 _

theorem lift (s : Nat) (h : First x) : ∃ y, layer (s+1) (val x) (some y) ∧ Ready y := by
  rw [layer_succ]
  obtain ⟨k,m,w,a,g⟩ := h
  rw [a]
  cases s with
  | zero =>
    rw [zero_layer]
    exact ⟨_,rfl,k,m,w,rfl,g⟩
  | succ n =>
    rw [layer_even]
    cases n with
    | zero => exact ⟨_,rfl,0,k,_,rfl,.inl rfl⟩
    | succ n => exact ⟨_,rfl,0,0,_,rfl,.inl rfl⟩

theorem direct (s j i l : Nat) (v : Word) :
    ∃ y, T (three (s+1) (j+1) i l v) (some y) ∧ Ready y := by
  rw [positive]
  exact lift _ (middle j i l v)

end Decidability.M4N2.Gliders.Scan.T19.Power.Difference.Watched
