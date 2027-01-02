import Decidability.M4N2.Gliders.M7.Third

/-!
# Successive restrictions on M7 outputs

Write the word after its first two odd runs as x. With each
successful operation one more restriction on x becomes available.

* At level zero a run of two ones forces a third odd run.
* At level one the prefix 100 is excluded when b = 1 and i = 0.
* At level two the prefix 1000 is excluded when b = 0.
* At level three the prefix 000 is excluded when b = 1 and j = 0.

A single leading zero forces a third odd run from level one on.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant Utmost

def Third (x : Word) : Prop := ∃ m u, x = oddRun m u

structure Mark (l b i j : Nat) (x : Word) : Prop where
  third : b = 0 → Third x
  pair : 1 ≤ l → Third x ∨ (b = 1 ∧ j = 0)
  first : 1 ≤ l → b = 1 → i = 0 → ∀ u, x ≠ I :: P u
  second : 2 ≤ l → b = 0 → ∀ u, x ≠ I :: O :: P u
  last : 3 ≤ l → b = 1 → j = 0 → ∀ u, x ≠ O :: P u

abbrev body (b i j : Nat) (x : Word) := evenRun b (oddRun i (oddRun j x))

def Level (l : Nat) (w : Word) : Prop :=
  ∃ k b i j x, w = zeros (k+1) (body b i j x) ∧ Mark l b i j x ∧
    (1 ≤ l → k = 0 → Third x)

variable {a b k n i j l r : Nat} {x y z : Word}

theorem Mark.lower (g : Mark l b i j x) (h : r ≤ l) : Mark r b i j x :=
  ⟨g.third,fun e => g.pair (Nat.le_trans e h),fun e => g.first (Nat.le_trans e h),
    fun e => g.second (Nat.le_trans e h),fun e => g.last (Nat.le_trans e h)⟩

theorem Level.lower (p : Level l x) (h : r ≤ l) : Level r x := by
  obtain ⟨k,b,i,j,t,rfl,g,u⟩ := p
  exact ⟨_,_,_,_,_,rfl,g.lower h,fun e => u (Nat.le_trans e h)⟩

theorem Mark.frame (g : Mark l b i j x) (k) : Level l (oddPair k b i j x) :=
  ⟨2*k+1,b,i,j,x,rfl,g,fun _ e => False.elim (Nat.succ_ne_zero _ e)⟩

theorem Level.zero (p : Level l x) : Level l (O :: x) := by
  obtain ⟨k,b,i,j,t,rfl,g,_⟩ := p
  exact ⟨k+1,_,_,_,_,rfl,g,fun _ e => False.elim (Nat.succ_ne_zero _ e)⟩

theorem Level.shift (p : Level l x) (n) : Level l (zeros n x) := by
  induction n with
  | zero => exact p
  | succ n ih => exact ih.zero

theorem mark_zero (h : b = 0 → Third x) : Mark 0 b i j x :=
  ⟨h,fun e => False.elim (by omega),fun e => False.elim (by omega),
    fun e => False.elim (by omega),fun e => False.elim (by omega)⟩

theorem Level.of_frame (p : R turn (frame turn a b x) y) : Level 0 y := by
  obtain ⟨k,c,t,rfl⟩ := shape p
  rw [show lead turn = O from rfl,
    show zeros k (O :: evenRun c t) = zeros (k+1) (evenRun c t) by
      rw [show k+1 = 1+k by omega,zeros_add]; rfl] at p ⊢
  cases c with
  | zero =>
    obtain ⟨i,j,m,t,rfl⟩ := frame_three p
    exact ⟨k,0,i,j,_,rfl,mark_zero (fun _ => ⟨m,t,rfl⟩),fun e => False.elim (by omega)⟩
  | succ c =>
    obtain ⟨i,j,t,rfl⟩ := frame_odd (k := k+1) (b := c+1) p
    exact ⟨k,c+1,i,j,_,rfl,mark_zero (fun e => False.elim (by omega)),fun e => False.elim (by omega)⟩

theorem Level.of_pair (p : R turn (P x) y) (q : R turn y z) : Level 0 y := by
  obtain ⟨a,b,t,rfl⟩ := consecutive (by decide : turn ≠ plain) p q
  rcases peel p with ⟨_,_,_,_,e⟩ | ⟨c,d,u,v,_,r,e⟩
  · cases e
  · rw [e]
    exact (of_frame r).zero

end Decidability.M4N2.Gliders.M7
