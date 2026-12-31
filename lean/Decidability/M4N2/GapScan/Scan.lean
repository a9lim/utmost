import Utmost.Exempt
import Utmost.Sweep

/-!
# Scans on the right of #16 and #30

Represent a finite right word by the number of zeros before each 1.
The call G starts in B on a 1 just before that word. It can return in
A with a blank followed by the new word on its right. Crossing two
ones on the way back prepends a gap of one to that word.

All reaches are uniform in the unread left word. The first cell of
that word is under the head on a return.
-/

namespace Decidability.M4N2.GapScan

open Utmost

/-- The tables differ only at D on a 1. -/
def table (act : Action 4 2) : TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step 0 .L 0
  | 0, 1 => .step 0 .L 1
  | 1, 0 => .step 1 .R 1
  | 1, 1 => .step 0 .R 2
  | 2, 0 => .step 0 .R 3
  | 2, 1 => .halt
  | 3, 0 => .step 1 .L 0
  | 3, 1 => act
  | _, _ => .halt

/-- Blank half-tapes in the two escaping states, A leftward and B rightward. -/
def closedSet : Mitm := Mitm.ofTables 4 2 3 2
  [0, 1, 2, 1, 2, 1] [0, 1, 1, 1] 0x1000100013

theorem formed : closedSet.wellFormed 2 = true := by decide +kernel

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev zeros (k : Nat) := List.replicate k O
abbrev Word := List (Fin 2)
abbrev Gaps := List Nat
abbrev Family := Word → Config 4 2

def pad (n : Nat) (v : Word) : Word := zeros n ++ v

def bits : Gaps → Word
  | [] => []
  | k :: w => pad k (I :: bits w)

def pref : Nat → Gaps → Gaps
  | 0, w => w
  | j+1, w => 1 :: pref j w

def Pos (x : Gaps) : Prop := ∃ k y, x = (k+1) :: y

@[simp] theorem pad_succ (n v) : pad (n+1) v = O :: pad n v := by
  simp [pad, zeros, List.replicate_succ]

theorem Pos.pref {x} (h : Pos x) (j) : Pos (GapScan.pref j x) := by
  cases j with
  | zero => exact h
  | succ => exact ⟨0, _, rfl⟩

def A (x : Gaps) (l : Word) : Config 4 2 := .running 0 (Tape.atL l (O :: bits x))
def B (x : Gaps) (l : Word) : Config 4 2 := .running 1 (Tape.atL l (O :: O :: bits x))
def F (v l : Word) : Config 4 2 := .running 1 (Tape.atR l v)
def S (v : Word) : Family := F (I :: v)
def G (w : Gaps) : Family := S (bits w)

def T (f : Family) : Family := fun l => f (O :: l)
def U (f : Family) : Family := fun l => f (I :: l)
def supply : Nat → Family → Family
  | 0, f => f
  | k+1, f => U (supply k f)

abbrev Settles (act : Action 4 2) (c) := Rank.Reaches (table act) (Rank.settled closedSet) c
def Stops (act : Action 4 2) (f : Family) : Prop := ∀ l, Settles act (f l)
def To (act : Action 4 2) (f g : Family) : Prop := ∀ l, Reaches (table act) (f l) (g l)

variable {act : Action 4 2}
local infix:55 " ⟹ " => To act

variable {f g h : Family} {w x y : Gaps}

theorem To.refl (f) : f ⟹ f := fun _ => ⟨0, rfl⟩
theorem To.trans (r : f ⟹ g) (s : g ⟹ h) : f ⟹ h := fun l => (r l).trans (s l)
theorem To.pre (r : f ⟹ g) {l} (s : Settles act (g l)) : Settles act (f l) :=
  Rank.reaches_of_reaches (r l) s
theorem To.stop (r : f ⟹ g) (s : Stops act g) : Stops act f := fun l => r.pre (s l)
theorem To.T (r : f ⟹ g) : T f ⟹ T g := fun l => r (O :: l)
theorem To.U (r : f ⟹ g) : U f ⟹ U g := fun l => r (I :: l)
theorem Stops.T (s : Stops act f) : Stops act (T f) := fun l => s (O :: l)
theorem Stops.U (s : Stops act f) : Stops act (U f) := fun l => s (I :: l)

theorem To.supply (r : f ⟹ g) (k) : supply k f ⟹ supply k g := by
  induction k with
  | zero => exact r
  | succ _ ih => exact ih.U

theorem Stops.supply (s : Stops act f) (k) : Stops act (supply k f) := by
  induction k with
  | zero => exact s
  | succ _ ih => exact ih.U

def count : Gaps → Nat
  | [] => 0
  | k :: w => (if k % 2 = 0 then 1 else 0) + count w

@[simp] theorem count_nil : count [] = 0 := rfl
@[simp] theorem count_zero (w) : count (0 :: w) = 1 + count w := rfl
@[simp] theorem count_one (w) : count (1 :: w) = count w := by simp [count]
@[simp] theorem count_two (w) : count (2 :: w) = 1 + count w := rfl
@[simp] theorem count_three (w) : count (3 :: w) = count w := by simp [count]
@[simp] theorem count_add (k w) : count ((k+2) :: w) = count (k :: w) := by
  simp [count]
@[simp] theorem count_even (j w) : count ((2*j) :: w) = 1 + count w := by
  simp [count]
@[simp] theorem count_odd (j w) : count ((2*j+1) :: w) = count w := by
  simp [count, Nat.add_mod]
@[simp] theorem count_pref (j w) : count (pref j w) = count w := by
  induction j <;> simp_all [pref]

theorem F_nil : Stops act (F []) := by
  have closed : ∀ i : Fin 3, closedSet.nonhalt i.val 1 0 0 = true := by decide +kernel
  obtain ⟨hl, _, hd, _⟩ := closedSet.wellFormed_spec 2 formed
  exact fun l => ⟨0, closed ⟨_, closedSet.classL_lt hl hd l⟩⟩

theorem F_zero (v) : F (O :: v) ⟹ U (F v) := fun _ => ⟨1, by cases v <;> rfl⟩

theorem F_pad (n v) : F (pad n v) ⟹ supply n (F v) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => rw [pad_succ]; exact (F_zero _).trans ih.U

theorem U_A (x) : U (A x) ⟹ B x := fun l => ⟨1, by cases l <;> rfl⟩

theorem U_B (p : Pos x) : U (B x) ⟹ A (1 :: x) := by
  obtain ⟨k, y, rfl⟩ := p
  intro l
  exact ⟨5, by cases l <;> rfl⟩

theorem supply_even (j : Nat) (p : Pos x) : supply (2*j) (A x) ⟹ A (pref j x) := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+2 by omega]
    exact (ih.U.trans (U_A _)).U.trans (U_B (p.pref j))

theorem supply_odd (j : Nat) (p : Pos x) : supply (2*j+1) (A x) ⟹ B (pref j x) :=
  (supply_even j p).U.trans (U_A _)

theorem T_B (x) : T (B x) ⟹ supply 3 (F (bits x)) := F_pad 3 _

theorem T_B_one (x) : T (B (1 :: x)) ⟹ supply 4 (G x) := F_pad 4 _

theorem T_A (k x) : T (A (k :: x)) ⟹ A ((k+1) :: x) := by
  intro l
  simp only [A, T, bits, pad_succ]
  exact ⟨1, by cases l <;> rfl⟩

/-! ## The call on a leading one -/

theorem G_nil : G [] ⟹ A [1] := fun l => ⟨5, by cases l <;> rfl⟩
theorem G_zero (w) : Stops act (G (0 :: w)) := fun _ => ⟨2, rfl⟩
theorem G_long (k w) : G ((k+2) :: w) ⟹ A (1 :: k :: w) := by
  intro l
  simp only [G, bits, A, pad_succ]
  exact ⟨5, by cases l <;> rfl⟩

end Decidability.M4N2.GapScan
