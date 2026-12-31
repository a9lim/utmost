import Decidability.M4N2.Narrow.N30.Scan

/-!
# Measuring the prefix through the first even gap

Read the right word in pairs 00 and 01 until the first unmatched 1.
This 1 ends the first even gap. The width counts the pairs, and the
tag records enough of their suffix to tell when to add two units of
credit. In a scan that preserves the even count, the cost cannot
increase. No restriction is needed on the rest of the word.

In the tag names use 1 for 00 and 0 for 01. The four short words
ε, 1, 0, 01 and the pair of words 00 and 001 have dedicated tags.
Of the other words those ending in 11, 000 or 0001 are free.
-/

namespace Decidability.M4N2.Narrow.N30

open Decidability.M4N2.GapScan

inductive Tag where
  | empty | one | zero | zo | double | free | pay

def Tag.credit : Tag → Nat
  | .empty | .one | .zero | .pay => 2
  | _ => 0

def Tag.prepend : Tag → Tag
  | .empty => .zero
  | .one => .zo
  | .zero | .zo => .double
  | .double | .free => .free
  | .pay => .pay

def Tag.long : Tag → Tag
  | .double | .free => .free
  | _ => .pay

def finalTag : Nat → Tag
  | 0 => .empty
  | 1 => .one
  | _+2 => .free

def tag : Gaps → Tag
  | [] => .empty
  | k :: w => if k%2 = 0 then finalTag (k/2)
    else if k = 1 then (tag w).prepend else (tag w).long

def width : Gaps → Nat
  | [] => 0
  | k :: w => k/2 + if k%2 = 0 then 0 else 1 + width w

def cost (w) := width w + (tag w).credit

@[simp] theorem tag_even (j w) : tag ((2*j) :: w) = finalTag j := by simp [tag]
@[simp] theorem tag_p (w) : tag (1 :: w) = (tag w).prepend := by simp [tag]
@[simp] theorem tag_long (j w) : tag ((2*j+3) :: w) = (tag w).long := by
  simp [tag, Nat.add_mod, show 2*j+3 ≠ 1 by omega]

@[simp] theorem width_even (j w) : width ((2*j) :: w) = j := by simp [width]
@[simp] theorem width_p (w) : width (1 :: w) = 1 + width w := by simp [width]
@[simp] theorem width_long (j w) : width ((2*j+3) :: w) = j+2+width w := by
  rw [width, if_neg (show (2*j+3)%2 ≠ 0 by omega)]
  omega

@[simp] theorem cost_two (w) : cost (2 :: w) = 3 := rfl
@[simp] theorem cost_four (w) : cost (4 :: w) = 2 := rfl
@[simp] theorem cost_six (w) : cost (6 :: w) = 3 := rfl
@[simp] theorem cost_ten (w) : cost (1 :: 0 :: w) = 3 := rfl

theorem cost_even (j w) : 2 ≤ cost (1 :: (2*j+2) :: w) := by
  rw [show 2*j+2 = 2*(j+1) by omega]
  simp only [cost, width_p, width_even]
  omega

theorem cost_pref (j w) : cost (pref j w) ≤ j + cost w := by
  induction j with
  | zero => simp [pref]
  | succ j ih =>
    have : ∀ t : Tag, t.prepend.credit ≤ t.credit := by intro t; cases t <;> decide
    simp only [pref, cost, tag_p, width_p] at *
    have := this (tag (pref j w))
    omega

theorem cost_head (x) : cost (head3 x) ≤ 3 + cost x := by
  change cost ((2*0+3) :: 1 :: x) ≤ _
  simp only [cost, width_p, width_long, tag_p, tag_long]
  cases tag x <;> simp [Tag.long, Tag.prepend, Tag.credit] <;> omega

theorem cost_odd (j w) : j + 3 + cost w ≤ cost (1 :: (2*j+3) :: w) := by
  simp only [cost, width_p, width_long, tag_p, tag_long]
  cases tag w <;> simp [Tag.long, Tag.prepend, Tag.credit] <;> omega

theorem cost_inner (x) : cost (1 :: x) + 2 ≤ cost (head3 x) := by
  change _ ≤ cost ((2*0+3) :: 1 :: x)
  simp only [cost, width_p, width_long, tag_p, tag_long]
  cases tag x <;> simp [Tag.long, Tag.prepend, Tag.credit] <;> omega

theorem cost_shift (k x) : cost (1 :: k :: x) ≤ cost ((k+2) :: x) := by
  rcases Nat.lt_or_ge (k%2) 1 with l | l
  · obtain ⟨j, rfl⟩ : ∃ j, k = 2*j := ⟨k/2, by omega⟩
    rw [show 2*j+2 = 2*(j+1) by omega]
    simp only [cost, width_p, width_even, tag_p, tag_even]
    match j with
    | 0 | 1 => decide
    | j+2 => simp [finalTag, Tag.prepend, Tag.credit]; omega
  · by_cases s : k = 1
    · subst k
      change _ ≤ cost ((2*0+3) :: x)
      simp only [cost, width_p, width_long, tag_p, tag_long]
      cases tag x <;> simp [Tag.long, Tag.prepend, Tag.credit] <;> omega
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2*j+3 := ⟨k/2-1, by omega⟩
      rw [show 2*j+3+2 = 2*(j+1)+3 by omega]
      simp only [cost, width_p, width_long, tag_p, tag_long]
      cases tag x <;> simp [Tag.long, Tag.prepend, Tag.credit] <;> omega

theorem cost_units (k x) : 3 ≤ cost (1 :: 1 :: (k+1) :: x) := by
  simp only [cost, width_p]
  rw [width]
  split <;> omega

theorem cost_deep (k x) :
    2 + cost (1 :: (k+1) :: x) ≤ cost (1 :: 1 :: 1 :: (k+1) :: x) := by
  simp only [cost, width_p, tag_p]
  rw [tag]
  split
  · have : 0 < (k+1)/2 := by omega
    generalize (k+1)/2 = n at *
    match n with
    | 0 => omega
    | 1 | n+2 => simp [finalTag, Tag.prepend, Tag.credit]; omega
  · split <;> cases tag x <;> simp [Tag.long, Tag.prepend, Tag.credit] <;> omega

theorem cost_tail (k x) (h : k ≠ 0) (e : k ≠ 2) :
    3 + cost (k :: x) ≤ cost (1 :: 1 :: (k+2) :: x) := by
  have hw : width ((k+2) :: x) = 1 + width (k :: x) := by
    simp only [width, show (k+2)%2 = k%2 by omega]
    omega
  simp only [cost, width_p, hw, tag_p]
  simp only [tag, show (k+2)%2 = k%2 by omega, show k+2 ≠ 1 by omega, if_false]
  split
  · have : 2 ≤ k/2 := by omega
    rw [show (k+2)/2 = k/2+1 by omega]
    generalize k/2 = j at *
    match j with
    | 0 | 1 => omega
    | j+2 => simp [finalTag, Tag.prepend, Tag.credit]; omega
  · split <;> cases tag x <;> simp [Tag.long, Tag.prepend, Tag.credit] <;> omega

end Decidability.M4N2.Narrow.N30
