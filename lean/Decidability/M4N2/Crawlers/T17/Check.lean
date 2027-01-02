import Decidability.M4N2.Crawlers.T17.Tape

/-!
# Four colors for T17
-/

namespace Decidability.M4N2.Crawlers.T17

open Utmost Mode Tag Frame

/-- Number of initial m frames, retaining 0, 1, even ≥ 2 and odd ≥ 3. -/
abbrev Color := Fin 4

def next (s : Frame) (i : Color) : Color :=
  match s, i.val with
  | n, _ => 0
  | m, 0 => 1
  | m, 1 => 2
  | m, 2 => 3
  | m, _ => 2

def weight (s : Frame) (i : Color) : Nat :=
  match s, i.val with
  | m, 2 | n, 0 => 1
  | n, 2 => 2
  | _, _ => 0

def pre : Stack → Color → Color
  | [], j => j
  | s :: w, j => next s (pre w j)

def add : Stack → Color → Nat
  | [], _ => 0
  | s :: w, j => add w j + weight s (pre w j)

def mass : Stack → Nat
  | [] => 0
  | m :: w => mass w + 1
  | n :: w => mass w + 2

/-- Number of right cells at entry, less the 1 waiting at G on return. -/
def width : Mode → Nat
  | P => 0
  | R => 2
  | R0 | R1 => 3
  | R01 | R11 => 4
  | R111 => 5

def kept : Tag → Nat
  | bare => 0
  | one => 1
  | two => 2

/-- A bias on the cost for comparing recursive calls. -/
def height (a : Mode) : Nat :=
  5 * width a + match a with
  | P => 4
  | R => 3
  | R01 => 2
  | _ => 0

abbrev Entries := List (Color × Nat)

structure Row where
  noneLeft : Entries
  oneLeft : Entries
  twoLeft : Entries

/-- Each pair is an output color and a credit. The output cost plus
credit is at most the input cost plus two. -/
def row (a : Mode) (i : Color) : Row :=
  match a, i.val with
  | R, 0 =>
    ⟨[(0,1)], [], []⟩
  | R, 1 =>
    ⟨[(0,2), (1,4), (2,6), (3,7)], [(0,4), (1,3), (2,5), (3,6)], [(0,6), (1,5), (2,7), (3,8)]⟩
  | R, 2 =>
    ⟨[(0,3), (1,5), (2,7), (3,8)], [(0,5), (1,1), (2,6), (3,7)], [(0,7), (1,6), (2,8), (3,9)]⟩
  | R, _ =>
    ⟨[(0,2), (1,7), (2,9), (3,10)], [(0,7), (1,3), (2,8), (3,9)], [(0,9), (1,8), (2,10), (3,11)]⟩
  | P, 0 =>
    ⟨[(0,2), (1,4), (2,6), (3,7)], [(0,4), (1,3), (2,5), (3,6)], [(0,6), (1,5), (2,7), (3,8)]⟩
  | P, 1 =>
    ⟨[(0,3), (1,5), (2,7), (3,8)], [(0,2), (1,4), (2,6), (3,7)], [(0,7), (1,6), (2,8), (3,9)]⟩
  | P, 2 =>
    ⟨[(0,1), (1,6), (2,8), (3,9)], [(0,3), (1,5), (2,7), (3,8)], [(0,8), (1,7), (2,9), (3,10)]⟩
  | P, _ =>
    ⟨[(0,3), (1,8), (2,10), (3,11)], [(0,2), (1,7), (2,9), (3,10)], [(0,10), (1,9), (2,11), (3,12)]⟩
  | R0, 0 =>
    ⟨[(1,1)], [], []⟩
  | R0, 1 =>
    ⟨[(0,6), (1,2), (2,4), (3,5)], [(0,5), (1,7), (2,9), (3,10)], [(0,4), (1,3), (2,5), (3,6)]⟩
  | R0, 2 =>
    ⟨[(0,7), (1,3), (2,5), (3,6)], [(0,6), (1,8), (2,10), (3,11)], [(0,5), (1,1), (2,6), (3,7)]⟩
  | R0, _ =>
    ⟨[(0,9), (1,2), (2,7), (3,8)], [(0,8), (1,10), (2,12), (3,13)], [(0,7), (1,3), (2,8), (3,9)]⟩
  | R01, 0 =>
    ⟨[], [(1,1)], []⟩
  | R01, 1 =>
    ⟨[(0,4), (1,3), (2,5), (3,6)], [(0,6), (1,2), (2,4), (3,5)], [(0,5), (1,4), (2,6), (3,7)]⟩
  | R01, 2 =>
    ⟨[(0,5), (1,1), (2,3), (3,4)], [(0,4), (1,3), (2,5), (3,6)], [(0,3), (1,2), (2,4), (3,5)]⟩
  | R01, _ =>
    ⟨[(0,7), (1,3), (2,5), (3,6)], [(0,6), (1,2), (2,7), (3,8)], [(0,5), (1,4), (2,6), (3,7)]⟩
  | R1, 0 =>
    ⟨[], [(0,1)], []⟩
  | R1, 1 =>
    ⟨[(0,3), (1,5), (2,7), (3,8)], [(0,2), (1,4), (2,6), (3,7)], [(0,7), (1,6), (2,8), (3,9)]⟩
  | R1, 2 =>
    ⟨[(0,1), (1,6), (2,8), (3,9)], [(0,3), (1,5), (2,7), (3,8)], [(0,8), (1,7), (2,9), (3,10)]⟩
  | R1, _ =>
    ⟨[(0,3), (1,8), (2,10), (3,11)], [(0,2), (1,7), (2,9), (3,10)], [(0,10), (1,9), (2,11), (3,12)]⟩
  | R11, 0 =>
    ⟨[(0,0)], [], []⟩
  | R11, 1 =>
    ⟨[(0,1), (1,6), (2,8), (3,9)], [(0,3), (1,5), (2,7), (3,8)], [(0,8), (1,7), (2,9), (3,10)]⟩
  | R11, 2 =>
    ⟨[(0,2), (1,7), (2,9), (3,10)], [(0,1), (1,6), (2,8), (3,9)], [(0,9), (1,8), (2,10), (3,11)]⟩
  | R11, _ =>
    ⟨[(0,1), (1,9), (2,11), (3,12)], [(0,3), (1,8), (2,10), (3,11)], [(0,11), (1,10), (2,12), (3,13)]⟩
  | R111, 0 =>
    ⟨[], [(0,0)], []⟩
  | R111, 1 =>
    ⟨[(0,2), (1,7), (2,9), (3,10)], [(0,1), (1,6), (2,8), (3,9)], [(0,9), (1,8), (2,10), (3,11)]⟩
  | R111, 2 =>
    ⟨[(0,0), (1,8), (2,10), (3,11)], [(0,2), (1,7), (2,9), (3,10)], [(0,10), (1,9), (2,11), (3,12)]⟩
  | R111, _ =>
    ⟨[(0,2), (1,10), (2,12), (3,13)], [(0,1), (1,9), (2,11), (3,12)], [(0,12), (1,11), (2,13), (3,14)]⟩

def table (a : Mode) (q : Tag) (i : Color) : Entries :=
  match q with
  | bare => (row a i).noneLeft
  | one => (row a i).oneLeft
  | two => (row a i).twoLeft

abbrev Offer (a q i j u v) :=
  ∃ e ∈ table a q i, e.1 = j ∧ u + e.2 ≤ v

abbrev First (v a k i) :=
  height k < add v i + 5 * mass v + height a

abbrev Simple (v y a q k t i) :=
  width k + mass y + kept q = mass v + width a + kept t ∧
  ∀ e ∈ table k t i, Offer a q (pre v i) (pre y e.1) (add y e.1) (add v i + e.2)

abbrev Nested (v a k t b i) :=
  width k + width b = mass v + width a + kept t ∧
  ∀ e ∈ table k t i,
    5 * width k + 2 + height b < add v i + 5 * mass v + height a + e.2 + 5 * kept t ∧
    ∀ q, ∀ u ∈ table b q e.1, Offer a q (pre v i) u.1 2 (add v i + e.2 + u.2)

/-- Run k first, then feed its result a 1. Only tag two makes another call. -/
abbrev FeedI (v a k i) :=
  First v a k i ∧
  Simple v [] a one k bare i ∧
  Simple v [n] a bare k one i ∧
  Nested v a k two R0 i

set_option Elab.async false
set_option maxHeartbeats 4000000

theorem nR_check : ∀ i, Offer R bare (next n i) (pre [n,m,m] i)
    (add [n,m,m] i) (weight n i + 2) := by decide +kernel

theorem nP_check : ∀ i, First [n] P R i ∧ ∀ q, Simple [n] [] P q R q i := by
  decide +kernel

theorem mR_check : ∀ i, First [m] R P i ∧ Simple [m] [n,m] R bare P bare i ∧
    Nested [m] R P one R01 i ∧ Nested [m] R P two R111 i := by decide +kernel

theorem feedO_check : ∀ i, First [] R0 R i ∧ Simple [] [m] R0 bare R bare i ∧
    Simple [] [] R0 two R one i ∧ Nested [] R0 R two R1 i := by decide +kernel

theorem mP_check : ∀ i, FeedI [m] P P i := by decide +kernel
theorem r1_check : ∀ i, FeedI [] R1 R i := by decide +kernel
theorem r01_check : ∀ i, FeedI [] R01 R0 i := by decide +kernel
theorem r11_check : ∀ i, FeedI [] R11 R1 i := by decide +kernel
theorem r111_check : ∀ i, FeedI [] R111 R11 i := by decide +kernel

theorem frontier_check : ∀ i q, q ≠ bare → ∀ e ∈ table R1 q i, e.1 ≠ 0 → 4 ≤ e.2 := by
  decide +kernel

end Decidability.M4N2.Crawlers.T17
