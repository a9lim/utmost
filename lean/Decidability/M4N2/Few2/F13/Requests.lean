import Decidability.M4N2.Few2.F13.Decided

/-!
# Pending requests for #13

Write a product of operations in function order (rightmost first).
The letters z and p prepend a block. All other letters ask for a
specific return, possibly after first adding one or two blocks.
A successful product needs only a finite number of scan rules.
-/

namespace Decidability.M4N2.Few2.F13.Requests

inductive Op where
  | z | p
  | b | d | h | i | j | u | v
  deriving DecidableEq

abbrev Stack := List Op

def weight : Blocks → Nat
  | [] => 0
  | .zero :: w => weight w + 1
  | .ten :: w => weight w + 2

def costOf : Op → Nat
  | .b | .j => 2
  | .d => 3
  | .h | .i | .v => 1
  | .u | .z | .p => 0

def cost : Stack → Nat
  | [] => 0
  | a :: s => costOf a + cost s

inductive Pending : Op → Prop where
  | b : Pending .b
  | d : Pending .d
  | h : Pending .h
  | i : Pending .i
  | j : Pending .j
  | u : Pending .u
  | v : Pending .v

inductive Ready : Stack → Prop where
  | nil : Ready []
  | cons : Pending a → Ready s → Ready (a :: s)

/-- Count constructors of a successful scan to bound the number of rewrites. -/
inductive Count : Blocks → Exit → Blocks → Nat → Prop where
  | base : Count (Z (P w)) .b (Z w) 1
  | push : Count w q x n → Count (Z (Z (P w))) q (P (P x)) (n+1)
  | once : Count w .b x n → Count (P w) .d (Z x) (n+1)
  | twiceB : Count w .d x n → Count (P x) .b y m → Count (P w) .d (P y) (n+m+1)
  | twiceD : Count w .d x n → Count (P x) .d y m → Count (P w) .b (P (P y)) (n+m+1)

theorem counted {w q x} (f : Pure w q x) : ∃ n, Count w q x n := by
  induction f with
  | base => exact ⟨_,.base⟩
  | push _ ih => obtain ⟨_,a⟩ := ih; exact ⟨_,.push a⟩
  | once _ ih => obtain ⟨_,a⟩ := ih; exact ⟨_,.once a⟩
  | twiceB _ _ ih jh =>
    obtain ⟨_,a⟩ := ih
    obtain ⟨_,b⟩ := jh
    exact ⟨_,.twiceB a b⟩
  | twiceD _ _ ih jh =>
    obtain ⟨_,a⟩ := ih
    obtain ⟨_,b⟩ := jh
    exact ⟨_,.twiceD a b⟩

theorem Count.scan {w q x n} (f : Count w q x n) : Pure w q x := by
  induction f with
  | base => exact .base
  | push _ ih => exact .push ih
  | once _ ih => exact .once ih
  | twiceB _ _ ih jh => exact .twiceB ih jh
  | twiceD _ _ ih jh => exact .twiceD ih jh

theorem Count.weight_eq {w q x n} (f : Count w q x n) :
    weight w = weight x + loss q := by
  induction f <;> simp only [P,weight,loss] at * <;> omega

/-- Each scan constructor supplies eight units. Waiting for a block
uses up one unit, even if the scan has yet to select its first rule. -/
inductive Act : Op → Blocks → Blocks → Nat → Prop where
  | z : Act .z w (Z w) 1
  | p : Act .p w (P w) 1
  | b : Count w .b x n → Act .b w x (8*n+3)
  | d : Count w .d x n → Act .d w x (8*n+3)
  | h : Count (P w) .d x n → Act .h w x (8*n+2)
  | i : Count (Z w) .b x n → Act .i w x (8*n+2)
  | j : Count (Z w) .d x n → Act .j w x (8*n+2)
  | u : Count (Z (Z w)) .b x n → Act .u w x (8*n+1)
  | v : Count (Z (Z w)) .d x n → Act .v w x (8*n+1)

inductive Exec : Stack → Blocks → Blocks → Nat → Prop where
  | nil : Exec [] w w 0
  | cons : Act a y x n → Exec s w y m → Exec (a :: s) w x (n+m)

def Runs (s : Stack) (w : Blocks) := ∃ x n, Exec s w x n

theorem Act.weight_eq {a w x n} (g : Act a w x n) (r : Pending a) :
    weight w = weight x + costOf a := by
  cases g with
  | z | p => cases r
  | b f | d f | h f | i f | j f | u f | v f =>
    have := f.weight_eq
    simp only [Z,P,weight,loss,costOf] at *
    omega

theorem Exec.weight_eq {s w x n} (g : Exec s w x n) (r : Ready s) :
    weight w = weight x + cost s := by
  induction g with
  | nil => rfl
  | cons a _ ih =>
    cases r with
    | cons ha t =>
      rw [ih t,a.weight_eq ha,cost,Nat.add_assoc]

theorem Runs.le {s w} (g : Runs s w) (r : Ready s) : cost s ≤ weight w := by
  obtain ⟨x,n,f⟩ := g
  rw [f.weight_eq r]
  exact Nat.le_add_left _ _

end Decidability.M4N2.Few2.F13.Requests
