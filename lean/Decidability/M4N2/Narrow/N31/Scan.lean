import Decidability.M4N2.Narrow.N31.Cost
import Utmost.Calls

/-!
# The scans of #31, as data

A scan of a word `g` starts in B on a 0 just left of `g`, and returns in phase B, C or D (the
state) with the head just left of its answer, or settles. B writes a 1 and moves onto `g` in A,
and every rule passes through that point, so a scan's frame starts there: A on the first cell
of `g`, a written 1 to its left.
- The empty word is the glider, and `1` reaches it in two steps.
- `0 w` returns to the 1, steps back onto the 0 and over it, and scans `w` past a 0. After a B
  return it scans `0` and the answer again (a jump). A C or D return crosses the 0 leftward in
  D or B.
- `1 1 w` returns D with `0 1 0 w`.
- `1 0 w` steps over the 0 and scans `w` past `0 1`. After a B return it scans `0` and the
  answer past the 1. A C or D return crosses `0 1` leftward in D or C.

`ranked` checks that the scans end, by length with a bonus on a leading 0, since the jump keeps
the length. `bounded` checks `Cost`'s credit table on the rules. `linkedG` checks every rule on
the machine.
-/

namespace Decidability.M4N2.Narrow.N31

open Utmost Calls

def by2 {α : Type} (x0 x1 : α) (i : Fin 2) : α := if i.val = 0 then x0 else x1

def by3 {α : Type} (x0 x1 x2 : α) (q : Fin 3) : α :=
  match q.val with
  | 0 => x0 | 1 => x1 | _ => x2

/-! ## The rules -/

/-- Phases 0, 1, 2 return in B, C, D. -/
def st : Fin 3 → Fin 4 := by3 1 2 3

def frame : Frame 4 2 3 where
  s0 := 0
  lam := [I]
  st := st
  rho _ := []

def G : Prog 1 3 2 :=
  .read (by2
    (.call 0 [] [O] 3 (by3 (.jump 0 [] 1) (.ret 2 [I] 0) (.ret 0 [I] 0)))
    (.read (by2
      (.call 0 [] [O, I] 2 (by3
        (.call 0 [] [I] 1 (by3 (.ret 1 [O] 0) (.stop 1) (.ret 2 [O] 0)))
        (.ret 2 [O, I] 1)
        (.ret 1 [O, I] 1)))
      (.ret 2 [O, I, O] 3))
      (.stop 2)))
    (.stop 0)

/-- The glider, with one or three cells behind it. -/
def escapes : List (Macro.SCfg 4 2) := [pt 0 [I] [] false, pt 0 [I, O, I] [] false]

theorem linkedG : linked machine (fun _ => frame) escapes (fun _ => G) = true := by
  decide +kernel

/-! ## The checks -/

/-- The first letter: 0 empty, 1 a 0, 2 a 1. A cell costs one and a leading 0 earns one. -/
def lead : Auto 2 3 where
  z0 := 0
  δ i _ := if i.val = 0 then 1 else 2
  wt _ _ := 1
  bonus c := if c.val = 1 then 1 else 0

/-- An answer is one cell longer than its word, and a B answer starts with 1. -/
def leadTable : Table 3 3 := fun q _ cy =>
  if cy.val = 0 ∨ (q.val = 0 ∧ cy.val = 1) then none else some (-1)

theorem ranked : check lead { T := fun _ => leadTable } true (fun _ => G) = true := by
  decide +kernel

/-- `Cost`'s colour and cost. -/
def costA : Auto 2 12 where
  z0 := 0
  δ i c := if i = O then c0 c else c1 c
  wt i c := if i = O then w0 c else w1 c

def table : Table 3 12 := fun q ci cy =>
  if credit q ci cy = 0 then none else some ((credit q ci cy : Int) - 16)

theorem bounded : check costA { T := fun _ => table } false (fun _ => G) = true := by
  decide +kernel

theorem costA_color (w : Word) : costA.color w = color w := by
  induction w with
  | nil => rfl
  | cons i w ih => show (if i = O then c0 _ else c1 _) = _; rw [ih]; rfl

theorem costA_cost (w : Word) : costA.cost w = cost w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    show costA.cost w + (if i = O then w0 _ else w1 _) = _
    rw [ih, costA_color]
    rfl

/-! ## What the checks give -/

/-- A scan that returns. -/
def Scan (w : Word) (q : Fin 3) (y : Word) : Prop := Ev (fun _ => G) G w (.ret q y)

theorem escaped : ∀ e ∈ escapes, ∀ l x, Settles (e.denote ν₀ l x) := by
  intro e he l x
  simp only [escapes, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> rw [pt_denote] <;> exact glider _

/-- Every scan settles or returns. -/
theorem sound (g : Word) :
    (∀ l, Settles (enter 1 l (O :: g))) ∨
      ∃ q y, Scan g q y ∧ ∀ l, Reaches machine (enter 1 l (O :: g)) (exit (st q) l y) := by
  have into : ∀ l, Reaches machine (enter 1 l (O :: g)) (frame.start g l) := fun _ =>
    ⟨1, by cases g <;> rfl⟩
  obtain ⟨o, h⟩ := total (i := 0) (w := g) ranked rfl
  have s := settles_or_returns (i := 0) linkedG (fun _ => rfl) escaped h
  cases o with
  | stop => exact .inl fun l => Rank.reaches_of_reaches (into l) (s.1 rfl l)
  | ret q y => exact .inr ⟨q, y, h, fun l => (into l).trans (s.2 q y rfl l)⟩

/-- A B answer starts with 1. -/
theorem Scan.b_head {w y} (p : Scan w 0 y) : ∃ t, y = I :: t := by
  obtain ⟨d, hd, -⟩ := Calls.bound (i := 0) ranked rfl p
  match y, hd with
  | [], hd => cases hd
  | j :: t, hd =>
    rcases bit j with rfl | rfl
    · cases hd
    · exact ⟨t, rfl⟩

/-- `Cost`'s bound on a return. -/
def Bound (g : Word) (q : Fin 3) (y : Word) : Prop :=
  0 < credit q (color g) (color y) ∧ cost y + credit q (color g) (color y) ≤ cost g + 16

theorem Scan.bound {g q y} (p : Scan g q y) : Bound g q y := by
  obtain ⟨d, hd, hle⟩ := Calls.bound (i := 0) bounded rfl p
  have hd' : table q (costA.color g) (costA.color y) = some d := hd
  rw [costA_color, costA_color] at hd'
  rw [costA_cost, costA_cost] at hle
  unfold table at hd'
  by_cases h0 : credit q (color g) (color y) = 0
  · rw [if_pos h0] at hd'
    cases hd'
  · rw [if_neg h0] at hd'
    cases hd'
    exact ⟨Nat.pos_of_ne_zero h0, by omega⟩

/-! ## The descent at the frontier -/

variable {w x : Word}

theorem pair_lt (w) : measure (P w) < measure (I :: w) := by
  have h := pair_bonus (color w)
  simp only [measure, cost, color, if_pos, if_false, show I ≠ O by decide]
  omega

theorem c_lt (a : Bound (I :: O :: w) 1 x) : measure (P x) < measure (O :: w) := by
  simp only [measure, Bound, cost, color, if_pos, if_false, show I ≠ O by decide] at a ⊢
  have h := c_bonus (color w) (color x) a.1
  omega

theorem d_lt (a : Bound (I :: w) 2 x) : measure x < measure w := by
  simp only [measure, Bound, cost, color, if_false, show I ≠ O by decide] at a ⊢
  have h := d_bonus (color w) (color x) a.1
  omega

end Decidability.M4N2.Narrow.N31
