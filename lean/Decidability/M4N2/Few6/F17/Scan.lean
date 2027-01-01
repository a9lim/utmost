import Utmost.Calls
import Utmost.Exempt

/-!
# The scans of #17, as data

A scan starts in B on the first cell of a right word with a 0 to its left, and returns
past that 0 in phase A, B, C or D (the state), having written 10101, 01, 101 or 0101 in front
of its answer. The rules (`4x2-few6.md` §1): the empty word escapes to the right into the
closed set; `1` and `10v` return C; `0w` calls `w` and crosses one 1; `11w` calls `w`, crosses
two 0s, and after a B or C return scans again on `1` and the answer.

`ranked` checks a nine-state cost found by the few6 lane, `paired` the parity of the first run
of 1s, and `linkedG` every rule on the machine.
-/

namespace Decidability.M4N2.Few6.F17

open Utmost Calls

/-- Standard-format TM (4, 2): `0LB---_1LC0RD_1RD0LD_1LA0RB` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 9 12
    [0, 1, 2, 3, 4, 5, 6, 5, 7, 5, 7, 5, 8, 5, 7, 5, 7, 5]
    [0, 1, 2, 3, 4, 5, 6, 7, 4, 8, 9, 10, 4, 11, 6, 7, 2, 3, 4, 5, 6, 7, 9, 10]
    0xfff000002000001000000000000000002000001000000000000000002255001000daa001000000002000000000000000daa000002000001000000923000000002000244000000000000000002244923000488a2500082040a000040000000200255800422000a25000922

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

abbrev Settles (c) := Rank.Reaches machine (Rank.settled machineClosed) c

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)

def by2 {α : Type} (x0 x1 : α) (i : Fin 2) : α := if i.val = 0 then x0 else x1

def by4 {α : Type} (x0 x1 x2 x3 : α) (q : Fin 4) : α :=
  match q.val with
  | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3

/-! ## The rules -/

/-- Phases 0–3 are A–D, the state on return. -/
def frame : Frame 4 2 4 where
  s0 := 1
  lam := [O]
  st q := q
  rho := by4 [I, O, I, O, I] [O, I] [I, O, I] [O, I, O, I]

def zero : Prog 1 4 2 :=
  .call 0 [] [I] 3 (by4 (.stop 1) (.ret 1 [I] 2) (.ret 3 [] 0) (.ret 3 [I] 8))

def pairB : Prog 1 4 2 :=
  .call 0 [I] [I, I] 6 (by4 (.stop 1) (.ret 1 [I, I] 5) (.ret 3 [I] 9) (.ret 3 [I, I] 17))

def pairC : Prog 1 4 2 :=
  .call 0 [I] [I, I, O] 5 (by4 (.stop 1) (.ret 2 [I, I] 6) (.ret 0 [I] 10) (.ret 0 [I, I] 18))

def two : Prog 1 4 2 :=
  .call 0 [] [O, O] 2 (by4 (.ret 2 [O, I, O, I] 1) pairB pairC (.ret 1 [O, I, O, I] 1))

def G : Prog 1 4 2 :=
  .read (by2 zero (.read (by2 (.ret 2 [] 3) two) (.ret 2 [] 3))) (.stop 0)

def escapes : List (Macro.SCfg 4 2) := [pt 1 [O] [] false]

theorem linkedG : linked machine (fun _ => frame) escapes (fun _ => G) = true := by
  decide +kernel

/-! ## The cost -/

private def pick {α : Type} (x0 x1 x2 x3 x4 x5 x6 x7 x8 : α) (i : Fin 9) : α :=
  match i.val with
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4
  | 5 => x5 | 6 => x6 | 7 => x7 | _ => x8

/-- Read from the far end. A 0 costs one and a 1 by the state. -/
def cost : Auto 2 9 where
  z0 := 0
  δ := by2 (pick 0 6 7 8 0 8 0 0 0) (pick 1 2 2 2 2 2 3 4 5)
  wt i c := by2 1 (pick 1 1 1 2 2 1 0 0 1 c) i

def credit (q : Fin 4) (i : Fin 9) : Fin 9 → Nat :=
  match q.val, i.val with
  | 0, 2 => pick 0 2 2 3 3 2 0 0 0
  | 1, 0 => pick 0 0 1 0 0 0 0 0 0
  | 1, 2 => pick 1 0 1 0 0 0 1 0 1
  | 1, 7 => pick 0 1 1 2 0 1 0 0 0
  | 2, 1 => pick 1 0 0 0 2 0 2 2 2
  | 2, 2 => pick 1 0 1 0 0 0 0 0 0
  | 2, 3 => pick 0 1 0 0 0 0 0 0 0
  | 2, 4 => pick 0 0 1 0 0 0 0 0 0
  | 2, 5 => pick 0 0 0 2 0 2 0 0 0
  | 3, 0 | 3, 2 => pick 0 2 2 3 3 2 0 0 0
  | 3, 6 => pick 2 0 0 0 3 0 3 3 3
  | 3, 7 => pick 2 0 2 0 0 0 0 0 0
  | 3, 8 => pick 0 2 0 3 0 2 0 0 0
  | _, _ => fun _ => 0

def table : Table 4 9 := fun q i j => if credit q i j = 0 then none else some (credit q i j)

def credits : Credits 1 4 9 := { T := fun _ => table }

theorem ranked : check cost credits true (fun _ => G) = true := by decide +kernel

/-! ## The parity of the first run of 1s -/

/-- 0 empty, 1 a leading 0, 2 an odd first run of 1s, 3 an even one. -/
def parity : Auto 2 4 where
  z0 := 0
  δ := by2 (fun _ => 1) (by4 2 2 3 2)
  wt _ _ := 0

/-- An odd first run returns A or C. A B return from a word starting with 1 has an answer
    whose first run is even. -/
def parityTable : Table 4 4 := fun q i j =>
  if (i = 2 ↔ (q = 0 ∨ q = 2)) ∧ (q = 1 → i ≠ 0 → i ≠ 1 → j ≠ 2) then some 0 else none

def parityCredits : Credits 1 4 4 := { T := fun _ => parityTable }

theorem paired : check parity parityCredits false (fun _ => G) = true := by decide +kernel

/-! ## What the checks give -/

abbrev start (w l : Word) : Config 4 2 := frame.start w l
abbrev back (q : Fin 4) (x l : Word) : Config 4 2 := frame.back q x l

theorem wf : machineClosed.wellFormed 2 = true := Mitm.wellFormed_of_check machineClosed_check

theorem start_nil (l) : Settles (start [] l) := by
  obtain ⟨hl, _, hd, _⟩ := machineClosed.wellFormed_spec 2 wf
  have check : ∀ i : Fin 9, machineClosed.nonhalt (machineClosed.dL i.val 0) 1 0 0 = true := by
    decide +kernel
  exact ⟨0, check ⟨_, machineClosed.classL_lt hl hd l⟩⟩

theorem escaped : ∀ e ∈ escapes, ∀ l x, Settles (e.denote ν₀ l x) := by
  intro e he l x
  simp only [escapes, List.mem_singleton] at he
  subst he
  rw [pt_denote]
  exact start_nil l

/-- A scan that returns. -/
def Scan (w : Word) (q : Fin 4) (y : Word) : Prop := Ev (fun _ => G) G w (.ret q y)

/-- Every scan settles or returns. -/
theorem scan (w : Word) :
    (∀ l, Settles (start w l)) ∨
      ∃ q y, Scan w q y ∧ ∀ l, Reaches machine (start w l) (back q y l) := by
  obtain ⟨o, h⟩ := total (i := 0) (w := w) ranked rfl
  have s := settles_or_returns (i := 0) linkedG (fun _ => rfl) escaped h
  cases o with
  | stop => exact .inl (s.1 rfl)
  | ret q y => exact .inr ⟨q, y, h, s.2 q y rfl⟩

theorem Scan.parity {w q y} (h : Scan w q y) :
    (parity.color w = 2 ↔ (q = 0 ∨ q = 2)) ∧
      (q = 1 → parity.color w ≠ 0 → parity.color w ≠ 1 → parity.color y ≠ 2) := by
  obtain ⟨d, hd, _⟩ := bound (i := 0) paired rfl h
  simp only [parityCredits, parityTable] at hd
  split at hd
  · assumption
  · cases hd

end Decidability.M4N2.Few6.F17
