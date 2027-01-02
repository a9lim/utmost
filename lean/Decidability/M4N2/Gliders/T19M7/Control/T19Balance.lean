import Decidability.M4N2.Gliders.T19M7.Control.T19Handlers

/-!
# A counter with an internal zero test

The live value is either zero (flag) or positive (header). An invalid
execution also has the header but can never reach the flag again.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Balance

open Utmost Control Formula Row

variable {p q w x y z : Word}
def flag : Word := [I,I,I,I,I,O,O,O,O,I,O,I,O,I,O,O,I,O,I,O,O,O,I,O,O] -- 1111100001010100101000100
def stripe : Word := [I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,O,O,O,O,I,O,I,O,O,I,O,O,O,I,O,O,O,I,O,I,O,O,O,O,I,O,I,O,O,I,O,O,O,I,O,O,O,I,O] -- 11100001011111111100100010001011111000010100100010001010000101001000100010
def trap : Word := [I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,O,O,O,O,I,O,I,I,O,O,O,I,O,I,O,I,I,O] -- 11100001011111111100100010001011111000010110001010110
def miss : Word := [I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,O,O,O,O,I,O,I,O,O,O,O,I,O,O,O,I,O,O,O,I,O,I,I,O,I,O,O,I,O,O,O,I,O,O,O,I,O] -- 111000010111111111001000100010111110000101000010001000101101001000100010
def liftOp : Word := [O,I,I,O,O,I,I,O,I,I,O,I,I,I,O,I,I,O,O,I,I,I,O,O,I,I,O,I,I,O,I,I,O,I,O,O,I,O,I,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,O,I,I,O,O,I,O,I] -- T00TT00T00T000T00TT000TT00T00T00T0TT0T0TT0T00T00T0T0TTT00TT0T0
def passOp : Word := [O,O,I,I,O,I,O,O,I,I,I,O,O,O,I,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,O,I,I,O,O,I,O,I] -- TT00T0TT000TTT0TT0T00T00T0T0TTT00TT0T0
def copyOp : Word := [O,I,I,O,I,I,O,I,O,O,I,O,I,I,O,I,I,O,I,I,O,I,O,O,I,O,I,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,O,I,I,O,O,I,O,I] -- T00T00T0TT0T00T00T00T0TT0T0TT0T00T00T0T0TTT00TT0T0
def zeroOp : Word := [I,O,O,I,O,I,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,O,I,I,O,O,I,O,I,O,I,I,O,I,I,O,I,O,O,I,O,I,I,O,I,I,O,I,I,O,I,O,O,I,O,I,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,O,I,I,O,O,I,O,I] -- 0TT0T0TT0T00T00T0T0TTT00TT0T0T00T00T0TT0T00T00T00T0TT0T0TT0T00T00T0T0TTT00TT0T0
def finish : Word := [O,O,O,I,I,O,I,O,O,I,O,I,O,I] -- TTT00T0TT0T0T0

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

def passes (p x y : Word) : Bool :=
  match runPrefix 120 p x with
  | none => false
  | some w => decide (w = y ++ w.drop y.length)

theorem passed (h : passes p x y) : Sends p x y := by
  unfold passes at h
  cases a : runPrefix 120 p x with
  | none => rw [a] at h; contradiction
  | some w =>
    rw [a] at h
    exact sends 120 (w.drop y.length) (a.trans (congrArg some (of_decide_eq_true h)))

theorem peelHead : Replay.peel 240 passOp header = some (O :: copyOp) := by
  decide +kernel

theorem peelStripe : Replay.peel 360 [O] stripe = some (O :: copyOp) := by
  decide +kernel

theorem through (a : Acts passOp (header ++ x) y) (b : Acts copyOp y z) :
    Acts passOp (header ++ (stripe ++ x)) z := by
  have t := peel_back _ peelHead a
  exact Replay.peel_ok _ peelHead (.call (by
    have d := Replay.peel_ok _ peelStripe t
    cases d with
    | call h g => cases g; exact h) b)

theorem copyFlag : Sends copyOp flag flag := passed (by decide +kernel)
theorem copyHead (x : Word) : Acts copyOp (header ++ x) (header ++ (stripe ++ x)) := by
  rw [← List.append_assoc]
  exact run_ok (n := 120) (by decide +kernel) x

theorem popTrap : Sends passOp (header ++ trap) (header ++ trap) := passed (by decide +kernel)
theorem popMiss : Sends passOp (header ++ miss) (header ++ miss) := passed (by decide +kernel)
theorem popFlag : Sends (passOp ++ copyOp) flag (header ++ trap) := passed (by decide +kernel)
theorem checkFlag : Sends zeroOp flag flag := passed (by decide +kernel)
theorem checkHead : Sends zeroOp header (header ++ miss) := passed (by decide +kernel)
theorem endFlag : Sends finish flag (state 4) := passed (by decide +kernel)
theorem endHead : Sends finish header (state 0) := passed (by decide +kernel)
theorem incFlag : Sends liftOp flag header := passed (by decide +kernel)
theorem incHead : Sends liftOp header header := passed (by decide +kernel)
theorem pairFlag : Sends (liftOp ++ passOp) flag flag := passed (by decide +kernel)
theorem pairHead (x : Word) : Acts (liftOp ++ passOp) (header ++ x)
    (header ++ (stripe ++ (stripe ++ x))) := by
  rw [← List.append_assoc,← List.append_assoc]
  exact run_ok (n := 120) (by decide +kernel) x

abbrev Value := Option Nat
def inc (c : Value) := c.map Nat.succ
def dec : Value → Value
  | some (n+1) => some n
  | _ => none
def guardZero : Value → Value
  | some 0 => some 0
  | _ => none

variable {c : Value}

theorem dec_inc (c : Value) : dec (inc c) = c := by cases c <;> rfl
theorem inc_nonzero (c : Value) : inc c ≠ some 0 := by
  cases c <;> simp [inc]

/-- At each positive value a pass removes one layer. The two permanent
traps are active even when their suffix contains another program. -/
inductive Rep : Value → Word → Prop where
  | zero (x : Word) : Rep (some 0) (flag ++ x)
  | trapped (x : Word) : Rep none (header ++ (trap ++ x))
  | missed (x : Word) : Rep none (header ++ (miss ++ x))
  | next {c : Value} {x y : Word} : Acts passOp (header ++ x) y → Rep c y → Rep (inc c) (header ++ x)
  | pad {c : Value} {x : Word} : Rep c (header ++ x) → Rep c (header ++ (stripe ++ x))

theorem shape (h : Rep c w) :
    (c = some 0 ∧ ∃ x, w = flag ++ x) ∨ (c ≠ some 0 ∧ ∃ x, w = header ++ x) := by
  induction h with
  | zero x => exact .inl ⟨rfl,x,rfl⟩
  | trapped x | missed x => exact .inr ⟨by decide,_,rfl⟩
  | next _ _ => exact .inr ⟨inc_nonzero _,_,rfl⟩
  | pad _ ih =>
    rcases ih with ⟨_,x,h⟩ | ⟨t,_⟩
    · have h' : [I,I,I,I,O] = [I,I,I,I,I] := congrArg (List.take 5) h
      exact absurd h' (by decide)
    · exact .inr ⟨t,_,rfl⟩

theorem copy (h : Rep c w) : ∃ v, Acts copyOp w v ∧ Rep c v := by
  rcases shape h with ⟨rfl,x,rfl⟩ | ⟨_,x,rfl⟩
  · obtain ⟨u,b⟩ := copyFlag
    exact ⟨_,b x,.zero _⟩
  · exact ⟨_,copyHead x,.pad h⟩

theorem step (h : Rep c w) (g : c ≠ some 0) :
    ∃ v, Acts passOp w v ∧ Rep (dec c) v := by
  induction h with
  | zero x => exact (g rfl).elim
  | trapped x =>
    obtain ⟨u,b⟩ := popTrap
    have d := b x
    rw [List.append_assoc,List.append_assoc] at d
    exact ⟨_,d,.trapped _⟩
  | missed x =>
    obtain ⟨u,b⟩ := popMiss
    have d := b x
    rw [List.append_assoc,List.append_assoc] at d
    exact ⟨_,d,.missed _⟩
  | next a t => rw [dec_inc]; exact ⟨_,a,t⟩
  | pad _ ih =>
    obtain ⟨_,a,t⟩ := ih g
    obtain ⟨_,b,u⟩ := copy t
    exact ⟨_,through a b,u⟩

theorem up (h : Rep c w) :
    ∃ v, Acts liftOp w v ∧ Rep (inc c) v := by
  rcases shape h with ⟨rfl,x,rfl⟩ | ⟨_,x,rfl⟩
  · obtain ⟨r,a⟩ := incFlag
    obtain ⟨s,b⟩ := pairFlag
    obtain ⟨_,t,d⟩ := (b x).parts
    cases Handlers.unique t (a x)
    exact ⟨_,a x,.next d (.zero _)⟩
  · obtain ⟨r,a⟩ := incHead
    obtain ⟨_,t,d⟩ := (pairHead x).parts
    cases Handlers.unique t (a x)
    exact ⟨_,a x,.next d (.pad (.pad h))⟩

theorem down (h : Rep c w) :
    ∃ v, Acts (passOp ++ copyOp) w v ∧ Rep (dec c) v := by
  rcases shape h with ⟨rfl,x,rfl⟩ | ⟨g,_⟩
  · obtain ⟨u,a⟩ := popFlag
    have d := a x
    rw [List.append_assoc] at d
    exact ⟨_,d,.trapped _⟩
  · obtain ⟨_,a,t⟩ := step h g
    obtain ⟨_,b,u⟩ := copy t
    exact ⟨_,a.append b,u⟩

theorem zero (h : Rep c w) :
    ∃ v, Acts zeroOp w v ∧ Rep (guardZero c) v := by
  rcases shape h with ⟨rfl,x,rfl⟩ | ⟨g,x,rfl⟩
  · obtain ⟨u,a⟩ := checkFlag
    exact ⟨_,a x,.zero _⟩
  · obtain ⟨u,a⟩ := checkHead
    have d := a x
    rw [List.append_assoc] at d
    have e : guardZero c = none := by
      match c with
      | none => rfl
      | some 0 => contradiction
      | some (_+1) => rfl
    rw [e]
    exact ⟨_,d,.missed _⟩

inductive Op where
  | plus
  | minus
  | isZero
  | positive
deriving DecidableEq

def instruction : Op → Word
  | .plus => liftOp
  | .minus => passOp ++ copyOp
  | .isZero => zeroOp
  | .positive => (passOp ++ copyOp) ++ liftOp

def nextValue (c : Value) : Op → Value
  | .plus => inc c
  | .minus => dec c
  | .isZero => guardZero c
  | .positive => inc (dec c)

theorem sizes :
    (stream (instruction .plus)).length = 90 ∧
    (stream (instruction .minus)).length = 132 ∧
    (stream (instruction .isZero)).length = 118 ∧
    (stream (instruction .positive)).length = 222 ∧
    (stream finish).length = 22 := by decide +kernel

theorem positive (c : Value) :
    nextValue c .positive = if c = some 0 then none else c := by
  match c with
  | none => rfl
  | some 0 => rfl
  | some (_+1) => rfl

theorem one (o : Op) (h : Rep c w) :
    ∃ v, Acts (instruction o) w v ∧ Rep (nextValue c o) v := by
  cases o with
  | plus => exact up h
  | minus => exact down h
  | isZero => exact zero h
  | positive =>
    obtain ⟨_,a,t⟩ := down h
    obtain ⟨_,b,u⟩ := up t
    exact ⟨_,a.append b,u⟩

abbrev Prog := List Op
def code (p : Prog) := p.flatMap instruction
def eval (p : Prog) (c : Value := some 0) := p.foldl nextValue c

theorem invalid (p : Prog) : eval p none = none := by
  induction p with
  | nil => rfl
  | cons o p ih => cases o <;> exact ih

theorem run (p : Prog) (h : Rep c w) :
    ∃ v, Acts (code p) w v ∧ Rep (eval p c) v := by
  induction p generalizing c w with
  | nil => exact ⟨_,.nil _,h⟩
  | cons o p ih =>
    obtain ⟨_,a,t⟩ := one o h
    obtain ⟨_,b,u⟩ := ih t
    exact ⟨_,a.append b,u⟩

def label (c : Value) : Nat := if c = some 0 then 4 else 0

theorem result (p : Prog) (h : Rep c w) :
    ∃ y, Acts (code p ++ finish) w (state (label (eval p c)) ++ y) := by
  obtain ⟨_,a,t⟩ := run p h
  rcases shape t with ⟨e,x,rfl⟩ | ⟨g,x,rfl⟩
  · obtain ⟨_,b⟩ := endFlag
    rw [label,if_pos e]
    exact ⟨_,a.append (b x)⟩
  · obtain ⟨_,b⟩ := endHead
    rw [label,if_neg g]
    exact ⟨_,a.append (b x)⟩

def input (p : Prog) (x : Word) : Tape 2 :=
  Tape.atL (stream (code p ++ finish) ++ [I,I,I]) (chunk 0 (flag ++ x))

theorem machine (p : Prog) (x : Word) :
    HaltsFrom (TM.ofCode 4 2 3854597411) 0 (input p x) ↔ eval p = some 0 := by
  rw [← show Live.M = TM.ofCode 4 2 3854597411 from Live.machine_eq.symm]
  obtain ⟨v,a⟩ := result p (.zero x)
  apply (Formula.halts_iff (placement a [I,I,I])).trans
  by_cases e : eval p = some 0
  · rw [label,if_pos e]
    exact ⟨fun _ => e,fun _ => accept v⟩
  · rw [label,if_neg e]
    exact ⟨fun h => (reject v h).elim,fun h => (e h).elim⟩

def seed : Word := [I,O,O,I,O,O,O,I,O,I,O,O,O,I,O,I,O,O,O,I,O,O] -- 1001000101000101000100
def closeOp : Word := [O,O,O,I,I,O,I,O,O,I,O,I]
theorem close_eq : closeOp ++ cycle = finish := rfl
theorem start (x : Word) : Acts cycle (seed ++ x) (flag ++ x) :=
  run_ok (n := 120) (by decide +kernel) x

def packed (p : Prog) (x : Word) :=
  I :: (Formula.wire (I :: (code p ++ closeOp)) ++ [O,I]) ++ (seed ++ x)

theorem single (p : Prog) (x : Word) :
    ∃ y, J (packed p x) (some (state (label (eval p)) ++ y)) := by
  obtain ⟨v,a⟩ := result p (.zero x)
  have t := (start x).append a
  rw [← close_eq,← List.append_assoc,← List.append_assoc] at t
  rw [List.append_assoc cycle] at t
  have g := Control.as_input (p := code p ++ closeOp) t
  have e := pack_append (I :: (code p ++ closeOp)) [] (seed ++ x)
  rw [List.append_nil] at e
  rw [e] at g
  refine ⟨v,?_⟩
  simp only [packed,List.cons_append,List.append_assoc,List.nil_append] at g ⊢
  exact g

theorem fifth (p : Prog) (x : Word) :
    ∃ y, J (packed p x) (some y) ∧ (y[4]? = some O ↔ eval p = some 0) := by
  obtain ⟨y,h⟩ := single p x
  refine ⟨_,h,?_⟩
  by_cases e : eval p = some 0
  · rw [label,if_pos e]
    exact ⟨fun _ => e,fun _ => rfl⟩
  · rw [label,if_neg e]
    exact ⟨fun h => absurd (show some I = some O from h) (by decide),fun h => (e h).elim⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Balance
