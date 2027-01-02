import Decidability.M4N2.Gliders.T19M7.Readers.TriFuel

/-!
# An internally generated program and the transition to execution

Each A consumes one record and each B consumes three. The two
preparatory records before the program change the reader at the end.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Emit

open Utmost Control Row Serial

set_option maxRecDepth 24000
set_option maxHeartbeats 5600000

variable {p w x y z : Word} {n : Nat}

def reader : Word := [I,O,O,I,O,I,I,I,O,O,O,O,O,O,I,O,O,O,I,O,O,O,I,O] -- 100101110000001000100010
def temp : Word := [I,O,O,I,O,I,O,O,O,O,O,O,I,O,O,O,I,O,O,O,I,O,I,O,O,I,O,I] -- 1001010000001000100010100101
def switch : Word := [I,I,I,O,O,O,O,O,O,I,O,I,O,O,I,O,O,O,I,O,I,O,I,I,O,I,O,I,I,O,O,I,O] -- 111000000101001000101011010110010
def mid : Word := [I,O,O,O,O,O,O,I,O,I,I,I,O,O,I,O,O,O,I,O,I,O,I,I,O,I,O,I,I,O,O,I,O,I] -- 1000000101110010001010110101100101
def da : Word := [I,O,O,I,O,I] -- 100101
def db : Word := [I,I,O,I,I,O,I,I,O,I,I,O,O,I,O,I] -- 1101101101100101
def Qa : Word := [I,I,O,O,I,O] -- 110010
def Qb : Word := [I,I,I,O,I,I,O,I,I,O,I,I,O,O,I,O] -- 1110110110110010

def Q : Word := [O,I,O] -- T0T
def callA : Word := [I,I,O,I,I,O,O,I,I] -- 00T00TT00
def callB : Word := [I,I,O,I,O,I,O,O,I,I,O] -- 00T0T0TT00T
def finish : Word := [I,I,O,I,I,O,I,O,I,I,O,I,I,O,I,I,O,I,I,O,I,O,I,I,I,I,O,I,I,O,I,O,O,I,O,I,I] -- 00T00T0T00T00T00T00T0T0000T00T0TT0T00

def acc : Fin 4 → Word
  | 0 => [I,I,O,O,I,O,O,O,I,O] -- 1100100010
  | 1 => [I,O,O,O,O,I,O,O,O,I,O,O,O,I,O] -- 100001000100010
  | 2 => [I,I,I,I,O,O,O,O,I,O,O,O,I,O] -- 11110000100010
  | 3 => [O,O,O,O,I,O,O,O,I,O] -- 0000100010

def post : Fin 4 → Word
  | 0 => [I,O,O,O,O,I,O,I,O,O,O,O,O,O,I,O,O,O,I,O,O,O,I,O,I,O,O,I,O,I,O,O,I] -- 100001010000001000100010100101001
  | 1 => [I,O,O,I,O,I,O,O,O,O,I,O,O,O,I,O,O,O,I,O,I,O,I,I,O,I,O,I,I,O,O,I,O] -- 100101000010001000101011010110010
  | 2 => [I,O,O,O,O,O,O,I,O,I,O,O,I,O,O,O,I,O,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I] -- 100000010100100010100100010001011
  | 3 => [I,O,O,I,O,I,O,O,I,O,I,O,O,O,I,O,O,O,I,O,I,O,I,I,I,I,O,O,O,I,O,O,O] -- 100101001010001000101011110001000

def src : Bool → Row
  | false => [1]
  | true => [1,1,2]

def code : Bool → Word
  | false => da
  | true => db

def payload (ds : List Bool) := ds.flatMap src
def tape (ds : List Bool) := ds.flatMap code
def all (ds : List Bool) : Row := 0 :: 2 :: payload ds

theorem emit (b : Bool) (x : Word) :
    Reads (src b) (reader ++ x) (reader ++ (code b ++ x)) := by
  cases b with
  | false =>
    apply Reads.cons (.nil _)
    change Full [O] ((record 1 ++ reader) ++ x) ((header ++ reader ++ da) ++ x)
    exact local_run 100 (by decide +kernel) x
  | true =>
    have a : Reply (record 2 ++ (reader ++ x)) (temp ++ x) :=
      local_run (p := [O]) (x := record 2 ++ reader) (y := header ++ temp)
        100 (by decide +kernel) x
    have d : Reply (record 1 ++ (temp ++ x)) (mid ++ x) :=
      local_run (p := [O]) (x := record 1 ++ temp) (y := header ++ mid)
        100 (by decide +kernel) x
    apply Reads.cons (.cons (.cons (.nil _) a) d)
    change Full [O] ((record 1 ++ mid) ++ x) ((header ++ reader ++ db) ++ x)
    exact local_run 100 (by decide +kernel) x

theorem sequence (ds : List Bool) (x : Word) :
    Reads (payload ds) (reader ++ x) (reader ++ (tape ds ++ x)) := by
  induction ds with
  | nil => exact .nil _
  | cons b ds ih =>
    rw [tape,List.flatMap_cons,List.append_assoc]
    exact ih.cat (emit b _)

theorem changeover (ds : List Bool) (x : Word) :
    Reads (all ds) (reader ++ x) (switch ++ (I :: (tape ds ++ x))) := by
  let z := tape ds ++ x
  have a : Reply (record 2 ++ (reader ++ z)) (temp ++ z) :=
    local_run (p := [O]) (x := record 2 ++ reader) (y := header ++ temp)
      100 (by decide +kernel) z
  have d : Reply (record 0 ++ (temp ++ z)) (switch ++ (I :: z)) :=
    local_run (p := [O]) (x := record 0 ++ temp) (y := header ++ switch ++ [I])
      100 (by decide +kernel) z
  exact .cons (.cons (sequence ds x) a) d

theorem startQ : Replay.peel 600 [O] (record 2 ++ switch) = some (Q ++ finish) := by
  decide +kernel

theorem QAA : Replay.peel 120 Q (Qa ++ Qa) = some (Q ++ callA) := by
  decide +kernel

theorem QB : Replay.peel 120 Q Qb = some (Q ++ callB) := by
  decide +kernel

def jumpA : Fin 4 → Fin 4
  | 1 => 2
  | _ => 0
def jumpB : Fin 4 → Fin 4
  | 1 => 3
  | _ => 1

theorem testA : ∀ i, check callA (acc i) (acc (jumpA i)) = true := by decide +kernel
theorem testB : ∀ i, check callB (acc i) (acc (jumpB i)) = true := by decide +kernel
theorem finish_ok : ∀ i, check (finish ++ action 2) (acc i) (header ++ post 0) = true := by
  decide +kernel

theorem exitA : check Q (Qa ++ [I,O]) (acc 0) = true := by decide +kernel
theorem exitAB : check Q (Qa ++ Qb ++ [I]) (acc 0) = true := by decide +kernel

/-- Detect an odd maximal run of A, with B as the separator. -/
def oddRun : List Bool → Bool
  | [] => false
  | [false] => true
  | false :: false :: ds => oddRun ds
  | false :: true :: _ => true
  | true :: ds => oddRun ds

inductive Answer (w : Word) : Bool → Prop
  | success {i : Fin 4} : Heads Q w (acc i) → Answer w true
  | failed : (∀ y, ¬ Acts Q w y) → Answer w false

theorem readAA {u : Word} (e : Replay.peel 120 p x = some (p ++ w))
    (h : Heads p y z) (r : ∀ t, Heads w (z ++ t) u)
    (len : (Formula.stream w).length = x.length) : Heads p (x ++ y) u := by
  obtain ⟨t,a⟩ := h
  obtain ⟨s,v⟩ := r t
  refine ⟨s,Replay.peel_ok _ e (a.act.append v.act),?_⟩
  rw [v.length,a.length,len,List.length_append]
  omega

theorem Answer.more {b : Bool} {f : Fin 4 → Fin 4} (h : Answer y b)
    (e : Replay.peel 120 Q x = some (Q ++ w))
    (len : (Formula.stream w).length = x.length)
    (step : ∀ i, check w (acc i) (acc (f i)) = true) :
    Answer (x ++ y) b := by
  cases h with
  | @success i a => exact .success (readAA e a (checked (step i)) len)
  | failed a =>
    apply Answer.failed
    intro z t
    obtain ⟨_,u,_⟩ := (peel_back _ e t).parts
    exact a _ u

theorem runQ (ds : List Bool) :
    Answer (I :: (tape ds ++ [O])) (oddRun ds) := by
  match ds with
  | [] =>
    rw [oddRun]
    apply Answer.failed
    intro y h
    cases h with
    | call j _ =>
      have v : Run (chunk 0 [I,O]) .done := .done 0 (.last 1)
      cases (show H (chunk 0 [I,O]) _ from sound j) with
      | d u | a u => have := LongGap.unique u v; contradiction
  | [false] =>
    rw [oddRun]
    exact .success (checked exitA [])
  | false :: false :: ds =>
    rw [oddRun]
    exact (runQ ds).more QAA rfl testA
  | false :: true :: ds =>
    rw [oddRun]
    exact .success (checked exitAB (tape ds ++ [O]))
  | true :: ds =>
    rw [oddRun]
    exact (runQ ds).more QB rfl testB
termination_by ds.length

theorem exitQ {i : Fin 4} (a : Heads Q x (acc i)) :
    Heads [O] (record 2 ++ (record 2 ++ (switch ++ x))) (header ++ post 0) := by
  obtain ⟨z,h⟩ := a
  obtain ⟨t,g⟩ := checked (finish_ok i) z
  have v := h.act.append g.act
  rw [← List.append_assoc] at v
  obtain ⟨w,d,l⟩ := v.parts
  have q := Replay.peel_ok _ startQ d
  refine ⟨t,?_,?_⟩
  · have j := (one_iff _ _).mp q
    exact Replay.peel_ok _ (readRecord 2) (.call j l)
  · rw [g.length,h.length]
    simp only [List.length_append,show (record 2).length = 20 by rfl,
      show switch.length = 33 by rfl,show (Formula.stream Q).length = 5 by rfl,
      show (Formula.stream (finish ++ action 2)).length = 70 by rfl,
      show (Formula.stream [O]).length = 2 by rfl]
    omega

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Emit
