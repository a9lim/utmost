import Decidability.M4N2.Gliders.T19M7.Readers.TriRecycle

/-! # Exact restart words on arbitrary payload, additional fuel and suffix -/
namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Register.Recycle

open Utmost Result Joint Suffix Engine Engine.State Boundary Stage

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {x : W} {j : Stage} {s : Word} {n : Nat}

def row (j : Stage) : List Bool → Word
 | [] => []
 | i :: is => record j i ++ row j is

def stack (j : Stage) : List Bool → W → W
 | [], x => x
 | i :: is, x => stack j is (block j i x)

theorem row_length (j : Stage) (ds : List Bool) :
    (row j ds).length = 114 * ds.length := by
  induction ds with
  | nil => rfl
  | cons i ds ih =>
    rw [row,List.length_append,ih,lengths,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem fuel_length (n : Nat) : (fuel n).length = 9*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fuel,List.length_append,ih,Nat.mul_succ,Nat.add_comm]
    rfl

theorem row_inj (j : Stage) (ds es : List Bool) (eq : row j ds = row j es) : ds = es := by
  have l := congrArg List.length eq
  rw [row_length,row_length] at l
  induction ds generalizing es with
  | nil =>
    cases es with
    | nil => rfl
    | cons => simp only [List.length_cons,List.length_nil] at l; omega
  | cons a ds ih =>
    cases es with
    | nil => simp only [List.length_cons,List.length_nil] at l; omega
    | cons b es =>
      have u := List.append_inj_left (s₁ := record j a) (s₂ := record j b) eq
        ((lengths j a).trans (lengths j b).symm)
      have v : a = b := by
        cases a <;> cases b <;> first | rfl | exact absurd u (separate j) | exact absurd u (Ne.symm (separate j))
      cases v
      rw [row,row,List.append_cancel_left_eq] at eq
      simp only [List.length_cons] at l
      rw [ih es eq (by omega)]

theorem write_row (h : j ≠ d) (ds : List Bool) :
    To (frame x,row j ds) (frame (stack j ds x),[]) := by
  induction ds generalizing x with
  | nil => exact fun _ _ g => g
  | cons i _ ih => exact To.join (write h i) ih

theorem scan_row (h : j ≠ d) (ds : List Bool) :
    To (probe W.e (stack j ds x),[]) (probe W.e x,row (advance j) ds) := by
  induction ds generalizing x with
  | nil => exact fun _ _ g => g
  | cons i ds ih =>
    exact (ih (x := block j i x)).chain
      ((scan h i).append (row (advance j) ds))

theorem refill (n : Nat) :
    To (frame x,fuel (n+7) ++ reader) (probe W.e x,fuel n ++ reader ++ logBits) := by
  induction n generalizing x with
  | zero => exact reproduce
  | succ n ih =>
    have w : To (frame x,pass) (frame (copy x),[]) := calcTo 19 rfl
    have q : To (probe W.e (copy x),[]) (probe W.e x,pass) := calcTo 112 rfl
    have g := To.join w ((ih (x := copy x)).chain (q.append (fuel n ++ reader ++ logBits)))
    change To (frame x,(pass ++ fuel (n+7)) ++ reader)
      (probe W.e x,(pass ++ fuel n) ++ reader ++ logBits)
    simpa only [List.append_assoc] using g

def program (j : Stage) (ds : List Bool) (n : Nat) (s : Word) :=
  head j ++ (row j ds ++ (fuel n ++ (reader ++ s)))

def sectionBits (j : Stage) (ds : List Bool) (n : Nat) (s : Word) :=
  row j ds ++ (fuel n ++ (reader ++ s))

theorem sectionTo (h : j ≠ d) (ds : List Bool) (n : Nat) (s : Word) :
    To (frame x,sectionBits j ds (n+7) s)
      (probe W.e x,sectionBits (advance j) ds n (logBits ++ s)) := by
  have p := To.join (write_row (x := x) h ds) (refill n)
  have g := (p.chain ((scan_row h ds).append (fuel n ++ reader ++ logBits))).append s
  simpa only [sectionBits,List.append_assoc] using g

theorem sectionLength (j : Stage) (ds : List Bool) (n : Nat) (s : Word) :
    (sectionBits j ds n s).length = 114 * ds.length + 9 * n + 41 + s.length := by
  simp only [sectionBits,List.length_append,row_length,fuel_length,
    show reader.length = 41 by rfl]
  omega

theorem transform (h : j ≠ d) (ds : List Bool) (n : Nat) (s : Word) :
    To (go (exit W.e),program j ds (n+7) s)
      (callT W.e,outcome j ++ (row (advance j) ds ++ (fuel n ++ (reader ++ (logBits ++ s))))) := by
  exact (To.join (start h) (sectionTo h ds n s)).chain
    ((bottom h).append (sectionBits (advance j) ds n (logBits ++ s)))

theorem restart (h : j ≠ d) (ds : List Bool) (n : Nat) (s : Word) :
    Space.probe (program j ds (n+7) s) 0 =
      some (I :: program (advance j) ds n (logBits ++ s)) := by
  let z := row (advance j) ds ++ (fuel n ++ (reader ++ (logBits ++ s)))
  have g := Boundary.result (transform h ds n s)
  have f : (program j ds (n+7) s).length - (outcome j ++ z).length = cost j := by
    have := (cost_eq h).2
    have u : reader.length = 41 := rfl
    have v : logBits.length = 59 := rfl
    simp only [program,z,List.length_append,row_length,fuel_length]
    omega
  rw [g, f]
  change some (put I (cost j) ((O :: O :: outcome j) ++ z)) =
    some ((I :: head (advance j)) ++ z)
  rw [← Control.put_append,(cost_eq h).1]

def atA (ds : List Bool) (n : Nat) (s : Word) := program a ds (n+21) s
def atB (ds : List Bool) (n : Nat) (s : Word) := program b ds (n+14) (logBits ++ s)
def atC (ds : List Bool) (n : Nat) (s : Word) := program c ds (n+7) (logBits ++ (logBits ++ s))
def atD (ds : List Bool) (n : Nat) (s : Word) :=
  program d ds n (logBits ++ (logBits ++ (logBits ++ s)))

theorem end_site (ds : List Bool) (n : Nat) (s : Word) :
    ∃ z, Space.probe (atD ds n s) 0 = some (O :: z) := by
  let t := (atD ds n s).tail
  have g : Space.probe (O :: t) 0 = some (O :: O :: I :: t) :=
    Sister.local_call (w := [O]) (n := 2) (y := [O,O,I]) (by decide +kernel) t
  exact ⟨O :: I :: t,g⟩

theorem three (ds : List Bool) (n : Nat) (s : Word) :
    Space.probe (atA ds n s) 0 = some (I :: atB ds n s) ∧
    Space.probe (atB ds n s) 0 = some (I :: atC ds n s) ∧
    Space.probe (atC ds n s) 0 = some (I :: atD ds n s) ∧
    ∃ z, Space.probe (atD ds n s) 0 = some (O :: z) :=
  ⟨restart (j := a) (by intro e; contradiction) ds (n+14) s,
   restart (j := b) (by intro e; contradiction) ds (n+7) _,
   restart (j := c) (by intro e; contradiction) ds n _,end_site ds n s⟩

theorem physical (ds : List Bool) (n : Nat) (s : Word) :
    HaltsFrom Sister.M 0 (Sister.input (atA ds n s)) := by
  obtain ⟨h,g,r,_,f⟩ := three ds n s
  exact (Sister.physical _).mpr (.again h (.again g (.again r (.halt f))))

theorem tape (ds : List Bool) (n : Nat) (s : Word) :
    Reaches Sister.M (.running 0 (Sister.input (atA ds n s))) (Sister.site (atB ds n s)) ∧
    Reaches Sister.M (Sister.site (atB ds n s)) (Sister.site (atC ds n s)) ∧
    Reaches Sister.M (Sister.site (atC ds n s)) (Sister.site (atD ds n s)) ∧
    Halts Sister.M (Sister.site (atD ds n s)) := by
  rw [Sister.machine_eq]
  obtain ⟨h,g,r,_,f⟩ := three ds n s
  exact ⟨(Sister.begin _).trans (Sister.motion h),Sister.motion g,Sister.motion r,Sister.halt f⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Register.Recycle
