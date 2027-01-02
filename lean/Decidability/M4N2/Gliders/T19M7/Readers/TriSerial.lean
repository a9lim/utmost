import Decidability.M4N2.Gliders.T19M7.Shared.T19Sister

/-!
# A self-reproducing three-bit reader

At each internal pass the rightmost record becomes an instruction.
Each V before the row supplies one extra pass and two new records.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Serial

open Utmost Control Row

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def V : Word := [I,O,O,O,O,O,O,I,O,I,O,O,O,O,O,O,I,O,O,I,I,I,O,I]
def R : Word := [I,I,O]
def K : Word := [O,O,I,I,O,I,O,O,I,I,I,O,O,O,I,I]

def index : Bool → Fin 3
  | false => 2
  | true => 1

def G (b : Bool) := record (index b)
def D : Bool → Word
  | false => [I,O,O,I]
  | true => [I,I,I,O,O,I]

def row (ds : List Bool) := ds.flatMap G
def output (ds : List Bool) := ds.flatMap D
def copies (w : Word) : Nat → Word
  | 0 => []
  | n+1 => w ++ copies w n

variable {x y z : Word}

theorem one (b : Bool) (x : Word) :
    Acts [O] (G b ++ (R ++ x)) (header ++ (R ++ (D b ++ x))) := by
  rw [← List.append_assoc,← List.append_assoc R,← List.append_assoc header]
  exact run_ok (n := 64) ((by decide +kernel : ∀ i : Bool,
    runPrefix 64 [O] (G i ++ R) = some (header ++ (R ++ D i))) b) x

theorem keep (ds : List Bool) (a : Acts [O] x (header ++ y)) :
    Acts [O] (row ds ++ x) (header ++ (row ds ++ y)) := by
  induction ds with
  | nil => exact a
  | cons b ds ih =>
    rw [show row (b :: ds) = G b ++ row ds by rfl,List.append_assoc,List.append_assoc]
    exact Replay.peel_ok 100 (readRecord (index b)) (ih.append (store _ _))

theorem openV : Replay.peel 100 [O] V = some (O :: K) := by decide +kernel

theorem openK :
    Replay.peel 200 K header = some (O :: (action 2 ++ action 2)) := by
  decide +kernel

theorem openG :
    Replay.peel 200 [O] (G false ++ G false) = some (O :: (action 2 ++ action 2)) := by
  decide +kernel

theorem renew (a : Acts [O] x (header ++ y))
    (h : Acts [O] (G false ++ (G false ++ y)) z) :
    Acts [O] (V ++ x) z := by
  rw [← List.append_assoc] at h
  exact Replay.peel_ok 100 openV
    (a.append (Replay.peel_ok 200 openK (peel_back 200 openG h)))

abbrev zeros (n : Nat) := copies (G false) n
abbrev fuel (n : Nat) := copies V n

theorem keep_zeros (n : Nat) (a : Acts [O] x (header ++ y)) :
    Acts [O] (zeros n ++ x) (header ++ (zeros n ++ y)) := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [zeros,copies,List.append_assoc,List.append_assoc]
    exact Replay.peel_ok 100 (readRecord 2) (ih.append (store 2 _))

theorem start (p : List Bool) (b : Bool) (x : Word) :
    Acts [O] (row (p ++ [b]) ++ (R ++ x))
      (header ++ (row p ++ (R ++ (D b ++ x)))) := by
  rw [row,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc]
  exact keep p (one b x)

/-- Read exactly the rightmost n+1 records, preserving their order. -/
theorem serial (p ds : List Bool) (b : Bool) (x : Word) :
    Acts [O] (fuel ds.length ++ (row (p ++ ds ++ [b]) ++ (R ++ x)))
      (header ++ (zeros (2*ds.length) ++ (row p ++ (R ++ (output (ds ++ [b]) ++ x))))) := by
  induction ds generalizing p with
  | nil =>
    rw [List.append_nil,show output ([] ++ [b]) = D b by simp [output]]
    exact start p b x
  | cons d ds ih =>
    have a := ih (p ++ [d])
    rw [List.append_assoc p,List.singleton_append] at a
    rw [show row (p ++ [d]) = row p ++ G d by
      simp only [row,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil],
      List.append_assoc (row p)] at a
    rw [List.length_cons,fuel,copies,List.append_assoc,Nat.mul_succ,
      show output (d :: ds ++ [b]) = D d ++ output (ds ++ [b]) by rfl,
      List.append_assoc (D d)]
    apply renew a
    exact keep_zeros 2 (keep_zeros (2*ds.length) (keep p (one d _)))

theorem shift (w : Word) (n : Nat) : copies w (n+1) = copies w n ++ w := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    change w ++ copies w (n+1) = (w ++ copies w n) ++ w
    rw [ih,List.append_assoc]

theorem next (n : Nat) (a : Acts [O] x (header ++ (zeros n ++ (R ++ y)))) :
    Acts [O] (V ++ x) (header ++ (zeros (n+1) ++ (R ++ (D false ++ y)))) := by
  apply renew a
  have t := keep_zeros (n+1) (one false y)
  rw [← List.append_assoc (zeros _),zeros,← shift,copies,copies,List.append_assoc,
    List.append_assoc] at t
  exact t

/-- After draining the initial row, the same reader emits additional zero commands. -/
theorem extra (ds : List Bool) (b : Bool) (n : Nat) (x : Word) :
    Acts [O] (fuel (ds.length+n) ++ (row (ds ++ [b]) ++ (R ++ x)))
      (header ++ (zeros (2*ds.length+n) ++
        (R ++ (copies (D false) n ++ (output (ds ++ [b]) ++ x))))) := by
  induction n with
  | zero => exact serial [] ds b x
  | succ n ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc,fuel,copies,List.append_assoc,
      copies.eq_2 (D false),List.append_assoc (D false)]
    exact next _ ih

theorem copies_length (w : Word) (n : Nat) : (copies w n).length = w.length * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem lengths (ds : List Bool) : (row ds).length = (output ds).length + 16 * ds.length := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
    rw [show row (b::ds) = G b ++ row ds by rfl,show output (b::ds) = D b ++ output ds by rfl,
      List.length_append,List.length_append,ih,List.length_cons]
    have h : (G b).length = (D b).length + 16 := by cases b <;> rfl
    omega

theorem measured (a : Acts [O] x y) (e : y.length = x.length+2) :
    Space.probe x 0 = some y := by
  cases a with
  | call j t =>
    cases t
    have q := Space.padded (i := 0) j e (Nat.le_refl 0)
    rw [Nat.sub_self,put,List.append_nil] at q
    exact q

/-- The scan uses no blank cells at the right boundary. -/
theorem scan (p ds : List Bool) (b : Bool) (x : Word) :
    Space.probe (fuel ds.length ++ (row (p ++ ds ++ [b]) ++ (R ++ x))) 0 =
      some (header ++ (zeros (2*ds.length) ++ (row p ++ (R ++ (output (ds ++ [b]) ++ x))))) := by
  apply measured (serial p ds b x)
  rw [List.append_assoc p ds,show row (p ++ (ds ++ [b])) = row p ++ row (ds ++ [b]) from List.flatMap_append]
  simp only [List.length_append,zeros,fuel,copies_length,lengths,List.length_cons,List.length_nil,
    show header.length = 18 by rfl,show V.length = 24 by rfl,show (G false).length = 20 by rfl]
  omega

theorem overrun (ds : List Bool) (b : Bool) (n : Nat) (x : Word) :
    Space.probe (fuel (ds.length+n) ++ (row (ds ++ [b]) ++ (R ++ x))) 0 =
      some (header ++ (zeros (2*ds.length+n) ++
        (R ++ (copies (D false) n ++ (output (ds ++ [b]) ++ x))))) := by
  apply measured (extra ds b n x)
  simp only [List.length_append,zeros,fuel,copies_length,lengths,List.length_cons,List.length_nil,
    show header.length = 18 by rfl,show V.length = 24 by rfl,show (G false).length = 20 by rfl,
    show (D false).length = 4 by rfl]
  omega

def first : Word := [I,I,I,O,O,O,O,I,O,O,O,I,O,O,O,I,O]
def second : Word := [I,I,O,O,O,O,I,O,O,O,I,O,O,O,I,O,I,I]

theorem m7 (a : Space.probe x 0 = some (header ++ y)) :
    Reaches Sister.M (.running 0 (Sister.input x)) (Sister.site (first ++ y)) ∧
    Reaches Sister.M (Sister.site (first ++ y)) (Sister.site (second ++ y)) ∧
    HaltsFrom Sister.M 0 (Sister.input x) := by
  have t : Space.probe (first ++ y) 0 = some (I :: (second ++ y)) :=
    Sister.local_call (w := first) (n := 32) (y := I :: second) (by decide +kernel) y
  have h : Space.probe (second ++ y) 0 = some (O :: ([O,O,O,I,O,O,O,I,O,O,O,I,O,O,O,I,O,I,I] ++ y)) :=
    Sister.local_call (w := second) (n := 32)
      (y := [O,O,O,O,I,O,O,O,I,O,O,O,I,O,O,O,I,O,I,I]) (by decide +kernel) y
  change Space.probe x 0 = some (I :: (first ++ y)) at a
  refine ⟨?_,?_,(Sister.physical _).mpr (.again a (.again t (.halt h)))⟩
  · rw [Sister.machine_eq]
    exact (Sister.begin x).trans (Sister.motion a)
  · rw [Sister.machine_eq]
    exact Sister.motion t

theorem t19 (a : Space.probe x 0 = some (header ++ y)) :
    HaltsFrom Live.T19Machine 0 ⟨[O,I,I,I],I,chunk 0 x⟩ := by
  rw [Live.machine_eq]
  rw [Space.probe,put,List.append_nil] at a
  have h := prefix_ok _ a []
  rw [List.append_nil,List.append_nil] at h
  have u : Acts [O] x (header ++ y) := .call h (.nil _)
  exact (Formula.placement u [I,I,I]).halts_of
    (Live.even_halts (.zero ([O,O,O,I,O,O,O,I,O,O,O,I,O] ++ y)) 3)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Serial
