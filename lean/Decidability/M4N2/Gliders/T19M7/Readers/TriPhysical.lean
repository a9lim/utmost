import Decidability.M4N2.Gliders.T19M7.Readers.TriFlags
import Decidability.M4N2.Gliders.T19M7.Trits.TriBoundary

/-!
# The returned binary word and physical inputs on both machines

Matching the oldest bit leaves each newer bit in a new 36-bit encoding
in the result of P. The order is the original order of execution.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Register.Trace

open Utmost W Result Joint Suffix Engine Engine.State Mode Boundary

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {x : W} {w s : Word}

theorem init (d : Bool) (m : Mode) :
    To (go (exit e),header d m) (frame (data d m e),[]) := by
  cases d <;> cases m <;> exact calcTo 40 rfl

theorem write (d : Bool) : To (frame x,writer d) (frame (letter d x),[]) := by
  cases d
  · exact calcTo 52 rfl
  · exact calcTo 36 rfl

theorem scan (d : Bool) : To (probe e (letter d x),[]) (probe e x,code d) := by
  cases d
  · exact calcTo 448 rfl
  · exact calcTo 371 rfl

theorem write_row (ds : List Bool) :
    To (frame x,emit ds) (frame (store ds x),[]) := by
  induction ds generalizing x with
  | nil => exact fun _ _ h => h
  | cons d _ ih => exact To.join (write d) ih

theorem scan_row (ds : List Bool) :
    To (probe e (store ds x),[]) (probe e x,echoes ds) := by
  induction ds generalizing x with
  | nil => exact fun _ _ h => h
  | cons d ds ih => exact (ih (x := letter d x)).chain ((scan d).append (echoes ds))

theorem inspect : To (frame x,putB ++ readB) (probe e x,pass ++ finishB) :=
  calcTo 309 rfl

theorem peel (d : Bool) (m : Mode) (a : Bool) (ds : List Bool) :
    To (go (exit e),script d m a ds)
      (probe e (data d m e),code a ++ (echoes ds ++ suffixB)) := by
  have g := To.join (init d m) (To.join (write_row (a :: ds)) inspect)
  have f := g.chain ((scan_row (a :: ds)).append (pass ++ finishB))
  have u := f.append [I]
  change To (go (exit e),script d m a ds)
    (probe e (data d m e),((code a ++ echoes ds) ++ (pass ++ finishB)) ++ [I]) at u
  simpa only [suffixB,List.append_assoc] using u

def token : Bool → Mode → Word
 | false, accept => [O,O,I,O,O,O,I,O,O,O,O,O,I,O,I,I,I,I,O,O,O,O,I,O,O,O,I,O,O,O,I,O,I,O,O,I,O,O,O,I,O,I,I,I,I,O,O,I,O,I,I,O,O,I,O,I,O,O,O,I,O,I,O,I,I,O,I,I,O,I,I,I,I,O,I,O]
 | false, cycle => [O,O,I,O,O,O,I,O,O,O,I,O,O,O,O,O,I,O,I,I,O,O,O,O,I,O,O,O,I,O,O,O,I,O,I,O,O,I,O,O,O,I,O,I,I,I,I,O,O,I,O,I,I,O,O,I,O,I,O,O,O,I,O,I,O,I,I,O,I,I,O,I,I,I,I,O,I,O]
 | false, returnD => [I,O,I,O,I,O,O,O,I,O,O,O,I,O,O,O,O,O,I,O,O,O,O,O,I,O,O,O,I,O,O,O,I,O,I,O,O,I,O,O,O,I,O,I,I,I,I,O,O,I,O,I,I,O,O,I,O,I,O,O,O,I,O,I,O,I,I,O,I,I,O,I,I,I,I,O,I,O]
 | true, accept => [I,O,I,O,O,O,I,O,O,O,I,O,O,O,O,O,O,O,I,O,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,O,I,O,I,O,O,O,O,O,O,O,O,O,O,O,O,O,I,O,I,I,O,O,I,O,O,O,I,O,I,I,I,I,O,I,I,I,I,O,I,O]
 | true, cycle => [O,O,I,O,O,O,I,O,O,O,O,O,I,O,I,O,O,O,O,O,O,O,I,O,O,O,I,O,O,O,I,O,O,O,I,O,I,O,I,O,I,O,O,O,O,O,O,O,O,O,O,O,O,O,I,O,I,I,O,O,I,O,O,O,I,O,I,I,I,I,O,I,I,I,I,O,I,O]
 | true, returnD => [O,O,I,O,I,O,I,I,O,O,O,I,O,O,O,I,O,I,O,I,I,O,I,O,O,O,I,O,O,O,I,O,I,O,I,O,I,O,O,O,O,O,O,O,O,O,O,O,O,O,I,O,I,I,O,O,I,O,O,O,I,O,I,I,I,I,O,I,I,I,I,O,I,O]

def count : Bool → Mode → Nat
 | false, accept => 2
 | false, cycle => 1
 | false, returnD => 1
 | true, accept => 2
 | true, cycle => 1
 | true, returnD => 3

theorem matched (d : Bool) (m : Mode) :
    To (probe e (data d m e), code d) (callT e,token d m) := by
  cases d <;> cases m
  · exact calcTo 662 rfl
  · exact calcTo 608 rfl
  · exact calcTo 553 rfl
  · exact calcTo 658 rfl
  · exact calcTo 564 rfl
  · exact calcTo 701 rfl

def output (d : Bool) (m : Mode) (ds : List Bool) :=
  put I (2 * count d m) (O :: O :: (token d m ++ (echoes ds ++ suffixB)))

theorem exact_p (d : Bool) (m : Mode) (ds : List Bool) :
    Space.probe (script d m d ds) 0 = some (output d m ds) := by
  have p := (peel d m d ds).chain ((matched d m).append (echoes ds ++ suffixB))
  have g := Boundary.result p
  have h : (echoes ds).length = 36 * ds.length := by
    clear g p
    induction ds with
    | nil => rfl
    | cons j ds ih =>
      rw [echoes,List.length_append,(lengths j).2,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
  have t : (token d m).length + 2 * count d m = 80 := by cases d <;> cases m <;> rfl
  have a : (script d m d ds).length - (token d m ++ (echoes ds ++ suffixB)).length =
      2 * count d m := by
    rw [size,List.length_append,List.length_append,h,show suffixB.length = 28 by rfl]
    omega
  rw [a] at g
  exact g

theorem call (d : Bool) (m : Mode) (ds : List Bool) (t : Word) :
    J (script d m d ds ++ t) (some (output d m ds ++ t)) := by
  have h := exact_p d m ds
  rw [Space.probe,put,List.append_nil] at h
  exact Control.prefix_ok _ h t

def tape (w : Word) : Tape 2 := ⟨[O,I,I,I],I,chunk 0 w⟩

theorem machine (d : Bool) (m : Mode) (a : Bool) (ds : List Bool) :
    HaltsFrom Live.T19Machine 0 (tape (script d m a ds)) ↔ a = d := by
  rw [Live.machine_eq]
  constructor
  · intro h
    exact (onT19 d m a ds).mp
      (Live.pair (Live.necessary ((Live.halts_iff (oneA .t19 _ _)).mp h)))
  · intro h
    subst a
    have g := call d m ds []
    rw [List.append_nil,List.append_nil] at g
    apply (Formula.device (Power.sound g) [I,I,I]).halts_of
    unfold output
    exact Live.even_halts (.zero _) (count d m + 1)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Register.Trace
