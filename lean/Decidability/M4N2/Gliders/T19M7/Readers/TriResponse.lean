import Decidability.M4N2.Gliders.T19M7.Readers.TriPhysical
import Decidability.M4N2.Gliders.T19M7.Readers.TriBudget

/-! # Exact M7 restart behavior of the six settings -/
namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Register.Trace

open Utmost W Result Joint Suffix Engine Engine.State Mode

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

def driftIndex (d : Bool) := if d then 2 else 1

theorem drift (d : Bool) (ds : List Bool) :
    ∃ x, Reaches Sister.M (.running 0 (Sister.input (script d cycle d ds)))
      (CDScan.wall (M7.key (driftIndex d) x)) := by
  rw [Sister.machine_eq]
  have h := exact_p d cycle ds
  let s := (output d cycle ds).tail
  have p : Space.probe (script d cycle d ds) 0 = some (I :: s) := by
    rw [h]; cases d <;> rfl
  have k : Sister.frame s = M7.key (driftIndex d) ((Sister.frame s).drop
      (if d then 18 else 16)) := by
    cases d <;> rfl
  refine ⟨(Sister.frame s).drop (if d then 18 else 16),(Sister.begin _).trans ?_⟩
  rw [← k]
  exact Sister.motion p

theorem miss (d : Bool) (m : Mode) (ds : List Bool) :
    Budget.Sweeps (script d m (!d) ds) 0 := by
  apply Budget.Sweeps.out
  cases h : Space.probe (script d m (!d) ds) 0 with
  | none => rfl
  | some z =>
    obtain ⟨y,_,g,_⟩ := (Space.calibrated _ _ _).mp h
    have := (onT19 d m (!d) ds).mp ⟨_,g⟩
    cases d <;> contradiction

def restarts (d : Bool) := if d then 1 else 4

theorem after (d : Bool) :
    ∃ x, Same (i e) (probe (i e) (data d returnD (i e)),code d) (go (exit (i x)),[]) ∧
      width x = 79 + restarts d := by
  cases d
  · exact ⟨tr [1,0,2,0,2,1,0,1,0,1,0,1,2,2,0,1,0,2,0,0,2,0,1,0,0,2,0,1,0,0,1,2,1,1,0,2,1] e,
      calculate 909 rfl,rfl⟩
  · exact ⟨tr [1,0,1,0,1,2,1,0,1,0,1,0,0,1,0,0,1,2,0,0,0,1,2,1,2,0,0,2,0,1,1,0,0,1,2,1,1] e,
      calculate 931 rfl,rfl⟩

theorem expand_width (n : Nat) (x : W) :
    width (expand n x) = width x + 36 * n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [expand,ih,Nat.mul_succ]
    have h : width (embellish x) = width x+36 := rfl
    omega

theorem leave (d : Bool) (ds : List Bool) :
    Budget.Sweeps (script d returnD d ds) (restarts d) := by
  obtain ⟨x,g,h⟩ := after d
  have p := Register.peel (b := i e) d returnD d ds
  have q := (p.chain (g.append (echoes ds ++ suffixB))).chain
    (Register.join (u := suffixB) (w := echoes ds) (erase_row (x := x) ds) close)
  apply Budget.exact q.finish (by simp)
  have f : O ∈ script d returnD d ds := by
    unfold script
    simp only [List.mem_append]
    left; left; cases d <;> decide
  rw [Budget.initialScore,if_pos f,size]
  change width (expand ds.length x) + 31 = _
  rw [expand_width]
  omega

def gate : Bool → Word
 | false => [I,I,I,O,O,O,O,I,O,O,O,I,O,O,O,O,O,I,O]
 | true => [I,I,I,O,O,I,O,I,O,O,O,I,O,O]

def second : Bool → Word
 | false => [I,I,I,O,O,O,O,I,O,O,O,I,O,O,O,O,O,I,O,I,I]
 | true => [I,I,I,O,O,O,O,I,O,O,O,I,O,I,O,I]

theorem opening (d : Bool) (ds : List Bool) :
    ∃ r, Space.probe (script d accept d ds) 0 = some (I :: (gate d ++ r)) := by
  refine ⟨(output d accept ds).drop ((gate d).length + 1),?_⟩
  rw [exact_p]
  cases d <;> rfl

theorem two (d : Bool) (ds : List Bool) :
    ∃ u v w, Space.probe (script d accept d ds) 0 = some (I :: u) ∧
      Space.probe u 0 = some (I :: v) ∧ Space.probe v 0 = some (O :: w) := by
  obtain ⟨r,h⟩ := opening d ds
  have g : Control.prefixJ 24 (gate d) = some (second d) := by cases d <;> decide +kernel
  have f := Sister.local_call g r
  let z := (second d).drop 4 ++ r
  have p : Space.probe (gate d ++ r) 0 = some (I :: I :: I :: O :: z) := by
    rw [f]; cases d <;> rfl
  refine ⟨_,_,O :: O :: O :: I :: z,h,p,?_⟩
  exact Sister.local_call (w := [I,I,O]) (y := [O,O,O,O,I]) (n := 2) (by decide +kernel) z

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Register.Trace
