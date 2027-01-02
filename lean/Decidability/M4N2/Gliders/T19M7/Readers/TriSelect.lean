import Decidability.M4N2.Gliders.T19M7.Readers.TriRecycleRow

/-!
# A conditional third pass

The same reader and binary records as TriRecycle implement a branch.
The first pass relays every bit. The second uses the oldest bit to
decide whether the newer records make one more pass. The two paths
end at a halt and at the known infinite drift.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Register.Recycle.Select

open Utmost Result Joint Suffix Engine Engine.State Boundary Stage

set_option maxRecDepth 16384
set_option maxHeartbeats 4400000

def first : Word := [I,O,O,O,O,O,I,I,I,I,O,O,O,O,I,I,O,I,I,O,O,I,I,O,O,O,O,I,I,I,I,O,I,I,O,O,I,I,O,I]
def second : Word := [I,I,I,I,I,O,O,O,O,I,O,I,O,I,I,O,O,O,I,O,O,O,I,O,I,O,I,I,O,I,O,O,O,I,O,I,O,O,I,O,O,O,I,O,I]
def token : Word := [O,O,I,O,I,O,I,I,O,O,O,I,O,O,O,I,O,I,O,I,I,O,I,O,O,O,I,O,I,O,O,I,O,O,O,I,O,I]
def stopBits : Word := [O,O,I,O,I,O,O,O,I,O,I,O,I,O,O,I,O,O,O,O,O,I,O,O,O,I,O,O,O,I,O,I,I,O,I,O,O,O,O,I,O,O,O,I,O,I,O,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,O,O,I,O,I,I,O,I,I,O,I,O,I,I,I,O,I,I,I,I,O,I,O,I,O,I,I,I,I,O,I,O,I,O,I,I,I,I,O,I,O,I,O,I,I,I,I,O,I,O,I,O,I,I,I,I,I,I,O,I,O,I,I,O,I,I,I,I,O,I,O,I,O,I,I,I,I,O,I,O,I,O,I,I,I,I,O,I,O,I,O,I,I,I,I,O,I,O]
def driftBits : Word := [O,O,I,O,O,O,I,O,O,O,I,O,I,O,I,I,O,I,O,I,I,I,O,I,O,I,O,O,O,I,O,O,O,I,O,I,I,I,O,I,O,I,O,O,O,I,O,I,I,I,O,O,I,O,I,O,I,I,I,O,I,O,O,O,I,O,O,O,I,O,I,O,I,O,O,I,O,I,O,I,O,I,O,O,O,I,O,O,O,I,O,I,O,I,I,O,I,O,I,O,O,I,O,I,O,O,I,O,O,O,I,O,I,I,I,O,I,O,I,O,I,O,I,O,O,I,O,I,O,I,I,O,O,O,I,O,O,O,I,O,O,O,I,O,I,O,I,I,O,I,O,I,I,O,I,I,I,O,I,I,I,I,O,I,O]
def root : W := tr [1,1,0,0,1,0,2,1,0,0,1,2,0,0] W.e
def choice : W := tr [0,0,2,0,1,0,0,2,0,1,1,0,0,1,2,1] W.e
def again : W := tr [0,1,0,2,0,1,0,2,0,1,0,2,0,1,0,1,0,2,1,0,1,2,2,0,2,0,1,0,2,0,1,0,2,0,1,0,2,0,2,0,0,0,2,1,0,1,0,2,0,0,1,0,2,2,2,0,1,0,2,1,1,2,0,0,1,2,1] W.e

theorem init : To (go (exit W.e),first) (frame root,[]) := calcTo 40 rfl
theorem init2 : To (go (exit W.e),second) (frame choice,[]) := calcTo 74 rfl
theorem relay : To (probe W.e root,[]) (callT W.e,token) := calcTo 205 rfl
theorem stop : To (probe W.e choice,record c false) (callT W.e,stopBits) := calcTo 1248 rfl
theorem rescan : To (probe W.e choice,record c true) (frame again,[]) := calcTo 527 rfl
theorem drift : To (probe W.e again,[]) (callT W.e,driftBits) := calcTo 1900 rfl

def input (bit : Bool) (ds : List Bool) (n : Nat) (s : Word) :=
  first ++ sectionBits a (bit :: ds) (n+21) s

def next (bit : Bool) (ds : List Bool) (n : Nat) (s : Word) :=
  second ++ sectionBits b (bit :: ds) (n+14) (logBits ++ s)

def output (bit : Bool) (ds : List Bool) (n : Nat) (s : Word) :=
  if bit then I :: O :: O :: (driftBits ++ sectionBits d ds n (logBits ++ (logBits ++ (logBits ++ s))))
  else O :: O :: (stopBits ++ sectionBits c ds (n+7) (logBits ++ (logBits ++ s)))

variable (bit : Bool) (ds : List Bool) (n : Nat) (s : Word)

theorem one : Space.probe (input bit ds n s) 0 = some (I :: next bit ds n s) := by
  let z := sectionBits b (bit :: ds) (n+14) (logBits ++ s)
  have g : To (go (exit W.e),input bit ds n s) (callT W.e,token ++ z) :=
    (To.join init (sectionTo (j := a) (by intro h; contradiction) _ (n+14) _)).chain
      (relay.append z)
  have k : (input bit ds n s).length - (token ++ z).length = 6 := by
    simp only [input,z,List.length_append,sectionLength,show first.length = 40 by rfl,
      show token.length = 38 by rfl,show logBits.length = 59 by rfl]
    omega
  rw [Boundary.result g,k]
  rfl

theorem two : Space.probe (next bit ds n s) 0 = some (I :: output bit ds n s) := by
  let z := sectionBits c ds (n+7) (logBits ++ (logBits ++ s))
  have g : To (go (exit W.e),next bit ds n s) (probe W.e choice,record c bit ++ z) := by
    have q := To.join init2
      (sectionTo (j := b) (by intro h; contradiction) (bit :: ds) (n+7) (logBits ++ s))
    simpa only [advance,z,next,sectionBits,row,List.append_assoc] using q
  cases bit
  · have f := Boundary.result (g.chain (stop.append z))
    have k : (next false ds n s).length - (stopBits ++ z).length = 1 := by
      simp only [next,z,List.length_append,sectionLength,List.length_cons,
        show second.length = 45 by rfl,show stopBits.length = 162 by rfl,
        show logBits.length = 59 by rfl]
      omega
    rw [f,k]
    rfl
  · let r := sectionBits d ds n (logBits ++ (logBits ++ (logBits ++ s)))
    have p : To (frame again,z) (probe W.e again,r) :=
      sectionTo (j := c) (by intro h; contradiction) ds n _
    have f := Boundary.result (g.chain ((To.join rescan p).chain (drift.append r)))
    have k : (next true ds n s).length - (driftBits ++ r).length = 2 := by
      simp only [next,r,List.length_append,sectionLength,List.length_cons,
        show second.length = 45 by rfl,show driftBits.length = 165 by rfl,
        show logBits.length = 59 by rfl]
      omega
    rw [f,k]
    rfl

theorem reach :
    Reaches Sister.machine (.running 0 (Sister.input (input bit ds n s)))
      (Sister.site (output bit ds n s)) :=
  ((Sister.begin _).trans (Sister.motion (one bit ds n s))).trans
    (Sister.motion (two bit ds n s))

theorem drift_key :
    Sister.frame (output true ds n s) =
      M7.key 1 ((Sister.frame (output true ds n s)).drop 16) := rfl

theorem halt_iff : HaltsFrom Sister.M 0 (Sister.input (input bit ds n s)) ↔ bit = false := by
  rw [Sister.machine_eq]
  change Halts Sister.machine (.running 0 (Sister.input (input bit ds n s))) ↔ _
  cases bit
  · refine ⟨fun _ => rfl,fun _ => ?_⟩
    exact (reach false ds n s).halts_of (Sister.exitOdd 0 _)
  · obtain ⟨m,h⟩ := reach true ds n s
    refine ⟨fun u => ?_,by intro u; contradiction⟩
    have t := halts_of_halts_run _ m _ u
    rw [h,Sister.site,drift_key] at t
    exact (M7.forever _ _ t).elim

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Register.Recycle.Select
