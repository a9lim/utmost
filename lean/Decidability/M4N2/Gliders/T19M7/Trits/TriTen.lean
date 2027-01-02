import Decidability.M4N2.Gliders.T19M7.Trits.TriCross

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Ten

open Utmost Space

/-- 10011011110110110000110111101101111011110111101111000001100011111111000110000110111111000110111101 -/
def exampleIn : Word := [I,O,O,I,I,O,I,I,I,I,O,I,I,O,I,I,O,O,O,O,I,I,O,I,I,I,I,O,I,I,O,I,I,I,I,O,I,I,I,I,O,I,I,I,I,O,I,I,I,I,O,O,O,O,O,I,I,O,O,O,I,I,I,I,I,I,I,I,O,O,O,I,I,O,O,O,O,I,I,O,I,I,I,I,I,I,O,O,O,I,I,O,I,I,I,I,O,I]

/-- 11110000100000101000000010000000100010101100100010101101000101001010010110010110010110001000101011010101100001 -/
def exampleOut : Word := [I,I,I,I,O,O,O,O,I,O,O,O,O,O,I,O,I,O,O,O,O,O,O,O,I,O,O,O,O,O,O,O,I,O,O,O,I,O,I,O,I,I,O,O,I,O,O,O,I,O,I,O,I,I,O,I,O,O,O,I,O,I,O,O,I,O,I,O,O,I,O,I,I,O,O,I,O,I,I,O,O,I,O,I,I,O,O,O,I,O,O,O,I,O,I,O,I,I,O,I,O,I,O,I,I,O,O,O,O,I]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 13000000 in
theorem example_check :
    probe exampleIn 9 = none ∧ probe exampleIn 10 = some exampleOut := by
  decide +kernel

theorem ten : J exampleIn (some exampleOut) ∧
    exampleIn.length = 98 ∧ exampleOut.length = 110 := by
  obtain ⟨y,i,g,e,a,d⟩ := (calibrated _ _ _).mp example_check.2
  have n : i = 10 := by
    have q : ¬ i ≤ 9 := by
      intro b
      have t := padded g e b
      rw [example_check.1] at t
      contradiction
    omega
  rw [n,Nat.sub_self,put,List.append_nil] at d
  exact ⟨d.symm ▸ g,rfl,rfl⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Ten
