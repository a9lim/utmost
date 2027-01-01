import Decidability.M4N2.Few2.F8.Prefix
import Decidability.M4N2.Few2.F8.Tail

/-!
# Nine restarts of #8, starting at a newly visited blank in B

The first scan needs all 65 cells. After removing the inert
010 from its output, the other eight restarts still take place.
-/

namespace Decidability.M4N2.Few2.F8

open Tag

inductive Chain : Nat → Word → Prop where
  | endG : G w halt → Chain 0 w
  | next : Jump x w → Chain n x → Chain (n+1) w

def checkChain : Nat → Word → Bool
  | 0, w => runG w.length w == halt
  | n+1, w =>
    match runG w.length w with
    | d x => checkChain n (I :: x)
    | _ => false

theorem checkChain_sound (n w) (h : checkChain n w = true) : Chain n w := by
  induction n generalizing w with
  | zero =>
    have p := runG_sound w.length w (Nat.le_refl _)
    rw [show runG w.length w = halt from eq_of_beq h] at p
    exact .endG p
  | succ n ih =>
    have p := runG_sound w.length w (Nat.le_refl _)
    rw [checkChain] at h
    cases e : runG w.length w <;> rw [e] at h p
    · contradiction
    · exact .next ⟨_,p,rfl⟩ (ih _ h)
    · contradiction

theorem Chain.acc {n w} (p : Chain n w) : Acc Jump w := by
  induction p with
  | endG g =>
    constructor
    rintro _ ⟨_,h,_⟩
    cases g.unique h
  | next g _ ih => exact acc_of g ih

namespace Example

/-- 11010110101110100101010101001011010010110100100101010101010101011 -/
def start : Word :=
  [1,1,0,1,0,1,1,0,1,0,1,1,1,0,1,0,0,1,0,1,0,1,0,1,0,1,0,0,1,0,1,1,
   0,1,0,0,1,0,1,1,0,1,0,0,1,0,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,1]

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem nine : Chain 9 start :=
  checkChain_sound _ _ (by decide +kernel)

theorem needs_last : G start.dropLast halt := by
  have g := runG_sound _ start.dropLast (Nat.le_refl _)
  rw [show runG start.dropLast.length start.dropLast = halt by decide +kernel] at g
  exact g

theorem eight : ∃ x, G start (d (x ++ X [])) ∧ Chain 8 (I :: x) := by
  refine ⟨[1,0,1,1,0,1,0,1,1,0,1,0,1,1,0,1,0,0,1,0,1,1,0,1,0,0,1,0,0,1,0,1,
           0,1,0,1,0,1,1,1,0,1,0,1,0,1,0,1,0,1,1,0,1,0,0,1,0,1,1,0,1,0],
    ?_,checkChain_sound _ _ (by decide +kernel)⟩
  have p := runG_sound _ start (Nat.le_refl _)
  exact p

end Example
end Decidability.M4N2.Few2.F8
