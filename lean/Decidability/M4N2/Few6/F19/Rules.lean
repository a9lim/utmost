import Decidability.M4N2.Few6.F19.Tape

/-!
# Shortcuts for the two waiting ones

There is one binary rule. In the case 0 1^(2n+1) 01 w the
result on w is prefixed by n+1 copies of 01 for the next call.
-/

namespace Decidability.M4N2.Few6.F19

open Utmost Decidability.M4N2.BDScan

theorem zeros_snoc (k r) : zeros k (O :: r) = zeros (k+1) r := by
  induction k with
  | zero => rfl
  | succ _ h => exact congrArg (O :: ·) h

theorem alts_snoc (k r) : alts k (U r) = alts (k+1) r := by
  induction k with
  | zero => rfl
  | succ _ h => exact congrArg U h

theorem cNext (v r) : Goes (C (U v) (I :: r)) (startF v (P r)) :=
  ⟨4,by cases v <;> rfl⟩

theorem odd (n u v) (h : ∀ r, Goes (enter .b u r) (C v r)) :
    Pass (ones (2*n+1) u) (some (J (alts n v))) := by
  intro r
  exact (sweep .b _ _ _).trans ((h _).trans ((c0 _ _).trans
    ((bPairs _ _ _).trans ((b1 _ _).trans (b1 _ _)))))

theorem even (n u v) (h : ∀ r, Goes (enter .b u r) (C v r))
    {t} (g : Pass (alts n v) t) :
    Pass (ones (2*n+2) u) (t.map fun w => I :: U w) := by
  intro r
  have p := show Goes (startF (ones (2*n+2) u) r)
      (C (U (alts n v)) (J r)) from
    (sweep .b _ _ _).trans ((h _).trans (cPairs (n+1) _ _))
  apply before (p.trans (cNext _ _))
  exact after (g _) _ fun _ => (bPairs 1 _ _).trans (b1 _ _)

theorem atZero (k w r) :
    Goes (startF (O :: ones k (U w)) r) (startF w (zeros (k+2) (I :: r))) := by
  apply Reaches.trans (bZero _ _)
  apply Reaches.trans (c1 _ _)
  apply Reaches.trans (sweep .d (k+1) _ _)
  rw [zeros_snoc]
  exact dZero _ _

theorem single (n w) {t} (g : Pass w t) :
    Pass (O :: ones (2*n) (U w)) (t.map fun u => I :: alts (n+1) u) := by
  intro r
  apply before (atZero _ _ _)
  exact after (g _) _ fun _ => (bPairs (n+1) _ _).trans (b1 _ _)

theorem first (n w u) (g : Pass w (some u)) (r) :
    Goes (startF (O :: ones (2*n+1) (U w)) r) (startF (alts (n+1) u) (P r)) := by
  apply Reaches.trans (atZero _ _ _)
  apply Reaches.trans (show Goes _ (B u _) from g _)
  apply Reaches.trans (b0 _ _)
  apply Reaches.trans (cPairs (n+1) _ _)
  rw [alts_snoc]
  exact cNext _ _

theorem twice (n w u) (g : Pass w (some u)) {t} (p : Pass (alts (n+1) u) t) :
    Pass (O :: ones (2*n+1) (U w)) (t.map U) := by
  intro r
  apply before (first _ _ _ g _)
  exact after (p _) _ fun _ => bPairs 1 _ _

theorem abort (n w) (g : Pass w none) :
    Pass (O :: ones (2*n+1) (U w)) none :=
  fun _ => before (atZero _ _ _) (g _)

theorem last (k v) (g : ∀ r, Ends (enter .d v r)) :
    Pass (O :: ones k v) none := by
  intro r
  exact Rank.reaches_of_reaches
    ((bZero _ _).trans ((c1 _ _).trans (sweep .d (k+1) _ _))) (g _)

theorem empty : Pass [] none := fun _ => ⟨5,rfl⟩

end Decidability.M4N2.Few6.F19
