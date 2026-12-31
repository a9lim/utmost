import Decidability.M4N2.Few6.F19.Plans

/-!
# Five cells of growth at arbitrarily large lengths

The 36-cell D example in `4x2-nested.md` §4 has a 34-cell F input.
Insert an odd number of Y X Y Y blocks. The action changes from V
to J and preserves the same five cells of growth. Using this as
the first child of the binary rule makes its second child larger
than the parent by three cells.
-/

namespace Decidability.M4N2.Few6.F19

open Decidability.M4N2.BDScan Op

def seed : Word := [1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,0,0,0,1,0,0,0,0,0,0,0,0,0]
def result : Word := [1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,1,1,0,1,0,0]

theorem five : Run seed (some result) :=
  .twice 5 _ _ (t := some _)
    (.twice 0 _ _ (t := some _)
      (.single 1 _ (t := some _)
        (.oddEnd 4))
      (.single 0 _ (t := some _)
        (.twice 0 _ _ (t := some _)
          (.even 0 _ (t := some _)
            (.odd 0 _))
          (.single 0 _ (t := some _)
            (.odd 1 _)))))
    (.twice 0 _ _ (t := some _)
      (.twice 0 _ _ (t := some _)
        (.twice 0 _ _ (t := some _)
          (.single 0 _ (t := some _)
            (.twice 0 _ _ (t := some _)
              (.odd 0 _)
              (.single 1 _ (t := some _)
                (.even 0 _ (t := some _)
                  (.even 0 _ (t := some _)
                    (.oddEnd 0))))))
          (.single 0 _ (t := some _)
            (.twice 0 _ _ (t := some _)
              (.odd 0 _)
              (.single 1 _ (t := some _)
                (.single 0 _ (t := some _)
                  (.odd 0 _))))))
        (.twice 0 _ _ (t := some _)
          (.odd 0 _)
          (.single 1 _ (t := some _)
            (.single 0 _ (t := some _)
              (.twice 0 _ _ (t := some _)
                (.odd 0 _)
                (.single 1 _ (t := some _)
                  (.oddEnd 2)))))))
      (.twice 0 _ _ (t := some _)
        (.single 0 _ (t := some _)
          (.twice 0 _ _ (t := some _)
            (.odd 0 _)
            (.single 1 _ (t := some _)
              (.single 0 _ (t := some _)
                (.twice 0 _ _ (t := some _)
                  (.even 0 _ (t := some _)
                    (.odd 0 _))
                  (.single 0 _ (t := some _)
                    (.oddEnd 1)))))))
        (.single 0 _ (t := some _)
          (.twice 0 _ _ (t := some _)
            (.odd 0 _)
            (.single 1 _ (t := some _)
              (.single 0 _ (t := some _)
                (.twice 0 _ _ (t := some _)
                  (.odd 0 _)
                  (.single 1 _ (t := some _)
                    (.even 0 _ (t := some _)
                      (.oddEnd 0))))))))))

theorem odd_exchange (n) : exchange (2*n+1) [j] = [v] := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [Nat.mul_succ]; exact ih

abbrev source (n) := Y (train (2*n+1) seed)
abbrev target (n) := train (2*n+1) (Y result)

theorem fiveTrain (n) : Run (source n) (some (target n)) := by
  have p : Plan (exchange (2*n+1) [j]) seed (some (Y result)) := by
    rw [odd_exchange]
    exact .more (.trail five) .nil
  cases once (trains (2*n+1) [j] p) with
  | lead h => exact h

theorem train_length (k w) : (enc (train k w) []).length = (enc w []).length + 7*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (enc (train k w) []).length + 7 = _
    rw [ih,Nat.mul_succ,Nat.add_assoc]

abbrev parent (n) := U (U (enc (source n) []))
abbrev child (n) := U (enc (target n) [])

theorem longer (n) : (parent n).length = 47 + 14*n ∧
    (child n).length = (parent n).length + 3 := by
  change (enc (train (2*n+1) seed) []).length + 6 = _ ∧
    (enc (train (2*n+1) (Y result)) []).length + 2 =
      (enc (train (2*n+1) seed) []).length + 6 + 3
  rw [train_length,train_length,show (enc seed []).length = 34 by rfl,
    show (enc (Y result) []).length = 41 by rfl]
  constructor <;> omega

theorem largerCall (n r) : Goes (startF (parent n) r) (startF (child n) (P r)) :=
  first 0 (enc (source n) []) (enc (target n) []) (pure (fiveTrain n)) r

end Decidability.M4N2.Few6.F19
