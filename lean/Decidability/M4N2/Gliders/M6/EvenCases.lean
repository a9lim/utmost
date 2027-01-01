import Decidability.M4N2.Gliders.M6.EvenTrain

/-!
# Eliminating even trains ending in an odd, even pair

For the remaining odd trains the previous computation may
contribute an extra 10 to the suffix. This requires no new test.
-/

namespace Decidability.M4N2.Gliders.M6

open Decidability.M4N2.CDScan Variant Utmost

variable {a b k n m r s : Nat} {t x y z : Word}

theorem evenEndAcc (r s b n : Nat) (x : Word) :
    Acc Step (long (2*r) (2*s) b n x) :=
  acc_of_return (evenEndReturn r s b n x) (acc_odd _ _)

theorem oddEndAcc (h : Acc Step (long (b+(s+r)+1) (s+r) 0 n (T x))) :
    Acc Step (long (2*r+1) (2*s) b n x) :=
  acc_of_return (oddEndReturn r s b n x)
    (acc_of_return (.one ((first _).shift (2*(b+(s+r)+1)+2))) h)

theorem key_acc (a n x) : Acc Step (key a n x) := by
  have g : glide (key a n x) = true :=
    (glide_iff _).mpr ⟨a,a,n,x,a,rfl,rfl⟩
  constructor
  intro y p
  cases g.symm.trans p.1

def OddLines := ∀ a s b n x, Acc Step (long a (2*s+1) b n x)

theorem OddLines.next (h : OddLines) (s n x) :
    Acc Step (long (s+1) s 0 n x) := by
  by_cases p : s % 2 = 1
  · rw [show s = 2*(s/2)+1 by omega]
    exact h _ _ _ _ _
  · have eq : long (s+1) s 0 n x = key (s/2) n x := by
      unfold long start key front body line
      rw [show 2*(s+1)+2 = 4*(s/2)+4 by omega, show 2*(s/2) = s by omega]
      rfl
    rw [eq]
    exact key_acc _ _ _

theorem OddLines.first (h : OddLines) (a s n x) :
    Acc Step (long a (2*s) 0 n x) := by
  by_cases p : a % 2 = 1
  · rw [show a = 2*(a/2)+1 by omega]
    apply oddEndAcc
    rw [Nat.zero_add]
    exact h.next _ _ _
  · rw [show a = 2*(a/2) by omega]
    exact evenEndAcc _ _ _ _ _

theorem OddLines.all (h : OddLines) (a r b n x) :
    Acc Step (long a r b n x) := by
  by_cases e : r % 2 = 1
  · rw [show r = 2*(r/2)+1 by omega]
    exact h _ _ _ _ _
  · rw [show r = 2*(r/2) by omega]
    by_cases p : a % 2 = 1
    · rw [show a = 2*(a/2)+1 by omega]
      apply oddEndAcc
      by_cases q : (r/2+a/2) % 2 = 1
      · rw [show r/2+a/2 = 2*((r/2+a/2)/2)+1 by omega]
        exact h _ _ _ _ _
      · rw [show r/2+a/2 = 2*((r/2+a/2)/2) by omega]
        exact h.first _ _ _ _
    · rw [show a = 2*(a/2) by omega]
      exact evenEndAcc _ _ _ _ _

end Decidability.M4N2.Gliders.M6
