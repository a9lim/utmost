import Decidability.M4N2.Gliders.M6.EvenCases
import Decidability.M4N2.Gliders.M6.Split

/-!
# Powers applied to an odd leading block on M6

An even power simply lengthens the two counts in the block.
An odd power ends with a return to the family of lines. This
applies in particular when J² on a shorter suffix has an even
leading zero count.
-/

namespace Decidability.M4N2.Gliders.M6

open Decidability.M4N2.CDScan Variant Utmost

variable {a b k n m s : Nat} {t x y z : Word}

theorem power_unique (p : Power clear a x y) (q : Power clear a x z) : y = z := by
  induction p with
  | refl => cases q; rfl
  | more h _ ih =>
    cases q with
    | more g j =>
      obtain rfl := inner_unique g h
      exact ih j

def Aligned (w : Word) : Prop :=
  ∃ h d b n x, w = block h d (B b (tail n x))

theorem Aligned.zeros (h : Aligned x) (m) : Aligned (CDScan.zeros (2*m) x) := by
  obtain ⟨k,d,b,n,t,rfl⟩ := h
  refine ⟨k+m,d,b,n,t,?_⟩
  unfold block
  rw [← zeros_add,show 2*k+1+2*m = 2*(k+m)+1 by omega]

theorem Aligned.even (h : Aligned x) (p : Power clear (2*s) x y) : Aligned y := by
  obtain ⟨k,d,b,n,t,rfl⟩ := h
  exact ⟨k+s,d+s,b,n,t,power_unique p (advanceN _ _ s _)⟩

theorem block_acc {d} (p : Power clear a (block k d (B b (tail n t))) y)
    (q : ∀ r, a = 2*r+1 → Acc Step (long (k+r) (d+r) b n t)) :
    Acc Step y := by
  by_cases e : a % 2 = 1
  · rw [show a = 2*(a/2)+1 by omega] at p
    have j : Power clear (2*(a/2)+1) (block k d (B b (tail n t)))
        (B (k+a/2) (I :: line (d+a/2) b n t)) :=
      (advanceN _ _ (a/2) _).last (.odd _ _)
    rw [power_unique p j]
    exact acc_of_return (.one ((first _).shift (2*(k+a/2)+2))) (q _ (by omega))
  · rw [show a = 2*(a/2) by omega] at p
    rw [power_unique p (advanceN _ _ (a/2) _)]
    exact acc_odd _ _

theorem Aligned.acc (h : Aligned x) (q : OddLines) (p : Power clear a x y) :
    Acc Step y := by
  obtain ⟨_,_,_,_,_,rfl⟩ := h
  exact block_acc p (fun _ _ => q.all _ _ _ _ _)

def OddStart (y : Word) := ∃ k t, y = zeros (2*k+1) (I :: t)
def OddPair (x : Word) := ∃ y, twice x y ∧ OddStart y

theorem twice_cases (p : twice x y) :
    OddPair x ∨ ∃ k b t, y = zeros (2*k) (B b (I :: t)) := by
  obtain ⟨u,f,j⟩ := two_iff.mp p
  obtain ⟨k,b,t,rfl⟩ := shape f
  obtain ⟨i,d,z,g,h⟩ := (below _).afterShape j (Nat.lt_succ_self _)
  cases i with
  | zero => cases g
  | succ i =>
    have r := (List.cons.inj g).2
    by_cases w : i % 2 = 1
    · left
      refine ⟨_,p,i/2,ones (2*d+2) (O :: z),?_⟩
      rw [r,show 2*(i/2)+1 = i by omega]
      rfl
    right
    have eq : i = 2*(i/2) := by omega
    obtain ⟨u,rfl⟩ : ∃ u, z = I :: u := by
      have l := (h (by omega)).1
      cases l <;> exact ⟨_,rfl⟩
    exact ⟨i/2,d,u,by rw [r,← eq]⟩

theorem to_block (p : twice x y) (j : inner (zeros (2*s+3) y) z) :
    OddPair x ∨ ∃ c b t, O :: z = block 0 0 (B c (tail b t)) := by
  rcases twice_cases p with g | ⟨k,b,t,rfl⟩
  · exact .inl g
  right
  rw [← zeros_add,show 2*k+(2*s+3) = 2*(k+s+1)+1 by omega] at j
  rw [inner_odd j]
  exact ⟨k+s,b,t,rfl⟩

end Decidability.M4N2.Gliders.M6
