import Decidability.M4N2.Gliders.T19M7.Windows.TriBandStep

/-!
# A shared finite set of states for reflected T19 and M7 calls

For a fixed gap bound, T19 needs just the two positive tail cases.
Use 1-based remainders for A and ordinary remainders for B.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Window

open Double Double.Seven Lap
variable {m n j k a b d r s p q z h i l t u : Nat}
local notation "F" => Double.Seven.B
local notation "G" => Lap.gap

def mate (k n : Nat) :=
  (2^k-1-(n-1)%2^k) + 2^k*tail ((n-1)/2^k+1)

theorem tail_good (p : 0<n) : tail n=1 ↔ E n := by
  rw [tail,if_neg (Nat.ne_of_gt p)]
  rcases E.full p with a|⟨t,rfl,a⟩
  · rw [et a]; exact ⟨fun _ => a,fun _ => rfl⟩
  · rw [etDouble a.pos,et a]
    exact ⟨fun h => False.elim (by contradiction),fun h => (a.noDouble h).elim⟩

theorem compared (u : a+b=2^j) (p : 0<a) (q : 0<b) : tail a=tail b := by
  by_cases v : tail a=1
  · exact v.trans ((tail_good q).mpr (reflected u q ((tail_good p).mp v))).symm
  have w : tail b≠1 := fun g => v ((tail_good p).mpr
    (reflected ((Nat.add_comm _ _).trans u) p ((tail_good q).mp g)))
  have := tail_range a
  have := tail_range b
  have x : tail a≠0 := fun h => (Nat.ne_of_gt p) ((tail_zero a).mp h)
  have y : tail b≠0 := fun h => (Nat.ne_of_gt q) ((tail_zero b).mp h)
  omega

theorem mate_range (k n) : 2^k ≤ mate k n ∧ mate k n<3*2^k := by
  have t := Nat.mul_le_mul_left (2^k) (tail_range ((n-1)/2^k+1))
  have p := tail_zero ((n-1)/2^k+1)
  have := Nat.le_mul_of_pos_right (2^k) (show 0<tail ((n-1)/2^k+1) from Nat.pos_of_ne_zero (fun h => Nat.succ_ne_zero _ (p.mp h)))
  have := Nat.two_pow_pos k
  unfold mate
  constructor <;> omega

theorem paired (p : 0<n) (u : n+m=2^(k+j)) (l : 2^k ≤ m) :
    mate k n=key k m := by
  let r := 2^k-1-(n-1)%2^k
  let t := (n-1)/2^k+1
  have a : r<2^k := by unfold r; have := Nat.two_pow_pos k; omega
  have b : n+r=2^k*t := by
    unfold r t
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_add_div (n-1) (2^k)
    have := Nat.mod_lt (n-1) (Nat.two_pow_pos k)
    omega
  have c : t<2^j := by
    by_cases v : t<2^j
    · exact v
    have := Nat.mul_le_mul_left (2^k) (Nat.le_of_not_gt v)
    rw [Nat.pow_add] at u
    omega
  have e : m=r+2^k*(2^j-t) := by
    rw [Nat.pow_add] at u; rw [Nat.mul_sub]; omega
  rw [e,key_of a]
  change r+2^k*tail t=_
  rw [compared (show t+(2^j-t)=2^j by omega) (Nat.succ_pos _) (by omega)]

theorem broad (k n) : ∃ j m, n+m=2^(k+j) ∧ 2^k ≤ m := by
  let j := n+2^k+1
  have a : n+2^k<2^j := Double.Seven.power_bound _
  have := Nat.pow_le_pow_right (by decide : 0<2) (show j≤k+j by omega)
  have := Nat.two_pow_pos k
  exact ⟨j,2^(k+j)-n,by omega,by omega⟩

theorem mate_fixed (k) (p : 0<n) : key k (mate k n)=mate k n := by
  obtain ⟨j,m,e,l⟩ := broad k n
  rw [paired p e l]; exact (same_key _ _).symm

def Matching (k n m : Nat) := mate k n=key k m

theorem Matching.parity (p : 0<n) (v : Matching (k+1) n m) : n%2=m%2 := by
  obtain ⟨j,z,e,l⟩ := broad (k+1) n
  rw [Matching,paired p e l] at v
  have q := (Same.stats v).2
  rw [show k+1+j=k+j+1 by omega,Nat.pow_succ] at e
  omega

theorem Matching.step (p : 0<n) (v : Matching (k+1) n m) (l : d<2^(k+1)) :
    Gives n (2*n+d) ↔ G m=d := by
  obtain ⟨j,z,e,a⟩ := broad (k+1) n
  rw [Matching,paired p e a] at v
  have f := mirror e p
  have g := gap_eq z
  constructor
  · intro h
    have := f.1 _ h (by omega)
    rw [← Same.small v (by omega)]
    omega
  · intro h
    have t := (Same.symm v).small (by omega)
    have w := f.2 (by omega)
    rwa [show 2*2^(k+1+j)-F z=2*n+d by omega] at w

theorem Matching.next (p : 0<n) (v : Matching (k+1) n m) (l : G m<2^(k+1)) :
    Matching (k+1) (2*n+G m) (F m) := by
  obtain ⟨j,z,e,a⟩ := broad (k+1) n
  rw [Matching,paired p e a] at v
  have t := (Same.symm v).small l
  have f := (Same.symm v).next l
  have w := gap_eq z
  have u : 2*n+G m+F z=2^(k+1+(j+1)) := by
    rw [←Nat.add_assoc,Nat.pow_succ]; omega
  exact (paired (by omega) u (by omega)).trans f.symm

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Window
