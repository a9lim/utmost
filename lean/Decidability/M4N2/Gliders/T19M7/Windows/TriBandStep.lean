import Decidability.M4N2.Gliders.T19M7.Windows.TriBandGap

/-!
# A single step with a bounded gap

If the low bits alone fail, just the first additional one decides
every return with small gap. Its position matters only modulo two.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Window

open Double Double.Seven Lap
variable {m n j k a b d r s p q z h i l t u : Nat}
local notation "F" => Double.Seven.B
local notation "G" => Lap.gap

theorem changed (l : r<2^i) (p : F r=0)
    (v : i%2=j%2) (z : r<2^j) (g : G (r+2^i*(2*t+1))<2*(r+2^i))
    (h : G (r+2^i*(2*t+1))<2*(r+2^j)) :
    G (r+2^i*(2*t+1))=G (r+2^j*(2*u+1)) := by
  obtain ⟨e,q⟩ := bit_gap l g
  obtain ⟨s,w,a⟩ := Seed.bridge l p q
  have b := gap_eq (r+2^i)
  rw [Nat.pow_succ] at a
  obtain ⟨_,f⟩ := w.positive z v.symm (by rw [Nat.pow_succ]; omega)
  rw [Nat.pow_succ] at f
  have c := gap_eq (r+2^j)
  have d := cut_gap j (r+2^j*(2*u+1))
  rw [next_bit z] at d
  omega

theorem Same.small (v : Same (k+1) n m) (g : G n<2^(k+1)) :
    G n=G m := by
  obtain ⟨r,t,u,l,e,rfl,rfl⟩ := v.data
  by_cases a : t=0
  · have b : u=0 := (tail_zero u).mp (e.symm.trans ((tail_zero t).mpr a))
    rw [a,b]
  by_cases b : F r=0
  · have q : u≠0 := fun h => a ((tail_zero t).mp (e.trans ((tail_zero u).mpr h)))
    obtain ⟨i,x,rfl,et⟩ := strip (Nat.pos_of_ne_zero a)
    obtain ⟨j,y,rfl,eu⟩ := strip (Nat.pos_of_ne_zero q)
    rw [←Nat.mul_assoc,←Nat.pow_add] at g
    rw [←Nat.mul_assoc,←Nat.pow_add,←Nat.mul_assoc,←Nat.pow_add]
    have a₁ := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤k+1+i by omega)
    have a₂ := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤k+1+j by omega)
    apply changed (by omega) b (by omega) (by omega) (by omega) (by omega)
  · apply share l
    have d := cut_gap k (r+2^(k+1)*t)
    rw [clip_at l] at d
    have := gap_eq r
    omega

theorem double_eq (e : tail t=tail u) : tail (2*t)=tail (2*u) := by
  by_cases a : t=0
  · have b : u=0 := (tail_zero u).mp (e.symm.trans ((tail_zero t).mpr a))
    rw [a,b]
  have b : u≠0 := fun h => a ((tail_zero t).mp (e.trans ((tail_zero u).mpr h)))
  rw [tail_double (Nat.pos_of_ne_zero a),tail_double (Nat.pos_of_ne_zero b),e]

theorem sub_bit (p : 0<t) : tail (2*t-1)=1 := by
  rw [show 2*t-1=2*(t-1)+1 by omega,tail_odd]

theorem update (l : r<2^k) (e : tail t=tail u) (g : d<2^k)
    (a : n+d=2*(r+2^k*t)) (b : m+d=2*(r+2^k*u)) :
    Same k n m := by
  by_cases c : 2*r<d
  · have pt : 0<t := Nat.pos_of_ne_zero (fun q => by rw [q,Nat.mul_zero] at a; omega)
    have pu : 0<u := Nat.pos_of_ne_zero (fun q => by rw [q,Nat.mul_zero] at b; omega)
    have g₁ := Nat.le_mul_of_pos_right (2^k) pt
    have g₂ := Nat.le_mul_of_pos_right (2^k) pu
    have x : n=2^k+2*r-d+2^k*(2*t-1) := by
      rw [Nat.mul_sub,Nat.mul_left_comm,Nat.mul_one]; omega
    have y : m=2^k+2*r-d+2^k*(2*u-1) := by
      rw [Nat.mul_sub,Nat.mul_left_comm,Nat.mul_one]; omega
    rw [x,y]
    exact pair (by omega) ((sub_bit pt).trans (sub_bit pu).symm)
  by_cases h : 2*r-d<2^k
  · have x : n=2*r-d+2^k*(2*t) := by rw [Nat.mul_left_comm]; omega
    have y : m=2*r-d+2^k*(2*u) := by rw [Nat.mul_left_comm]; omega
    rw [x,y]
    exact pair h (double_eq e)
  have x : n=2*r-d-2^k+2^k*(2*t+1) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^k)]; omega
  have y : m=2*r-d-2^k+2^k*(2*u+1) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^k)]; omega
  rw [x,y]
  exact pair (by omega) ((tail_odd t).trans (tail_odd u).symm)

theorem Same.next (v : Same (k+1) n m) (g : G n<2^(k+1)) :
    Same (k+1) (F n) (F m) := by
  have d := v.small g
  obtain ⟨r,t,u,l,e,rfl,rfl⟩ := v.data
  exact update l e g (gap_eq _) (by rw [d]; exact gap_eq _)

theorem Same.symm (v : Same k n m) : Same k m n := Eq.symm v

theorem Same.iter (v : Same (k+1) n m) (q : ∀ i, i<j → G (nth i n)<2^(k+1)) :
    Same (k+1) (nth j n) (nth j m) := by
  induction j with
  | zero => exact v
  | succ j ih =>
    rw [nth_sum,nth_sum,nth,nth,nth,nth]
    exact (ih (fun i l => q i (by omega))).next (q j (by omega))

theorem Same.cap (v : Same (k+1) n m) :
    min (G n) (2^(k+1))=min (G m) (2^(k+1)) := by
  by_cases a : G n<2^(k+1)
  · rw [v.small a]
  by_cases b : G m<2^(k+1)
  · rw [v.symm.small b]
  omega

theorem Same.all (v : Same (k+1) n m) (l : d<2^(k+1)) (h : Bounded n d) (i) :
    Same (k+1) (nth i n) (nth i m) ∧ G (nth i n)=G (nth i m) := by
  have g : ∀ i, G (nth i n)<2^(k+1) := fun i => Nat.lt_of_le_of_lt (h i) l
  have q := v.iter (j:=i) (fun j _ => g j)
  exact ⟨q,q.small (g i)⟩

theorem Same.bounded (v : Same (k+1) n m) (l : d<2^(k+1)) :
    Bounded n d ↔ Bounded m d := by
  constructor
  · intro h i; rw [← (v.all l h i).2]; exact h i
  · intro h i; rw [← (v.symm.all l h i).2]; exact h i

theorem Same.live (v : Same (k+1) n m) (l : d<2^(k+1)) (h : Bounded n d) :
    LiveAt n ↔ LiveAt m := by
  have point : ∀ i, (0<nth i n ∧ nth i n%2=0) ↔ (0<nth i m ∧ nth i m%2=0) := by
    intro i
    obtain ⟨a,b⟩ := (v.all l h i).1.stats
    rw [b, Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero,Ne,Ne,a]
  exact ⟨fun p i => (point i).mp (p i),fun p i => (point i).mpr (p i)⟩

theorem Same.hits (v : Same (k+1) n m) (l : d<2^(k+1)) (h : Bounded n d) :
    Double.Seven.Hits n ↔ Double.Seven.Hits m := by
  constructor <;> rintro ⟨i,p⟩ <;> exact ⟨i,by have := (v.all l h i).1.stats; omega⟩

theorem bounded_iff (l : d<2^(k+1)) :
    Bounded n d ↔ ∀ i, i<2^(k+1)+27 → G (nth i (key (k+1) n))≤d :=
  ((same_key _ _).bounded l).trans (After.finite_test l)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Window
