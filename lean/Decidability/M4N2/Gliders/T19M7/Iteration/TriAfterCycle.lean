import Decidability.M4N2.Gliders.T19M7.Iteration.TriAfterPeriod

/-!
# Every positive cycle of B consists entirely of M7 restarts
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.After

open Double Double.Seven
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B
open Decidability.M4N2.CDScan (R zeros P)
variable {w x y u v : Word} {i l h : Nat}
local notation "V" => Double.Seven.value
open Lap
local notation "D" => M7.oddRun
local notation "L" => M7.evenRun
variable {c e f : Nat}

theorem Ready.positive (p : Ready n) (k) : 0<nth k n := by
  have t := (covered (p.steps k)).1
  exact positive_before (j:=3*k) (by omega) (by omega)

theorem Ready.bound (p : Ready n) (k) : k < nth (21+6*k) n := by
  have t : First (nth 21 n) ∨ Second (nth 21 n) := by
    rw [show 21=18+3 by decide,nth_sum]
    rcases reach p with q|q
    · exact .inr q.triple.2
    · exact .inl q.triple.2
  rw [nth_sum]
  induction k with
  | zero => exact p.positive _
  | succ k ih =>
    rw [Nat.mul_succ,nth_sum]
    rcases t with q|q
    · have h := q.all k
      have := h.jump
      unfold First at h; omega
    · have h := q.all k
      have := h.jump
      unfold Second at h; omega

theorem shift_return (e : nth j n=n) (k) : nth j (nth k n)=nth k n := by
  rw [← nth_sum,Nat.add_comm,nth_sum,e]

theorem times_return (e : nth j n=n) (k) : nth (j*k) n=n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,nth_sum,ih,e]

theorem no_return (p : Ready n) (u : 0<j) (e : nth j n=n) : False := by
  let k := nth 21 n
  have t := p.bound (j*k)
  have f : nth (21+6*(j*k)) n=k := by
    rw [nth_sum,Nat.mul_left_comm,times_return (shift_return e _)]
  rw [f] at t
  exact Nat.not_le_of_lt t (Nat.le_mul_of_pos_left _ u)

theorem even_cycle (u : 0<j) (e : nth j n=n) : nth k n%2=0 := by
  let s := nth k n
  have h : nth j s=s := shift_return e _
  have g : 4≤j*4 := by omega
  by_cases a : s%2=1
  · have t := times_return h 4
    have v := any g (n:=s) (by rwa [t])
    rw [t] at v
    exact (no_return v u h).elim
  change s%2=0
  omega

theorem cycle_iff (p : 0<n) (u : 0<j) : nth j n=n ↔ Cycle j n :=
  ⟨fun e => ⟨p,e,fun _ _ => even_cycle u e⟩,fun e => e.2.1⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.After
