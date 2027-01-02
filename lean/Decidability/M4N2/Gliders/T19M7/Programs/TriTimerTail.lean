import Decidability.M4N2.Gliders.T19M7.Programs.TriTimerFate

/-!
# An alternating binary block appears permanently after a finite halt
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

variable {w v u : Word}
local notation "M" => Double.Seven.start

def reply (k w) := Space.probe (query k w) 0

def fill : Nat → Word → Word
 | 0,v => v
 | i+1,v => O::I::fill i v

theorem lights (k w) :
    (∃ u, reply k w=some (I::O::u)) ↔ response (2*k+2) (M w)%2=1 := by
  simp only [reply,query_eq]
  exact ten_iff _ _ |>.trans (by rw [test_eq])

theorem alternates (h : reply k w=some (I::O::v)) :
    reply (k+1) w=some (I::O::O::I::v) := by
  have t := (lights _ _).mp ⟨_,h⟩
  have a := (returned h).1
  change F (trial k w)=_ at a
  rw [trial_one,mi,show M (O::v)=2*mask (O::v) by rfl,mo,show M v=2*mask v by rfl] at a
  obtain ⟨u,p⟩ := (lights (k+1) w).mpr (by rw [Nat.mul_succ]; exact stays t)
  have b := (returned p).1
  change F (trial (k+1) w)=_ at b
  rw [trial_one,Nat.mul_succ,response,Double.Seven.base (odd_E t),
    mi,show M (O::u)=2*mask (O::u) by rfl,mo,show M u=2*mask u by rfl] at b
  rw [p]
  congr 3
  apply Travel.mask_equal
  · have c := finished h
    have d := finished p
    rw [query_eq,List.length_append,longer,List.length_cons,List.length_cons] at c d
    rw [List.length_cons,List.length_cons]
    omega
  · rw [mo,Double.Seven.start,mi,Double.Seven.start]; omega

theorem tail_fixed (h : reply k w=some (I::O::v)) (j) :
    reply (k+j) w=some (I::O::fill j v) := by
  induction j with
  | zero => exact h
  | succ j ih => exact alternates ih

theorem seen (k w) : HaltAt 1 (trial k w) ↔ ∃ u, reply (k+1) w=some (I::O::u) := by
  rw [trial_signal,lights,Nat.mul_succ]

theorem fire_word (g : mark false w=false) :
    Double.Seven.Hits (M w) ↔ ∃ b v, ∀ j, reply (b+j) w=some (I::O::fill j v) := by
  constructor
  · intro h
    obtain ⟨b,t⟩ := finite (guard_off g) h
    obtain ⟨v,p⟩ := (seen _ _).mp (t b (Nat.le_refl _))
    exact ⟨b+1,v,tail_fixed p⟩
  · rintro ⟨b,v,p⟩
    exact trial_hit ((seen b _).mpr ⟨_,p 1⟩)

theorem lost (k w) : F (trial k w)=0 ↔ reply k w=none := no_return _

theorem sweep_word (g : mark false w=false) :
    (∃ i, Budget.Sweeps w i) ↔ ∃ b, ∀ k, b≤k → reply k w=none := by
  simp only [(large g).2.1,lost]

theorem open_word (p : LiveAt (M w)) (k) :
    ∃ v, March (2*k+3) w v ∧ reply k w=some (I::I::I::v) := by
  have t : ¬signal (2*k+2) w := by
    rw [signal,test_eq,test_eq]
    exact (clear_iff _ _).mpr (fun i _ => (p (i+1)).2)
  have a : 0<test (2*k+2) w := by
    rw [residual t]
    exact Nat.mul_pos (by decide) (p _).1
  rw [reply,query_eq]
  exact continuation t a

theorem live_word (g : mark false w=false) :
    LiveAt (M w) ↔ ∀ b, ∃ k v, b≤k ∧ reply k w=some (I::I::v) := by
  constructor
  · intro p b
    obtain ⟨_,_,u⟩ := open_word p b
    exact ⟨b,_,Nat.le_refl _,u⟩
  · intro p
    refine persists g ?_
    intro b
    obtain ⟨k,v,r,u⟩ := p (b+1)
    cases k with
    | zero => exfalso; omega
    | succ k =>
      refine ⟨k,by omega,?_,?_⟩
      · intro t
        obtain ⟨i,p,h⟩ := (swept _ _).mpr ⟨g,t⟩
        have q := (lost _ _).mp ((swept (k+1) _).mp ⟨_,by omega,h⟩).2
        rw [q] at u; contradiction
      · intro h
        obtain ⟨_,a⟩ := (seen _ _).mp h
        rw [u] at a
        simp [I,O] at a

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer
