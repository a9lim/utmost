import Decidability.M4N2.Gliders.T19M7.Gaps.TriWindow

/-!
# Truncating the M7 arithmetic recursion at a fixed width
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

open Dependency

def clip (m n : Nat) := n%2^(m+1)

def atBit (m : Nat) : Nat → Nat → Nat
 | 0,n => clip m n
 | j+1,n => clip m (Double.Seven.B (atBit m j n))

def Safe (m n : Nat) := ∀ j, 0<atBit m j n ∧ atBit m j n%2=0

theorem clip_lt (m n : Nat) : clip m n < 2^(m+1) :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem clip_id (h : n<2^(m+1)) : clip m n=n := Nat.mod_eq_of_lt h

theorem clip_clip (m n : Nat) : clip m (clip m n)=clip m n := clip_id (clip_lt _ _)

theorem clip_bit (m n : Nat) : clip m n%2=n%2 := by
  have t := Nat.mod_add_div n (2^(m+1))
  rw [← show clip m n=n%2^(m+1) from rfl, Nat.pow_succ,Nat.mul_right_comm] at t
  omega

theorem clip_pos (h : 0<clip m n) : 0<n := by
  have : clip m n ≤ n := Nat.mod_le _ _
  omega

theorem clip_smaller (l : m≤j) (n) : clip m (clip j n)=clip m n := by
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (Nat.succ_le_succ l))

theorem start_take (m : Nat) (w : Word) :
    clip m (Double.Seven.start w) = Double.Seven.start (w.take m) := by
  by_cases a : w.length≤m
  · rw [List.take_of_length_le a]
    exact clip_id (Nat.lt_of_lt_of_le (inside _) (Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.succ_le_succ a)))
  · have t := residue (w.take m) (w.drop m)
    rw [List.take_append_drop,span,List.length_take,Nat.min_eq_left (by omega)] at t
    exact t

theorem clip_append (l : m≤w.length) (s : Word) :
    clip m (Double.Seven.start (w++s))=clip m (Double.Seven.start w) := by
  rw [start_take,start_take,List.take_append_of_le_length l]

theorem advances_iff (w : Word) :
    Advances w ↔ 0<Double.Seven.B (Double.Seven.start w) ∧ Double.Seven.B (Double.Seven.start w)%2=0 := by
  constructor
  · rintro ⟨s,a⟩
    exact ⟨(returned a).2,by rw [(returned a).1,mi,Double.Seven.start]; omega⟩
  · rintro ⟨a,b⟩
    have d : EvenFor 2 (Double.Seven.start w) := by
      intro j h
      cases j with
      | zero => rw [nth,Double.Seven.start]; omega
      | succ j => rw [show j=0 by omega]; exact b
    obtain ⟨_,p⟩ := realize (k:=1) a d
    exact p.adv

theorem clip_step (a : Advances (w.take m)) :
    clip m (Double.Seven.B (Double.Seven.start w)) =
    clip m (Double.Seven.B (clip m (Double.Seven.start w))) := by
  rw [start_take]
  by_cases l : w.length≤m
  · rw [List.take_of_length_le l]
  obtain ⟨s,f⟩ := a
  have t := size f
  have r : March 1 (w.take m) s := .more f (.done _)
  have g : Double.Seven.B (Double.Seven.start w)=Double.Seven.start (s++w.drop m) := by
    have e := (r.append (w.drop m)).num
    rw [List.take_append_drop] at e
    exact e
  have b : Double.Seven.B (Double.Seven.start (w.take m))=Double.Seven.start s := r.num
  rw [g,b,clip_append (by rw [List.length_take] at t; omega : m ≤ s.length)]

theorem atBit_lt (m j n) : atBit m j n<2^(m+1) := by
  cases j <;> exact clip_lt _ _

theorem atBit_step (e : clip m n=clip m k) (j) : atBit m j n=atBit m j k := by
  induction j with
  | zero => exact e
  | succ j ih => rw [atBit,atBit,ih]

theorem atBit_sum (m j k n) : atBit m (j+k) n=atBit m k (atBit m j n) := by
  induction k with
  | zero => exact (clip_id (atBit_lt _ _ _)).symm
  | succ k ih => rw [← Nat.add_assoc,atBit,ih]; rfl

theorem Safe.tail (h : Safe m n) (j) : Safe m (atBit m j n) := by
  intro i
  rw [← atBit_sum]
  exact h _

theorem Safe.move (h : Safe m n) (e : clip m k=atBit m 1 n) : Safe m k := by
  intro j
  rw [atBit_step (e.trans (clip_id (atBit_lt _ _ _)).symm)]
  exact h.tail 1 j

theorem Safe.adv (h : Safe m (Double.Seven.start w)) : Advances (w.take m) := by
  rw [advances_iff,← start_take]
  obtain ⟨a,b⟩ := h 1
  rw [atBit,atBit,clip_bit] at b
  exact ⟨clip_pos a,b⟩

theorem clip_move (p : Space.probe w 0=some (I::s)) (h : Advances (w.take m)) :
    clip m (Double.Seven.start s) = atBit m 1 (Double.Seven.start w) := by
  have t := (returned p).1
  rw [mi] at t
  rw [atBit,atBit,← clip_step h,t]

theorem Safe.keeps (h : Safe m (Double.Seven.start w)) : Keeps m w := by
  intro j t g
  induction g with
  | done => exact h.adv
  | more p _ ih => exact ih (h.move (clip_move p h.adv))

theorem Keeps.project (h : Keeps m w) (j : Nat) :
    atBit m j (Double.Seven.start w)=clip m (nth j (Double.Seven.start w)) ∧
    0<atBit m j (Double.Seven.start w) ∧ atBit m j (Double.Seven.start w)%2=0 := by
  induction j generalizing w with
  | zero =>
    rw [atBit,nth,start_take]
    obtain ⟨s,a⟩ := h (.done _)
    have r : March 1 (w.take m) s := .more a (.done _)
    exact ⟨rfl,r.pos,r.safe 0 (by decide)⟩
  | succ j ih =>
    obtain ⟨s,a⟩ := h.adv
    have d := clip_move a (h (.done _))
    have r := (returned a).1
    rw [mi] at r
    rw [nth,r,Nat.add_comm j 1,atBit_sum,← atBit_step
      (d.trans (clip_id (atBit_lt _ _ _)).symm)]
    exact ih (h.later a)

theorem Keeps.safe (h : Keeps m w) : Safe m (Double.Seven.start w) :=
  fun j => (h.project j).2

theorem safe_iff (m w) : Safe m (Double.Seven.start w) ↔ Blank (Enter w) ∧ Box m (Enter w) :=
  ⟨fun h => (keeps_iff _ _).mp h.keeps,fun p => ((keeps_iff _ _).mpr p).safe⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
