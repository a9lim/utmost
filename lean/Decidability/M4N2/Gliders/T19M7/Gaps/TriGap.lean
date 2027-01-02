import Decidability.M4N2.Gliders.T19M7.Gaps.TriTruncate

/-!
# Detecting bounded recursion by the gaps 2n−B(n)
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

local notation "F" => Double.Seven.B

theorem Box.append (p : Box m (t₁,s)) (h : Blank (t₁,s)) (w : Word) :
    Box m (t₁,s++w) := by
  intro x v d
  have g : Caught (t₁,s) := fun r a => (a.blank.mp h) r (Suffix.Run.nil _)
  obtain ⟨_,f,_⟩ := keep d g
  exact p f

theorem LiveAt.extend (h : LiveAt (clip m n)) : LiveAt n := by
  intro j
  obtain ⟨a,b⟩ := h j
  rw [truncate_nth] at a b
  have t := clip_split m n
  rw [Nat.pow_succ,Nat.mul_right_comm] at t
  rw [t,← Nat.mul_assoc] at a b
  constructor <;> omega

theorem Safe.extend (h : Safe j (clip m n)) : Safe j n := by
  have d := LiveAt.extend h.live
  obtain ⟨w,rfl⟩ := representative (d 0).1 (d 0).2
  rw [start_take] at h
  have t := (safe_iff _ _).mp h
  have l := t.2.append t.1 ((w++[O]).drop m)
  rw [List.take_append_drop] at l
  exact (safe_iff _ _).mpr ⟨d.blank,l⟩

theorem Writes.safe_width (d : Writes w p) (h : p≠[]) :
    Safe (w.length+p.length) (Double.Seven.start w) := by
  obtain ⟨n,s,rfl,u⟩ := d.marked h
  have b : Box ((wrap n s).length+p.length) (Site n s) := fun _ _ g => Nat.le_of_lt (u.bound g)
  have a : Box ((wrap n s).length+p.length) (After n s) := b.after (Hop.marker _ _).trace
  have t : LiveAt (Double.Seven.start (wrap n s)) := by simpa using d.forever h 0
  exact (safe_iff _ _).mpr ⟨t.blank,a.enter⟩

theorem safe_low (a : 0<n) (u : n < 2^(m+1)) (g : EvenFor (j+1) n)
    (p : clip m (nth (j+1) n)=n) : Safe (m+(j+1)) n := by
  obtain ⟨w,rfl,rfl⟩ := exact_length a (g 0 (by omega)) u
  obtain ⟨s,e,f⟩ := (low_iff (w:=w) a).mpr ⟨g,p⟩
  rw [← e]
  exact f.safe_width (by rintro rfl; contradiction)

theorem Safe.before (h : Safe m (nth j n)) (p : LiveAt n) (l : n<2^k)
    (u : k+j≤d) (b : m≤d) : Safe d n := by
  apply from_gap p
  intro i
  by_cases a : i<j
  · have t := growth l i
    have e : nth i n < 2^(d+1) :=
      Nat.lt_of_lt_of_le t (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
    have f : 0<F (nth i n) := by have := (p (i+1)).1; rwa [nth_sum,nth,nth] at this
    have := (p i).1
    rw [clip_id e,gap]; omega
  · have := (h.monotone b).enough (i-j)
    rwa [← nth_sum,show j+(i-j)=i by omega] at this

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
