import Decidability.M4N2.Gliders.T19M7.Seeds.TriSeedRead

/-!
# The threshold on the added bit costs exactly the T19 blank budget,
rounded to a positive even number.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

open W Suffix
variable {x y : W} {w u : Word}

def Clean : Word → Prop
 | [] => True
 | a::ys => (a=I ∨ ys≠[]) ∧ Clean ys

theorem cleanI : Clean (I::w) ↔ Clean w := by simp [Clean]
theorem cleanO : Clean (O::w) ↔ w≠[] ∧ Clean w := by simp [Clean,O,I]
theorem cleanOnes (w i) : Clean (put I i w) ↔ Clean w := by
  induction i <;> simp only [put,cleanI, *]

theorem cleanGap (w k) : Clean (gap k w) ↔ Clean w := by
  induction k with
  | zero => exact cleanI
  | succ k ih =>
    rw [gap,put,cleanO]
    exact ⟨fun h => ih.mp h.2,fun h => ⟨by cases k <;> simp [put],ih.mpr h⟩⟩

theorem cleanArg (w i j) : Clean (arg i j w) ↔ Clean w := by
  rw [arg,cleanOnes,chunk,cleanI,cleanGap]

theorem cleanJ (f : J w (some u)) (d : Clean w) : Clean u := by
  have g : ∀ b, J w b → Clean w → ∀ y, b=some y → Clean y := by
    intro b a
    refine J.rec (motive_1:=fun w b _ => Clean w → ∀ y, b=some y → Clean y)
      (motive_2:=fun _ w b _ => Clean w → ∀ y, b=some y → Clean y)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a
    · rintro r _ y e
      cases e
      exact (cleanGap _ _).mpr trivial
    · rintro r t h y e
      cases e
      exact (cleanGap _ _).mpr (cleanO.mp ((cleanOnes _ _).mp h)).2
    · intros; contradiction
    · intros; contradiction
    · intros; contradiction
    · rintro v u z r s _ _ p q h y e
      cases z with
      | none => contradiction
      | some z =>
        cases e
        exact cleanI.mpr (q ((cleanOnes _ _).mpr (p ((cleanArg _ _ _).mp h) _ rfl)) _ rfl)
    · intro w h y e
      cases e; exact h
    · intros; contradiction
    · exact fun _ _ p q h => q (p h _ rfl)
  exact g _ f d _ rfl

theorem cleanHistory (h : Online.History x w) : Clean w := by
  induction h with
  | root => simp [Clean]
  | push g ih =>
    rw [cleanO,cleanO]
    exact ⟨by simp,by simp,ih⟩
  | run _ u t ih =>
    rw [cleanOnes]
    apply cleanJ t
    cases u with
    | zero => exact cleanI.mp ih
    | one => exact ih
    | marker => exact cleanI.mpr ih

theorem cleanLong (d : Clean w) (g : w≠[]) :
    2^w.length+2≤2*Double.c w := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    rw [List.length_cons,Nat.pow_succ]
    rcases bit a with rfl|rfl
    · obtain ⟨f,t⟩ := cleanO.mp d
      have := ih t f
      rw [Double.co]; omega
    · rw [Double.ci]
      by_cases h : w=[]
      · subst w; decide
      have := ih (cleanI.mp d) h
      omega

theorem maskOnes (w i) : mask (put I i w)=2^i*mask w := by
  induction i with
  | zero => rw [put,Nat.pow_zero,Nat.one_mul]
  | succ i ih => rw [put,mi,Double.Seven.start,ih,Nat.pow_succ,Nat.mul_comm (2^i) 2,Nat.mul_assoc]

theorem history_range (h : Online.History x w) :
    2^w.length<2*Double.c w ∧ Double.c w<2^w.length := by
  obtain ⟨_,l⟩ := h.sound
  obtain ⟨i,z,rfl⟩ := l.label
  have t := Double.Seven.sum (Online.text i z)
  have f := l.length
  have a := cleanLong (cleanHistory h) (by intro e; rw [e,List.length_nil] at f; omega)
  have g : 0<mask (Online.text i z) := by
    rw [Online.text,maskOnes,mo]
    exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
  unfold Online.text at t g
  constructor <;> omega

theorem fits (h : Online.History x w) :
    Double.c w < 2^k ↔ w.length≤k := by
  have g := history_range h
  constructor
  · intro l
    by_cases q : w.length≤k
    · exact q
    have := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤w.length by omega)
    rw [Nat.pow_succ] at this
    omega
  · exact fun a => Nat.lt_of_lt_of_le g.2 (Nat.pow_le_pow_right (by decide : 0<2) a)

theorem read_length (l : code x<2^k) :
    0<F (code x+2^k) ↔ k%2=width x%2 ∧
      ∃ w, Online.History x w ∧ w.length≤k := by
  rw [read l]
  exact and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun h => fits h

theorem room (l : width x+3≤k) : code x<2^k :=
  Nat.lt_of_lt_of_le (code_len _).2 (Nat.pow_le_pow_right (by decide : 0<2) l)

theorem blanks (x j) :
    0<F (code x+2^(width x+3+j)) ↔ j%2=1 ∧ Online.Done x (j+1) := by
  rw [read_length (room (by omega))]
  constructor
  · rintro ⟨f,w,h,l⟩
    obtain ⟨u,b,_⟩ := h.gap
    refine ⟨by omega,?_⟩
    have t : j+1=w.length-width x-2+(j+1-(w.length-width x-2)) := by omega
    rw [t]
    unfold Online.Done at b ⊢
    have u := Travel.runsTogether b (Online.finish_hit _ (put O (j+1-(w.length-width x-2)) []))
    rw [Control.put_append,List.nil_append,← put_add] at u
    exact u
  · rintro ⟨f,g⟩
    obtain ⟨w,h⟩ := Online.complete (Online.done_iff.mpr ⟨_,g⟩)
    have := h.gap.2.2 _ g
    exact ⟨by omega,_,h,by omega⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed
