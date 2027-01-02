import Decidability.M4N2.Gliders.T19M7.Programs.TriTimerFate

/-!
# Continuing the arithmetic map B past a late odd result

The physical M7 execution stops. On the arithmetic extension, each
third iterate thereafter is a covered return followed by subtracting one.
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

def num (a b i j : Nat) (w : Word) : Nat := V (L a (D b (D i (D j w))))
def In (a b i j n : Nat) : Prop := ∃ w, n=num a b i j w
def Ready (n : Nat) := ∃ a b i j, In a b i j n

theorem odd_num (a b i j w) : num a b i j w%2=1 := by
  change V (I::CDScan.ones (2*a+1) (O::D b (D i (D j w))))%2=1
  rw [lowI]; omega

theorem input (a b i j w) : V (M7.rotate a b i j w)=4*num a b i j w :=
  lowPair _

theorem down (a b i j w) :
    V (M7.oddPair a b i j w)=num a b i j w+1 := by
  have t := Double.Seven.carry (D b (D i (D j w))) (2*a)
  rw [num,M7.evenRun,t]
  exact lowPair _

theorem late (g : F n%2=0) (h : F (F n)%2=0) (t : F (F (F n))%2=1) :
    Ready (F (F (F n))) := by
  have b : 0<F (F n) := by
    by_cases q : F (F n)=0
    · rw [q,Double.Seven.zero] at t; contradiction
    · omega
  have a : 0<F n := by
    by_cases q : F n=0
    · rw [q,Double.Seven.zero] at b; contradiction
    · omega
  obtain ⟨y,r,e⟩ := Timer.can_realize g a (digits (Nat.le_refl _))
  obtain ⟨z,f,d⟩ := Timer.can_realize h b e
  obtain ⟨u,v,i,j,w,rfl⟩ := M7.rotate_of_off (M7.safe_result r) f (Timer.low_off (by rwa [d]))
  have q := (Double.Seven.read (M7.rotate_one f)).2
  rw [lowPair,e,Timer.four h,input] at q
  exact ⟨u,v,i,j,w,by omega⟩

theorem covered (p : Ready n) : n%2=1 ∧ F n%2=0 ∧ F (F n)%2=0 ∧
    F (F (F n))%2=1 ∧ F (F (F n))+1=F (4*n) := by
  obtain ⟨a,b,i,j,w,rfl⟩ := p
  have t := Timer.covered_E (M7.rotate_covered a b i j w)
  rw [input,Double.Seven.nested (Timer.odd_E (odd_num _ _ _ _ _))] at t
  have e := (Timer.twice _).mp t
  obtain ⟨d,k,u,g⟩ := unique_odd (n:=F (F (num a b i j w)))
    (x:=F (F (F (num a b i j w)))/2) (by omega)
  refine ⟨odd_num _ _ _ _ _,even_of_E (Timer.odd_E (odd_num _ _ _ _ _)),by omega,e,?_⟩
  rw [Double.Seven.nested (Timer.odd_E (odd_num _ _ _ _ _))]
  omega

theorem third (p : R .turn (M7.rotate a b i j x) (M7.oddPair c d e f w)) :
    F (F (F (num a b i j x)))=num c d e f w := by
  have t := (Double.Seven.read p).2.2
  rw [input,down] at t
  have h := (covered ⟨a,b,i,j,x,rfl⟩).2.2.2.2
  omega

def rest (j : Nat) (x : Word) := CDScan.ones (2*j) (O::x)

theorem low (b i j x) :
    nth 3 (num 0 b i j x) = num b 1 i 0 (rest j x) :=
  third (M7.two b i 0 (rest j x))

theorem middle (b i j x) :
    nth 3 (num 1 b i j x) = num 0 b 1 i (D 0 (rest j x)) :=
  third (M7.four b i 0 (rest j x))

theorem high (b i j x) :
    nth 3 (num 2 b i j x) = num 0 0 b 1 (D i (D 0 (rest j x))) :=
  third (M7.many 0 b i 0 (rest j x))

theorem next_high (b i j x) :
    nth 3 (num 3 b i j x) = num 0 0 0 b (D 1 (D i (D 0 (rest j x)))) :=
  third (M7.many 1 b i 0 (rest j x))

theorem long (a b i j x) :
    nth 3 (num (a+4) b i j x) =
      num 0 0 0 0 (M7.copies a (D b (D 1 (D i (D 0 (rest j x))))) ) :=
  third (M7.many (a+2) b i 0 (rest j x))

theorem In.low (p : In 0 b i j n) : In b 1 i 0 (nth 3 n) := by
  obtain ⟨x,rfl⟩ := p
  exact ⟨_,After.low _ _ _ _⟩

theorem In.middle (p : In 1 b i j n) : In 0 b 1 i (nth 3 n) := by
  obtain ⟨x,rfl⟩ := p
  exact ⟨_,After.middle _ _ _ _⟩

theorem In.large (p : In (a+2) b i j n) :
    ∃ c d, In 0 0 c d (nth 3 n) := by
  obtain ⟨x,rfl⟩ := p
  match a with
  | 0 => exact ⟨_,_,_,After.high _ _ _ _⟩
  | 1 => exact ⟨_,_,_,After.next_high _ _ _ _⟩
  | a+2 => exact ⟨_,_,_,After.long _ _ _ _ _⟩

theorem Ready.step (p : Ready n) : Ready (nth 3 n) := by
  obtain ⟨a,b,i,j,v⟩ := p
  match a with
  | 0 => exact ⟨_,_,_,_,v.low⟩
  | 1 => exact ⟨_,_,_,_,v.middle⟩
  | a+2 => exact ⟨0,0,v.large⟩

theorem Ready.steps (p : Ready n) (k) : Ready (nth (3*k) n) := by
  induction k with
  | zero => exact p
  | succ k ih =>
    rw [Nat.mul_succ,nth_sum]
    exact ih.step

theorem Ready.parity (p : Ready n) (k) : nth k n%2=1 ↔ k%3=0 := by
  have t := covered (p.steps (k/3))
  rcases (show k=3*(k/3) ∨ k=3*(k/3)+1 ∨ k=3*(k/3)+2 by omega) with u|u|u
  · rw [u]; constructor <;> omega
  · rw [u,nth_sum]; simp only [nth]; constructor <;> omega
  · rw [u,nth_sum]; simp only [nth]; constructor <;> omega

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.After
