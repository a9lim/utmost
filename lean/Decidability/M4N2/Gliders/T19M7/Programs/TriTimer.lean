import Decidability.M4N2.Gliders.T19M7.Gaps.TriGapDecision
import Decidability.M4N2.Gliders.T19M7.Arithmetic.M7Fixed

/-!
# Testing a bounded number of M7 restarts with two first returns

The two results also distinguish a sweep from a surviving orbit.
In the latter case the first carries the exact new input.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

/-- Responses are grouped by parity. The first is twice B(n). -/
def response : Nat → Nat → Nat
 | 0,n => 2*F n
 | 1,n => F (4*n)
 | k+2,n => F (2*response k n)

theorem low (n) : F (4*n)%2=F n%2 := by
  by_cases a : n=0
  · subst n; rfl
  rcases E.full (Nat.pos_of_ne_zero a) with p|⟨i,rfl,p⟩
  · rw [Double.Seven.nested p,even_of_E p]; omega
  · rw [show 4*(2*i)=2*(4*i) by omega,Double.Seven.base p.four,Double.Seven.base p]
    have := p.pos; omega

theorem four (e : F n%2=0) : F (4*n)=2*F (F n) := by
  by_cases a : n=0
  · subst n; rw [Nat.mul_zero,Double.Seven.zero,Double.Seven.zero]
  rcases E.full (Nat.pos_of_ne_zero a) with p|⟨i,rfl,p⟩
  · exact Double.Seven.nested p
  · rw [Double.Seven.base p] at e; have := p.pos; omega

theorem next (h : F n%2=0) (k) :
    response (k+1) n=response k (F n) := by
  match k with
  | 0 => exact four h
  | 1 => rw [response,response,response,show 2*(2*F n)=4*F n by omega]
  | k+2 =>
    change F (2*response (k+1) n)=F (2*response k (F n))
    rw [next h k]

theorem stays (g : response j n%2=1) : response (j+2) n%2=1 := by
  have g' : E (response j n) := (show 2*(response j n/2)+1=response j n by omega) ▸ E.odd _
  rw [response,Double.Seven.base g']
  omega

def Red (j n : Nat) := response j n%2=1 ∨ response (j+1) n%2=1

theorem Red.next (g : Red j n) : Red (j+1) n :=
  g.elim (fun h => .inr (stays h)) Or.inl

theorem Red.immediate (h : F n%2=1) (j) : Red j n := by
  induction j with
  | zero => exact Or.inr ((low n).trans h)
  | succ j ih => exact ih.next

theorem shift (g : F n%2=0) :
    Red (j+1) n ↔ Red j (F n) := by
  rw [Red,Red,next g (j+1),next g j]

theorem red_iff (j n) :
    Red j n ↔ ∃ i, i≤j ∧ nth (i+1) n%2=1 := by
  induction j generalizing n with
  | zero =>
    simp only [Red,response,low,Nat.le_zero,exists_eq_left,nth]
    rw [show 2*F n%2=0 by omega]
    simp
  | succ j ih =>
    by_cases h : F n%2=1
    · exact iff_of_true (.immediate h _) ⟨0,Nat.zero_le _,h⟩
    rw [shift (by omega : F n%2=0),ih]
    constructor
    · rintro ⟨i,l,p⟩
      exact ⟨i+1,by omega,p⟩
    · rintro ⟨i,l,p⟩
      cases i with
      | zero => exact (h p).elim
      | succ i => exact ⟨i,by omega,p⟩

theorem clear_iff (j n) : ¬Red j n ↔ EvenFor (j+1) (F n) := by
  rw [red_iff]
  constructor
  · intro a i d
    by_cases h : nth i (F n)%2=1
    · exact (a ⟨i,by omega,h⟩).elim
    omega
  · rintro g ⟨i,d,h⟩
    have := g i (by omega); rw [nth] at h; omega

theorem read (g : EvenFor j (F n)) : response j n=2*nth (j+1) n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [next (show F n%2=0 from g 0 (Nat.succ_pos j)) j]
    exact ih (fun i l => g (i+1) (by omega))

theorem pair (g : ¬Red j n) :
    response j n=2*nth (j+1) n ∧ response (j+1) n=2*nth (j+2) n := by
  have t := (clear_iff _ _).mp g
  exact ⟨read (fun i p => t i (by omega)),read t⟩

theorem hit (p : n%2=0) : Double.Seven.Hits n ↔ ∃ j, Red j n := by
  constructor
  · rintro ⟨i,h⟩
    cases i with
    | zero => rw [nth] at h; omega
    | succ i => exact ⟨i,(red_iff _ _).mpr ⟨i,Nat.le_refl _,h⟩⟩
  · rintro ⟨j,h⟩
    obtain ⟨i,_,u⟩ := (red_iff _ _).mp h
    exact ⟨_,u⟩

theorem live (p : n%2=0) : LiveAt n ↔ ∀ j, 0<response j n ∧ response j n%2=0 := by
  constructor
  · intro h j
    rw [read (fun i _ => (h (i+1)).2)]
    have := (h (j+1)).1; constructor <;> omega
  · intro h i
    have g : ¬Red i n := by
      unfold Red
      rw [(h i).2,(h (i+1)).2]
      simp
    have a := (h i).1
    rw [(pair g).1] at a
    refine ⟨positive_before (j:=i+1) (by omega) (by omega),?_⟩
    cases i with
    | zero => exact p
    | succ i => exact (clear_iff _ _).mp g i (by omega)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer
