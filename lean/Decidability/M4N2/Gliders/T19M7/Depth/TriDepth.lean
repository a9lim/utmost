import Decidability.M4N2.Gliders.T19M7.Settlement.TriBand
import Decidability.M4N2.Gliders.T19M7.Gaps.TriClipCheck

/-!
# Finite prefix tests for T19 data orbits

Clip at the first whole trit crossing a prescribed width.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth

open W Result Joint Suffix Reverse
variable {x y z u v w a b c r s : W} {m n j k d l p q : Nat}

def Pre (u x : W) := ∃ v, x=cat u v

theorem Pre.self (x) : Pre x x := ⟨e,(cat_e x).symm⟩
theorem Pre.empty (x) : Pre e x := ⟨x,rfl⟩

theorem Pre.thenPre (h : Pre u v) (g : Pre v w) : Pre u w := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨_,assoc _ _ _⟩

theorem Pre.le (h : Pre u v) : width u≤width v := by
  obtain ⟨a,rfl⟩ := h
  rw [width_cat]; omega

theorem Pre.pair (h : Pre u x) (g : Pre v x) (l : width u≤width v) : Pre u v := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,g⟩ := g
  induction u generalizing v with
  | e => exact Pre.empty v
  | o u ih | i u ih | t u ih =>
    cases v <;> simp only [cat,width] at g l <;> first | contradiction | omega | skip
    all_goals
      injection g with h
      obtain ⟨w,rfl⟩ := ih (by omega) h
      exact ⟨_,rfl⟩

def takeW : Nat → W → W
 | 0,_ => e
 | _+1,e => e
 | n+1,o x => o (takeW (n-1) x)
 | n+1,i x => i (takeW (n-1) x)
 | n+1,t x => t (takeW (n-2) x)
termination_by structural _ x => x

theorem cut (m x) : Pre (takeW m x) x ∧ width (takeW m x)≤m+2 ∧
    (takeW m x=x ∨ m≤width (takeW m x)) := by
  induction x generalizing m with
  | e =>
    cases m <;> exact ⟨Pre.self e,Nat.zero_le _,.inl rfl⟩
  | o x ih | i x ih | t x ih =>
    cases m with
    | zero => exact ⟨Pre.empty _,Nat.zero_le _,.inr (Nat.zero_le _)⟩
    | succ m =>
      rw [takeW,width]
      first
      | obtain ⟨⟨a,f⟩,l,t⟩ := ih (m-1)
        refine ⟨⟨a,?_⟩,?_,?_⟩
        · rw [cat]; exact congrArg _ f
        · by_cases d : m≤1
          · rw [show m-1=0 by omega,takeW,width]; omega
          omega
        · rcases t with h|h
          · exact .inl (congrArg _ h)
          · exact .inr (by omega)
      | obtain ⟨⟨a,f⟩,l,t⟩ := ih (m-2)
        refine ⟨⟨a,?_⟩,?_,?_⟩
        · rw [cat]; exact congrArg _ f
        · by_cases d : m≤2
          · rw [show m-2=0 by omega,takeW,width]; omega
          omega
        · rcases t with h|h
          · exact .inl (congrArg _ h)
          · exact .inr (by omega)

def Mark : W → Prop
 | e => False
 | o x => Mark x
 | i _ | t _ => True

theorem Mark.shifted (h : Mark x) : Mark (shift x) ∧ width (shift x)=width x+1 := by
  induction x with
  | e => exact False.elim h
  | o x ih =>
    have t := (ih h).2
    exact ⟨True.intro,by change width (shift x)+2=width x+2+1; omega⟩
  | i x | t x => exact ⟨True.intro,rfl⟩

theorem Mark.ascended (h : Mark x) (k) :
    Mark (asc e k x) ∧ width (asc e k x)=width x+k := by
  induction k with
  | zero => exact ⟨h,rfl⟩
  | succ k ih =>
    rw [asc]
    exact ⟨ih.1.shifted.1,by rw [ih.1.shifted.2,ih.2,Nat.add_assoc]⟩

theorem Mark.keep (h : Mark x) (y) : Mark (cat x y) := by
  induction x with
  | e => exact False.elim h
  | o x ih => exact ih h
  | i x | t x => trivial

theorem Mark.last (h : Mark y) (x) : Mark (cat x y) := by
  induction x with
  | e => exact h
  | o x ih => exact ih
  | i x | t x => trivial

theorem moved (h : x≠e) : Mark (shift x) ∧ width x≤width (shift x) := by
  induction x with
  | e => contradiction
  | i x | t x => exact ⟨True.intro,Nat.le_succ _⟩
  | o x ih =>
    refine ⟨True.intro,?_⟩
    change width x+2≤width (shift x)+2
    by_cases c : x=e
    · subst x; exact Nat.le_refl _
    have := (ih c).2; omega

theorem carry_lower (h : x≠e) (k) : width x+k≤width (asc e k x)+1 := by
  cases k with
  | zero => exact Nat.le_succ _
  | succ k =>
    rw [Nat.add_comm k 1,asc_add]
    change width x+(1+k)≤width (asc e k (shift x))+1
    rw [((moved h).1.ascended k).2]
    have := (moved h).2; omega

theorem lift (p : Takes x y) (z) :
    ∃ k, width x+1=width y+k ∧ Takes (cat x z) (cat y (asc e k z)) := by
  obtain ⟨k,t,f⟩ := extend p (by simp)
  exact ⟨k,t,f _ _⟩

theorem nondecreasing (p : Takes x y) (h : z≠e) (f : Takes (cat x z) w) :
    width (cat x z)≤width w := by
  obtain ⟨k,t,g⟩ := lift p z
  cases uniqueTakes g f
  rw [width_cat,width_cat]
  have := carry_lower h k
  omega

theorem route_lift (p : Route Takes n x y) :
    ∃ k, width x+n=width y+k ∧ ∀ z, Route Takes n (cat x z) (cat y (asc e k z)) := by
  induction p with
  | done => exact ⟨0,rfl,fun _ => .done _⟩
  | more d _ ih =>
    obtain ⟨m,l,f⟩ := extend d (by simp)
    obtain ⟨j,h,t⟩ := ih
    rw [score] at l
    exact ⟨m+j,by omega,fun z => by rw [asc_add]; exact .more (f e z) (t _)⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth
