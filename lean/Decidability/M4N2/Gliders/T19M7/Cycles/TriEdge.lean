import Decidability.M4N2.Gliders.T19M7.Cycles.TriFold

/-!
# Active calls of the M7 interpreter

The label of each edge is the number of bits left pending by the
parent when the child is called. A first call leaves two bits, a
second call leaves either none or one turn.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Dependency

open W Result Joint Suffix Budget Tiles.Golden.TriPos

inductive Edge : W → Nat → W → Prop where
 | zero (x : W) : Edge (o x) 2 x
 | one (x : W) : Edge (i x) 2 x
 | laterO {x y : W} : PCall x (exit y) → Edge (o x) 0 (i y)
 | laterI {x y : W} : PCall x (nextW y) → Edge (i x) 1 y

inductive Path : W → Nat → W → Prop where
 | same (x : W) : Path x 0 x
 | step {x y z : W} {m n : Nat} :
     Edge x m y → Path y n z → Path x (m+n) z

variable {x a b y z r : W} {v u : Tri.Result} {m n j k : Nat}

theorem Edge.le (g : Edge x m y) : width x ≤ width y + m := by
  cases g with
  | zero | one => exact Nat.le_refl _
  | laterO f | laterI f =>
    have := call_score f (by simp)
    simp only [score,width] at *; omega

theorem Path.le (g : Path x m y) : width x ≤ width y + m := by
  induction g with
  | same => omega
  | step h _ ih => have := h.le; omega

theorem Path.trans (p : Path x m y) (q : Path y n z) : Path x (m+n) z := by
  induction p with
  | same => rw [Nat.zero_add]; exact q
  | step h _ ih => rw [Nat.add_assoc]; exact .step h (ih q)

def Dep (y x : W) := ∃ k, Edge x k y

theorem finite (g : PCall x v) : Acc Dep x := by
  induction g with
  | endWord | marker => constructor; rintro _ ⟨_,f⟩; cases f
  | zeroEnd p ih | zeroMore p ih | oneEnd p ih | oneExit p ih =>
    constructor
    rintro y ⟨_,f⟩
    cases f
    · exact ih
    · rename_i q; cases p.unique q
  | zeroExit p _ ih1 ih2 | oneMore p _ ih1 ih2 =>
    constructor
    rintro y ⟨_,f⟩
    cases f
    · exact ih1
    · rename_i q; cases p.unique q; exact ih2

theorem converse (g : Acc Dep x) : ∃ v, PCall x v := by
  induction g with
  | intro x _ ih =>
    cases x with
    | e => exact ⟨_,.endWord⟩
    | t x => exact ⟨_,.marker _⟩
    | o x =>
      obtain ⟨v,p⟩ := ih _ ⟨_,.zero _⟩
      cases v with
      | hit => exact ⟨_,.zeroEnd p⟩
      | nextW _ => exact ⟨_,.zeroMore p⟩
      | exit _ =>
        obtain ⟨v,q⟩ := ih _ ⟨_,.laterO p⟩
        exact ⟨_,.zeroExit p q⟩
    | i x =>
      obtain ⟨v,p⟩ := ih _ ⟨_,.one _⟩
      cases v with
      | hit => exact ⟨_,.oneEnd p⟩
      | nextW _ =>
        obtain ⟨v,q⟩ := ih _ ⟨_,.laterI p⟩
        exact ⟨_,.oneMore p q⟩
      | exit _ => exact ⟨_,.oneExit p⟩

theorem path_split (g : Path x m z) :
    (x=z ∧ m=0) ∨ ∃ y a b, Edge x a y ∧ Path y b z ∧ m=a+b := by
  cases g with
  | same => exact .inl ⟨rfl,rfl⟩
  | step p q => exact .inr ⟨_,_,_,p,q,rfl⟩

theorem cycle (p : Path x m x) (t : 0 < m) : ¬ PCall x v := by
  intro g
  have d := finite g
  clear g
  induction d with
  | intro x _ ih =>
    rcases path_split p with ⟨_,e⟩|⟨y,a,b,u,h,e⟩
    · omega
    · apply ih y ⟨_,u⟩
      rw [e,Nat.add_comm]
      exact h.trans (.step u (.same _))

theorem costZero (g : Path x 0 z) :
    x=z ∨ ∃ a b, x=o a ∧ PCall a (exit b) ∧ z=i b := by
  rcases path_split g with ⟨e,_⟩|⟨y,a,b,u,h,e⟩
  · exact .inl e
  cases u with
  | one | zero | laterI => exfalso; omega
  | laterO q =>
    rcases path_split h with ⟨rfl,_⟩|⟨_,_,_,f,_,_⟩
    · exact .inr ⟨_,_,rfl,q,rfl⟩
    · cases f <;> exfalso <;> omega

theorem once (p : Path (i x) 1 y) : ∃ z, PCall x (nextW z) ∧ Path z 0 y := by
  rcases path_split p with ⟨_,e⟩|⟨z,a,b,h,g,e⟩
  · contradiction
  cases h with
  | one => exfalso; omega
  | laterI q =>
    obtain rfl : b=0 := by omega
    exact ⟨_,q,g⟩

theorem one_iff (x : W) : Path (i x) 1 (i x) ↔ Short.Around x := by
  constructor
  · intro p
    obtain ⟨z,g,h⟩ := once p
    rcases costZero h with rfl|⟨u,v,rfl,q,f⟩
    · exact .inl g
    · cases f; exact .inr ⟨_,g,q⟩
  · rintro (p|⟨y,p,q⟩)
    · exact .step (.laterI p) (.same _)
    · exact .step (.laterI p) (.step (.laterO q) (.same _))

def checkOne : W → Bool
 | .i x => Short.test x
 | .o y =>
    match Short.limited y with
    | .exit x => decide (Short.limited x = nextW (o y))
    | _ => false
 | _ => false

theorem viaZero (y : W) :
    Path (o y) 1 (o y) ↔ ∃ x, PCall y (exit x) ∧ PCall x (nextW (o y)) := by
  constructor
  · intro p
    rcases path_split p with ⟨_,d⟩|⟨z,a,b,h,g,e⟩
    · contradiction
    cases h with
    | zero => exfalso; omega
    | laterO q =>
      obtain rfl : b=1 := by omega
      obtain ⟨v,f,u⟩ := once g
      rcases costZero u with rfl|⟨_,_,_,_,h⟩
      · exact ⟨_,q,f⟩
      · contradiction
  · rintro ⟨_,p,q⟩
    exact .step (.laterO p) (.step (.laterI q) (.same _))

theorem checkOne_iff (w : W) : checkOne w = true ↔ Path w 1 w := by
  cases w with
  | i x => exact (Short.test_iff _).trans (one_iff _).symm
  | e | t _ =>
    constructor
    · intro; contradiction
    · intro p
      rcases path_split p with ⟨_,e⟩|⟨_,_,_,g,_⟩
      · contradiction
      · cases g
  | o y =>
    rw [viaZero,checkOne]
    constructor
    · split <;> simp
      rename_i x h
      intro q
      exact ⟨_,Short.always h (by simp),Short.always q (by simp)⟩
    · rintro ⟨_,p,q⟩
      obtain ⟨f,g⟩ := Short.couple q p
      rw [g]; simp [f]

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Dependency
