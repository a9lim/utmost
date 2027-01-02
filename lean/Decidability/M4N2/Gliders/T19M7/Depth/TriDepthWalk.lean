import Decidability.M4N2.Gliders.T19M7.Depth.TriDepth

/-!
# Discarding all but a fixed prefix after every T19 step

The bounded computation follows a prefix of each real configuration.
It only has to retain width d+1 to see any step witnessed at width d.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth

open W Result Joint Suffix Reverse
variable {x y z u v w a b c r s : W} {m n j k d l p q : Nat}

def Small (d x) := ∃ u v, Pre u x ∧ width u≤d ∧ Takes u v
def Run (n x) := ∃ y, Route Takes n x y
def Forever (x) := ∀ n, Run n x
def Blocked (d n x) := ∀ j, j<n → ∀ y, Route Takes j x y → Small d y
def Thin (d x) := ∀ n, Blocked d n x

theorem Small.step (p : Small d x) : ∃ y, Takes x y := by
  obtain ⟨_,_,⟨a,rfl⟩,_,f⟩ := p
  obtain ⟨_,_,g⟩ := lift f a
  exact ⟨_,g⟩

theorem Small.widen (p : Small d x) (g : d≤k) : Small k x := by
  obtain ⟨_,_,a,b,c⟩ := p
  exact ⟨_,_,a,Nat.le_trans b g,c⟩

theorem Small.extend (p : Small d x) (g : Pre x y) : Small d y := by
  obtain ⟨_,_,a,b,c⟩ := p
  exact ⟨_,_,a.thenPre g,b,c⟩

theorem Blocked.runs (h : Blocked d n x) : Run n x := by
  induction n with
  | zero => exact ⟨_,.done _⟩
  | succ n ih =>
    obtain ⟨y,f⟩ := ih (fun j l => h j (by omega))
    obtain ⟨z,t⟩ := (h n (by omega) _ f).step
    exact ⟨_,f.join (.one t)⟩

theorem Thin.forever (p : Thin d x) : Forever x := fun n => (p n).runs

theorem Forever.loop (h : Forever x) (f : Route Takes n x y) : Forever y := by
  intro j
  obtain ⟨z,g⟩ := h (n+j)
  exact ⟨_,g.cancel uniqueTakes f⟩

theorem Forever.no (h : Forever x) : ¬Accept x := by
  intro p
  induction p with
  | done g =>
    obtain ⟨y,r⟩ := h 1
    obtain ⟨v,f,_⟩ := r.first
    cases g.unique f
  | step t _ ih => exact ih (h.loop (.one t))

def next (x : W) : W := match play x with
 | nextW v => v
 | _ => e

theorem next_eq (p : Takes x y) : next x=y := by
  rw [next,(correct x).unique p]

def atK (k : Nat) (x : W) : Nat → W
 | 0 => takeW k x
 | n+1 => takeW k (next (atK k x n))

def Pass (x) := ∃ v, Takes x v
def Test (k n x) := ∀ j, j<n → Pass (atK k x j)

theorem atK.width_bound (k x n) : width (atK k x n)≤k+2 := by
  cases n <;> rw [atK] <;> exact (cut _ _).2.1

theorem atK.agree (h : atK k x n=atK k y j) (l) :
    atK k x (n+l)=atK k y (j+l) := by
  induction l with
  | zero => exact h
  | succ l ih => rw [←Nat.add_assoc,←Nat.add_assoc,atK,atK,ih]

theorem Test.project (h : Test k n x) (p : Route Takes n x y) : Pre (atK k x n) y := by
  induction n generalizing y with
  | zero => cases p.zero; exact (cut k x).1
  | succ n ih =>
    obtain ⟨w,a,b⟩ := p.split
    obtain ⟨z,f,t⟩ := b.first
    cases t.zero
    obtain ⟨u,d⟩ := h n (by omega)
    obtain ⟨s,rfl⟩ := ih (fun j l => h j (by omega)) a
    obtain ⟨_,_,g⟩ := lift d s
    cases uniqueTakes g f
    rw [atK,next_eq d]
    exact (cut k u).1.thenPre ⟨_,rfl⟩

theorem Test.lower (h : Test k n x) : Blocked (k+2) n x := by
  intro j l y p
  obtain ⟨_,a⟩ := h _ l
  have t : Test k j x := fun i b => h i (by omega)
  exact ⟨_,_,t.project p,atK.width_bound _ _ _,a⟩

def Enough (k : Nat) (u x : W) := Pre u x ∧ (u=x ∨ k≤width u)

theorem Enough.cut (k x) : Enough k (takeW k x) x :=
  ⟨(Depth.cut k x).1,(Depth.cut k x).2.2⟩

theorem Enough.take (h : Enough k u x) : Enough k (takeW k u) x := by
  obtain ⟨p,h⟩ := h
  obtain ⟨f,_,e⟩ := Depth.cut k u
  refine ⟨f.thenPre p,?_⟩
  rcases e with t|e
  · rwa [t]
  exact .inr e

theorem Enough.one (h : Enough (d+1) u x) (t : Small d x) (f : Takes x y) :
    Pass u ∧ Enough (d+1) (next u) y := by
  obtain ⟨b,e⟩ := h
  rcases e with rfl|l
  · exact ⟨⟨_,f⟩,by rw [next_eq f]; exact ⟨Pre.self _,.inl rfl⟩⟩
  obtain ⟨a,z,p,h,g⟩ := t
  obtain ⟨v,rfl⟩ := p.pair b (by omega)
  obtain ⟨r,rfl⟩ := b
  obtain ⟨_,_,u⟩ := lift g v
  obtain ⟨_,_,w⟩ := lift u r
  cases uniqueTakes w f
  have t := nondecreasing g (show v≠e from fun e => by rw [e,cat_e] at l; omega) u
  rw [next_eq u]
  exact ⟨⟨_,u⟩,⟨_,rfl⟩,.inr (Nat.le_trans l t)⟩

theorem Blocked.project (h : Blocked d n x) (p : Route Takes n x y) :
    Enough (d+1) (atK (d+1) x n) y := by
  induction n generalizing y with
  | zero => cases p.zero; exact Enough.cut _ _
  | succ n ih =>
    obtain ⟨w,a,b⟩ := p.split
    obtain ⟨z,f,t⟩ := b.first
    cases t.zero
    have e := ih (fun j l => h j (by omega)) a
    exact (e.one (h n (by omega) _ a) f).2.take

theorem Blocked.upper (h : Blocked d n x) : Test (d+1) n x := by
  intro j l
  have a : Blocked d j x := fun i b => h i (by omega)
  obtain ⟨_,p⟩ := a.runs
  have s := h _ l _ p
  obtain ⟨_,f⟩ := s.step
  exact ((a.project p).one s f).1

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth
