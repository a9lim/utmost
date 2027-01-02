import Decidability.M4N2.Gliders.T19M7.Settlement.TriBand

/-!
# Searching the entire dependency graph of M7 at a given width

Only one child of a call can be on a cycle. Select it using a
bounded evaluation of the first call. Even if the bound is too
small for the actual answer, the omitted second edge cannot fit.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Dependency

open W Result Joint Suffix Budget Tiles.Golden.TriPos Reverse

variable {x a b y z r : W} {v u : Tri.Result} {m n j k : Nat}

def available (m : Nat) (x : W) :=
  if score (limited m x) ≤ m then limited m x else hit

theorem avail (d : v≠hit) : available m x=v ↔ PCall x v ∧ score v ≤ m := by
  unfold available
  constructor
  · split
    · rename_i h
      intro f
      exact ⟨ok f d,by rwa [←f]⟩
    · intro t; exact (d t.symm).elim
  · rintro ⟨p,h⟩
    rw [enough p d h,if_pos h]

def follow (m : Nat) : W → Option W
 | e | t _ => none
 | o x => match available m x with
     | hit => some x
     | exit y => if width (i y) ≤ m then some (i y) else none
     | nextW _ => none
 | i x => match available m x with
     | hit => some x
     | exit _ => none
     | nextW y => some y

def Silent (x : W) := ∀ v, ¬ PCall x v
def FitsEdge (m : Nat) (x y : W) := width x ≤ m ∧ width y ≤ m ∧ ∃ c, Edge x c y
def Chosen (m : Nat) (x y : W) := width x ≤ m ∧ follow m x = some y

theorem Silent.miss (d : Silent x) (m) : available m x=hit := by
  cases h : available m x with
  | hit => rfl
  | nextW | exit => exact (d _ ((avail (by simp)).mp h).1).elim

theorem chosen_fits (h : Chosen m x y) : FitsEdge m x y := by
  obtain ⟨l,h⟩ := h
  refine ⟨l,?_⟩
  cases x with
  | e | t => contradiction
  | o x =>
    rw [width] at l
    rw [follow] at h
    split at h
    · cases h; exact ⟨by omega,2,.zero _⟩
    · rename_i g
      split at h
      · cases h; exact ⟨by assumption,0,.laterO ((avail (by simp)).mp g).1⟩
      · contradiction
    · contradiction
  | i x =>
    rw [width] at l
    rw [follow] at h
    split at h
    · cases h; exact ⟨by omega,2,.one _⟩
    · contradiction
    · rename_i g
      cases h
      obtain ⟨p,a⟩ := (avail (by simp)).mp g
      exact ⟨a,1,.laterI p⟩

theorem fits_chosen (h : FitsEdge m x y) (d : Silent y) : Chosen m x y := by
  obtain ⟨l,t,c,p⟩ := h
  refine ⟨l,?_⟩
  cases p with
  | zero | one => rw [follow,d.miss]
  | laterO g =>
    rw [follow,(avail (by simp)).mpr ⟨g,by rw [width] at t; rw [score]; omega⟩]
    simp only [if_pos t]
  | laterI g => rw [follow,(avail (by simp)).mpr ⟨g,t⟩]

theorem path_of (p : Route (FitsEdge m) n x y) :
    ∃ k, Path x k y ∧ n+extra y ≤ 2*k+extra x := by
  induction p with
  | done => exact ⟨0,.same _,by omega⟩
  | more d _ ih =>
    obtain ⟨a,g⟩ := d.2.2
    have := progress g
    obtain ⟨k,t,l⟩ := ih
    exact ⟨a+k,.step g t,by omega⟩

theorem on_cycle (p : Route (FitsEdge m) (n+1) x x) : Silent x := by
  obtain ⟨k,g,l⟩ := path_of p
  exact fun _ => cycle g (by omega)

theorem Silent.back (h : Silent y) (d : FitsEdge m x y) : Silent x := by
  intro v t
  obtain ⟨_,u⟩ := converse ((finite t).inv d.2.2)
  exact h _ u

theorem forced (h : Silent y) (g : Route (FitsEdge m) n x y) :
    Silent x ∧ Route (Chosen m) n x y := by
  induction g with
  | done => exact ⟨h,.done _⟩
  | more d _ ih =>
    obtain ⟨u,t⟩ := ih h
    exact ⟨u.back d,.more (fits_chosen d u) t⟩

theorem fits_path (p : Route (Chosen m) n x y) : Route (FitsEdge m) n x y := by
  induction p with
  | done => exact .done _
  | more d _ ih => exact .more (chosen_fits d) ih

theorem exact_cycles (m n x) :
    Route (FitsEdge m) (n+1) x x ↔ Route (Chosen m) (n+1) x x :=
  ⟨fun p => (forced (on_cycle p) p).2,fits_path⟩

theorem bounded_edge (p : FitsEdge m x y) (d : m≤j) : FitsEdge j x y :=
  ⟨Nat.le_trans p.1 d,Nat.le_trans p.2.1 d,p.2.2⟩

theorem bounded_path (p : Route (FitsEdge m) n x y) (d : m≤j) :
    Route (FitsEdge j) n x y := by
  induction p with
  | done => exact .done _
  | more h _ ih => exact .more (bounded_edge h d) ih

theorem touches (p : Route (FitsEdge m) n x y) :
    (width x≤m-1 → Route (FitsEdge (m-1)) n x y) ∧ (n≠0 → width y≤m-1) ∨
    ∃ a b j k, n=j+(k+1) ∧ Route (FitsEdge m) j x a ∧
      FitsEdge m a b ∧ width b=m ∧ Route (FitsEdge m) k b y := by
  induction p with
  | done => exact .inl ⟨fun _ => .done _,fun h => False.elim (h rfl)⟩
  | @more x z y n t g ih =>
    by_cases h : width z=m
    · exact .inr ⟨_,_,0,n,by omega,.done _,t,h,g⟩
    have r : width z≤m-1 := Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne t.2.1 h)
    rcases ih with ⟨f,l⟩|⟨a,b,j,k,r,u,v,d,w⟩
    · left
      refine ⟨fun q => .more ⟨q,r,t.2.2⟩ (f r),?_⟩
      intro
      cases n with
      | zero => cases g.zero; exact r
      | succ => exact l (Nat.succ_ne_zero _)
    · exact .inr ⟨a,b,j+1,k,by omega,.more t u,v,d,w⟩

theorem peak (p : Route (FitsEdge m) (n+1) x x) :
    ∃ a b, width b ≤ m ∧ FitsEdge (width b) a b ∧
      Route (FitsEdge (width b)) n b a := by
  induction m with
  | zero =>
    obtain ⟨_,t,_⟩ := p.first
    obtain ⟨l,_,_,d⟩ := t
    cases d <;> rw [width] at l <;> exfalso <;> omega
  | succ m ih =>
    rcases touches p with ⟨f,l⟩|⟨a,b,j,k,t,d,g,h,r⟩
    · obtain ⟨_,_,v,q,u⟩ := ih (f (l (by omega)))
      exact ⟨_,_,by omega,q,u⟩
    · exact ⟨a,b,by omega,by rw [h]; exact g,by rw [h,show n=k+j by omega]; exact r.join d⟩

def Possible (x : W) := ∀ z, x≠t z

inductive StartPeak : W → W → Prop where
 | direct {x y : W} : PCall x (nextW y) → Possible y →
     width (i x) ≤ width y → StartPeak (i x) y
 | paired {x y : W} : PCall x (exit y) → Possible y →
     width (o x) ≤ width (i y) → StartPeak (o x) (i y)

theorem start_peak (a : FitsEdge (width y) x y) (d : Silent y) : StartPeak x y := by
  obtain ⟨l,_,_,e⟩ := a
  cases e with
  | zero | one => rw [width] at l; exfalso; omega
  | laterI g =>
    refine .direct g ?_ l
    rintro z rfl
    exact d _ (.marker _)
  | laterO g =>
    refine .paired g ?_ l
    rintro z rfl
    exact d _ (.oneMore (.marker _) (.marker _))

theorem StartPeak.fits (h : StartPeak x y) : FitsEdge (width y) x y := by
  cases h with
  | direct p _ l => exact ⟨l,Nat.le_refl _,_,.laterI p⟩
  | paired p _ l => exact ⟨l,Nat.le_refl _,_,.laterO p⟩

theorem via_peak (m n) :
    (∃ x, Route (FitsEdge m) (n+1) x x) ↔
    ∃ a b, width b≤m ∧ StartPeak a b ∧ Route (Chosen (width b)) n b a := by
  constructor
  · rintro ⟨_,p⟩
    obtain ⟨a,b,l,h,d⟩ := peak p
    have c := on_cycle (.more h d)
    exact ⟨_,_,l,start_peak h (forced c d).1, (forced c d).2⟩
  · rintro ⟨_,_,l,t,h⟩
    exact ⟨_,bounded_path (.more t.fits (fits_path h)) l⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Dependency
