import Decidability.M4N2.Gliders.T19M7.Gaps.TriChoice

/-!
# Width reached from an M7 prefix that reproduces itself

A repeating marker with period m can only enter actual trit calls
of width strictly below the length of its word plus m. Each traversal
hides a further m pending bits below the active computation.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

open Dependency

def Caught (f : Engine.Pair) := ∀ v, ¬ Goes f (go v,[])

theorem Caught.after (u : Caught f) (p : Goes f g) : Caught g :=
  fun _ h => u _ (p.join h)

def extendPair (f : Engine.Pair) (w : Word) : Engine.Pair := (f.1,f.2++w)

theorem unappend_one (p : Hop (i e) (extendPair f w) g) (d : Caught f) :
    ∃ r, Hop (i e) f r ∧ g=extendPair r w := by
  obtain ⟨r,s⟩ := f
  change Hop (i e) (r,s++w) g at p
  cases r with
  | callT x =>
    cases p with
    | zero => exact ⟨_,.zero _ _,rfl⟩
    | one => exact ⟨_,.one _ _,rfl⟩
    | marker => exact ⟨_,.marker _ _,rfl⟩
  | go v =>
    cases s with
    | nil => exact (d _ (.same _)).elim
    | cons j s =>
      rw [List.cons_append] at p
      cases p with
      | turnD => exact ⟨_,.turnD _ _,rfl⟩
      | turnN => exact ⟨_,.turnN _ _,rfl⟩
      | tickD => exact ⟨_,.tickD _ _,rfl⟩
      | tickN => exact ⟨_,.tickN _ _,rfl⟩

theorem unappend (p : Goes (extendPair f w) g) (d : Caught f) :
    ∃ r, Goes f r ∧ g=extendPair r w := by
  generalize he : extendPair f w=h at p
  induction p generalizing f with
  | same => exact ⟨_,.same _,he.symm⟩
  | more t _ ih =>
    cases he
    obtain ⟨y,a,rfl⟩ := unappend_one t d
    obtain ⟨z,l,r⟩ := ih (d.after a.trace) rfl
    exact ⟨_,.more a l,r⟩

theorem keep (p : Goes (t₁,s++w) (callT x,q)) (d : Caught (t₁,s)) :
    ∃ t, Goes (t₁,s) (callT x,t) ∧ q=t++w := by
  obtain ⟨⟨t,u⟩,a,f⟩ := unappend (f:=(t₁,s)) (w:=w) p d
  obtain ⟨rfl,z⟩ := Prod.mk.inj f
  exact ⟨_,a,z⟩

theorem arbitrarily (p : Goes (t₁,s) (t₁,s++w)) (d : w≠[]) (k) :
    ∃ t, Goes (t₁,s) (t₁,t) ∧ k ≤ t.length := by
  induction k with
  | zero => exact ⟨_,.same _,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨t,a,h⟩ := ih
    have := List.length_pos_iff.mpr d
    exact ⟨_,p.join (a.append _),by rw [List.length_append]; omega⟩

theorem caught (p : Goes (t₁,s) (t₁,s++w)) (d : w≠[]) : Caught (t₁,s) := by
  intro v g
  obtain ⟨t,a,l⟩ := arbitrarily p d (score v+1)
  have f : total (t₁,t) ≤ total (go v,[]) := by
    rcases a.aligned g with u|u
    · exact u.mono
    · exact Nat.le_of_eq (congrArg total u.finished)
  simp only [total,mass,List.length_nil] at f
  omega

structure LoopSite (n : Nat) (s p : Word) : Prop where
  positive : p≠[]
  go : Goes (Site n s) (Site n (s++p))

theorem LoopSite.endless (g : LoopSite n s p) : Caught (Site n s) :=
  caught g.go g.positive

theorem LoopSite.unfinished (g : LoopSite n s p) : s≠[] := by
  rintro rfl
  exact g.endless _ (Hop.marker _ _).trace

theorem LoopSite.bound (g : LoopSite n s p) (a : Goes (Site n s) (callT x,w)) :
    width x < (wrap n s).length+p.length := by
  generalize he : w.length=k
  induction k using Nat.strongRecOn generalizing w with
  | _ k ih =>
    rcases a.aligned g.go with t|t
    · have h : total (callT x,w) ≤ total (Site n (s++p)) := t.mono
      have j : wrap n (s++p)=wrap n s++p := by rw [wrap,wrap,Control.put_append]; rfl
      rw [measure,j,List.length_append] at h
      change width x+1+w.length ≤ _ at h
      have l : w≠[] := by
        rintro rfl
        exact g.unfinished (Prod.mk.inj a.no_empty).2
      have := List.length_pos_iff.mpr l
      omega
    · obtain ⟨r,f,rfl⟩ := keep t g.endless
      have := List.length_pos_iff.mpr g.positive
      rw [List.length_append] at he
      exact ih _ (by omega) f rfl

theorem Pump.silent (h : Pump x p) (d : p≠[]) : Silent x :=
  fun _ a => cycle (Trace.path h) (List.length_pos_iff.mpr d) a

theorem Pump.unique (h : Pump x p) (d : p≠[]) (t : Pump x q)
    (l : p.length=q.length) : p=q := by
  have b : Caught (callT x,[]) := caught (s:=[]) (w:=p) h d
  rcases Trace.aligned h t with a|a
  · obtain ⟨u,_,rfl⟩ := keep (s:=[]) (w:=p) a b
    rw [List.length_append] at l
    rw [List.length_eq_zero_iff.mp (by omega : u.length=0),List.nil_append]
  · obtain ⟨u,_,rfl⟩ := keep (s:=[]) (w:=q) a b
    rw [List.length_append] at l
    rw [List.length_eq_zero_iff.mp (by omega : u.length=0),List.nil_append]

open Reverse

def IsSelf (m : Nat) :=
  ∀ {x y n}, FitsEdge m x y → Route (FitsEdge m) n y x → x=y

def Within (m : Nat) (f : Engine.Pair) :=
  ∀ ⦃x w⦄, Goes f (callT x,w) → width x+2 ≤ m

theorem Within.remove (a : Within m (t₁,w++s)) : Within m (t₁,w) :=
  fun _ _ f => a (f.append s)

theorem LoopSite.within (g : LoopSite n s p) (l : (wrap n s).length+p.length+1 ≤ m) :
    Within m (Site n s) := by
  intro x w e'
  have := g.bound e'
  omega

theorem Within.width_visit (g : Within m f) (e' : Goes f (callT x,w))
    (d : Visit x y q) : width y ≤ m := by
  cases d with
  | here a =>
    have := g (e'.join (a.append w))
    omega
  | grouped a =>
    have := g (e'.join (a.append w))
    rw [width]; omega

theorem Within.path (g : Within m f) (e' : Goes f (callT x,w))
    (d : Visit x y q) (r : Path y j z) :
    ∃ k, Route (FitsEdge m) k y z := by
  induction r generalizing q with
  | same => exact ⟨_,.done _⟩
  | step t _ ih =>
    obtain ⟨_,_,a⟩ := visit t d
    obtain ⟨_,u⟩ := ih a
    have := g.width_visit e' d
    have := g.width_visit e' a
    exact ⟨_,.more ⟨by omega,by omega,_,t⟩ u⟩

theorem Within.self (g : Within m f) (e' : Goes f (callT x,w))
    (c : IsSelf m)
    (t : Pump x q) (h : q≠[]) : Spins x := by
  rcases path_split (Trace.path t) with ⟨_,f⟩|⟨y,a,_,d,r,_⟩
  · exact (h (List.length_eq_zero_iff.mp f)).elim
  have b : Visit x x [] := .here (.same _)
  obtain ⟨_,_,u⟩ := visit d b
  obtain ⟨k,p⟩ := g.path e' u r
  have := g.width_visit e' b
  have := g.width_visit e' u
  cases c ⟨by omega,by omega,_,d⟩ p
  generalize he : x=z at d
  cases d with
  | laterI p => exact spinDirect p

theorem spins_pump (p : Spins x) (m) : Pump x (bar m) := by
  induction m with
  | zero => exact .same _
  | succ m ih =>
    rw [bar_succ]
    exact Trace.join p (Trace.append ih [I])

theorem Pump.bar (p : Pump x q) (h : q≠[]) (t : Spins x) : q=Lap.bar q.length :=
  p.unique h (spins_pump t _) (bar_len _).symm

theorem no_zero (p : w=bar w.length) : O ∉ w := by
  suffices ∀ i, O ∉ bar i from p.symm ▸ this _
  intro i
  induction i with
  | zero => simp [bar,put]
  | succ i ih => rw [bar_succ]; simp [ih,show O≠I by decide]

theorem LoopSite.different (g : LoopSite n (s++[O]) (p++[I]))
    (l : Within m (Site n (s++[O])))
    (c : IsSelf m) : O ∉ p++[I] := by
  have d := g.go
  rw [← List.append_assoc] at d
  obtain ⟨x,h,t⟩ := cut d
  have a := (h.append [O]).last (.tickN _ _)
  have f : Pump x (I::p) := (Trace.dropTurn (p:=[]) t).join (a.append p)
  have b := l.self a c f (by simp)
  have := no_zero (f.bar (by simp) b)
  simpa only [List.mem_append,List.mem_cons,List.not_mem_nil,or_comm,
    show O≠I by decide,or_false,false_or] using this

theorem wrap_length (n s) : (wrap n s).length=2*n+3+s.length := by
  simp only [wrap,length_put,List.length_cons]; omega

theorem only_sites {s p : Word} (g : LoopSite n s p)
    (l : Within m (Site n s)) (c : IsSelf m) : O ∉ p := by
  have t := g.go
  rcases Space.last_cell s with rfl|⟨v,a,rfl⟩
  · exact (g.unfinished rfl).elim
  rcases Space.last_cell p with rfl|⟨u,b,rfl⟩
  · exact (g.positive rfl).elim
  rcases bit b with rfl|rfl
  · rw [← List.append_assoc] at t
    obtain ⟨rfl,d⟩ := stripzero t
    rw [List.append_assoc] at d
    have e : LoopSite n v (O::u) := ⟨by simp,d⟩
    exact (only_sites e l.remove c List.mem_cons_self).elim
  · rcases bit a with rfl|rfl
    · exact g.different l c
    · rw [← List.append_assoc] at t
      have d := Trace.dropTurn t
      rw [List.append_assoc] at d
      have e : LoopSite n v (I::u) := ⟨by simp,d⟩
      have h := only_sites e l.remove c
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,
        show O≠I by decide,or_false,false_or] at h ⊢
      exact h
termination_by s.length
decreasing_by all_goals simp_all

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
