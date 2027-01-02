import Decidability.M4N2.Gliders.T19M7.Gaps.TriSmallDrift

/-!
# A fixed number of low bits for M7

A productive program can run forever with all actual arguments of
width at most m precisely when the first m program bits suffice
for each successive restart.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

open Dependency

def Box (m : Nat) (f : Engine.Pair) :=
  ∀ ⦃y w⦄, Goes f (callT y,w) → width y ≤ m

theorem Box.after (p : Box m f) (t : Goes f g) : Box m g :=
  fun _ _ a => p (t.join a)

theorem Box.before (a : Hop (i e) (go v,s) g) (p : Box m g) : Box m (go v,s) := by
  intro y w h
  cases h with
  | more d t =>
    cases a.det d
    exact p t

theorem turns_box (p : Box m (go (exit (Block.zeros n x)),s)) :
    Box m (go (exit x),put I (2*n) s) := by
  induction n generalizing s with
  | zero => exact p
  | succ n ih =>
    rw [Nat.mul_succ,put_add]
    exact ih ((p.before (.turnD _ _)).before (.turnN _ _))

theorem Box.enter (p : Box m (After n s)) : Box m (Enter (wrap n s)) := by
  rw [Enter,wrap,put,← put_end]
  exact turns_box ((((p.before (.tickD (push (Block.zeros (n+1) e)) _)).before
    (.tickD _ _)).before (.turnN _ _)))

theorem Box.advance (p : Box m (Enter w)) (a : Space.probe w 0=some (I::s))
    (h : Advances s) : Box m (Enter s) := by
  obtain ⟨j,u,rfl⟩ := formed a h
  have t := (first_site a).last (.marker _ _)
  exact (p.after t).enter

theorem Box.go_score (p : Box m (go v,s)) (h : Blank (go v,s)) :
    score v ≤ m ∨ ∃ x, v=exit x ∧ Nonzero x ∧ width x ≤ m := by
  induction s generalizing v with
  | nil => exact (h v (Suffix.Run.nil _)).elim
  | cons a s ih =>
    have next {u} (t : Hop (i e) (go v,a::s) (go u,s)) (l : score v < score u) :
        score v ≤ m := by
      rcases ih (p.after t.trace) (t.trace.blank.mp h) with e|⟨x,rfl,_,e⟩
      · omega
      · rw [score] at l; omega
    cases v with
    | hit => exact (h _ (Engine.stopped _ _)).elim
    | nextW x =>
      left
      rcases bit a with rfl|rfl
      · exact next (.tickD _ _) (Budget.growth _)
      · exact next (.turnD _ _) (Nat.lt_succ_self _)
    | exit x =>
      rcases bit a with rfl|rfl
      · have d := (Hop.tickN (b:=i e) x s).trace
        refine .inr ⟨x,rfl,?_,p d⟩
        rintro k rfl
        exact (d.blank.mp h) _ ⟨_,zero_hit k,Engine.stopped _ _⟩
      · exact .inl (next (.turnN _ _) (Nat.lt_succ_self _))

theorem Blank.moves (h : Blank (Enter w)) : Advances w := by
  obtain ⟨_,_,p,_⟩ := forcesP h
  exact ⟨_,p⟩

theorem blank_move (h : Blank (Enter w)) (a : Space.probe w 0=some (I::s)) :
    Blank (Enter s) := fun _ p => h _ ((restart a).mpr p)

theorem Box.prefix (p : Box w.length (Enter (w++s))) (h : Blank (Enter (w++s))) :
    Advances w := by
  cases a : Space.probe w 0 with
  | none =>
    obtain ⟨v,r,t,_⟩ := on_failure a
    have d := Trace.eval r t s
    have b := Box.go_score (p.after d) (d.blank.mp h)
    have l := Budget.lower r t
    rw [initialScore] at l
    split at l
    · rcases b with b|⟨x,rfl,_,e⟩
      · exfalso; omega
      · rw [score] at l; exfalso; omega
    · rename_i g
      rcases b with b|⟨x,rfl,c,e⟩
      · exfalso; omega
      rw [all_turns g,bar] at r
      rcases natCases w.length with ⟨j,f⟩|⟨j,f⟩
      · rw [Full,f,Cross.turns] at r
        cases r
        exact (c _ rfl).elim
      · rw [Full,f,Cross.turn_odd] at r
        cases r
  | some v =>
    obtain ⟨z,t⟩ := Blank.moves h
    rw [Space.probe,put,List.append_nil] at a
    rw [Sister.local_call a s] at t
    cases v with
    | nil =>
      have u := Space.prefix_cost _ a
      rw [List.length_nil] at u; exfalso; omega
    | cons b y =>
      rw [List.cons_append] at t
      cases (List.cons.inj (Option.some.inj t)).1
      exact ⟨_,by rw [Space.probe,put,List.append_nil,a]⟩

theorem Box.low (p : Box m (Enter w)) (h : Blank (Enter w)) :
    Advances (w.take m) := by
  by_cases a : w.length≤m
  · rw [List.take_of_length_le a]; exact Blank.moves h
  · apply Box.prefix (s:=w.drop m)
    · rw [List.length_take,Nat.min_eq_left (by omega),List.take_append_drop]
      exact p
    · rw [List.take_append_drop]; exact h

def Keeps (m : Nat) (w : Word) : Prop :=
  ∀ ⦃j t⦄, March j w t → Advances (t.take m)

theorem Box.keeps (p : Box m (Enter w)) (h : Blank (Enter w)) : Keeps m w := by
  intro j u g
  induction g with
  | done => exact p.low h
  | more a _ ih =>
    have t := blank_move h a
    exact ih (p.advance a (Blank.moves t)) t

theorem Advances.expand (p : Advances w) (s : Word) : Advances (w++s) := by
  obtain ⟨v,a⟩ := p
  rw [Space.probe,put,List.append_nil] at a
  exact ⟨v++s,Sister.local_call a s⟩

theorem take_adv (p : Advances (w.take m)) : Advances w := by
  have t := Advances.expand p (w.drop m)
  rwa [List.take_append_drop] at t

theorem Keeps.adv (h : Keeps m w) : Advances w := take_adv (h (.done _))

theorem Keeps.later (h : Keeps m w) (a : Space.probe w 0=some (I::s)) : Keeps m s :=
  fun _ _ g => h (.more a g)

theorem tail_advance (h : Keeps m (w++s)) (a : Space.probe w 0=some (I::p))
    (l : m≤w.length ∨ s=[]) :
    Advances p ∧ Keeps m (p++s) := by
  have g : Space.probe (w++s) 0=some (I::(p++s)) := by
    rw [Space.probe,put,List.append_nil] at a
    exact Sister.local_call a s
  have t := h.later g
  refine ⟨?_,t⟩
  rcases l with b|rfl
  · have := size a
    have d := t (.done _)
    rw [List.take_append_of_le_length (by omega)] at d
    exact take_adv d
  · rw [List.append_nil] at t
    exact t.adv

theorem compare_path {t : Engine.Pair} (g : Goes f h) (d : Goes (extendPair f w) t) :
    (∃ z, Goes f z ∧ Goes z h ∧ t=extendPair z w) ∨ Goes (extendPair h w) t := by
  induction g with
  | same => exact .inr d
  | @more f r h a _ ih =>
    cases d with
    | same => exact .inl ⟨_,.same _,.more a (by assumption),rfl⟩
    | more b d =>
      have e : Hop (i e) (extendPair f w) (extendPair r w) := a.append w
      cases e.det b
      rcases ih d with ⟨_,t,u,rfl⟩|t
      · exact .inl ⟨_,.more a t,u,rfl⟩
      · exact .inr t

theorem travel_box (a : Goes (Enter w) (Site n p)) (l : (wrap n p).length≤m+1)
    (d : Goes (Enter (w++s)) (callT x,q)) :
    width x≤m ∨ Goes (Enter (wrap n p++s)) (callT x,q) := by
  rcases compare_path (w:=s) a d with ⟨⟨t,v⟩,b,r,u⟩|u
  · obtain ⟨rfl,_⟩ := Prod.mk.inj u
    have e : v≠[] := by rintro rfl; cases b.no_empty
    have h : total (callT x,v) ≤ total (Site n p) := r.mono
    rw [measure] at h
    change width x+1+v.length ≤ _ at h
    have := List.length_pos_iff.mpr e
    left; omega
  · change Goes (Site n (p++s)) (callT x,q) at u
    cases u with
    | same =>
      have g : p≠[] := by rintro rfl; cases a.no_empty
      have := List.length_pos_iff.mpr g
      left; simp only [wrap_length,width,width_zero] at *; omega
    | more b r =>
      cases b
      right
      rw [wrap,Control.put_append]
      exact (Travel.init n (p++s)).join r

theorem Keeps.split (h : Keeps m w) (d : Goes (Enter w) (callT x,q)) :
    width x≤m ∨ ∃ u, u.length=w.length+1 ∧ Keeps m u ∧ Goes (Enter u) (callT x,q) := by
  obtain ⟨r,a⟩ := h (.done _)
  have f : (w.take m).length≤m := by simp; omega
  have b : m≤(w.take m).length ∨ w.drop m=[] := by
    by_cases v : m ≤ w.length
    · exact .inl (by simp [v])
    · exact .inr (List.drop_eq_nil_of_le (by omega))
  have g : Keeps m (w.take m++w.drop m) := by rwa [List.take_append_drop]
  have z : Goes (Enter (w.take m++w.drop m)) (callT x,q) := by rwa [List.take_append_drop]
  obtain ⟨c,r'⟩ := tail_advance g a b
  obtain ⟨n,s,rfl⟩ := formed a c
  have l := size a
  rcases travel_box (m:=m) (first_site a) (by omega) z with t|t
  · exact .inl t
  · exact .inr ⟨_,by simp only [List.length_append,List.length_drop,l,List.length_take]; omega,r',t⟩

theorem Keeps.bound (h : Keeps m w) (d : Goes (Enter w) (callT x,q)) : width x≤m := by
  generalize he : total (callT x,q)-w.length=k
  induction k using Nat.strongRecOn generalizing w with
  | _ k ih =>
    rcases h.split d with t|⟨s,a,b,c⟩
    · exact t
    · have u : 1 + w.length ≤ total (callT x,q) := d.mono
      exact ih _ (by omega) b c rfl

theorem Keeps.box (h : Keeps m w) : Box m (Enter w) := fun _ _ d => h.bound d

theorem always_sweep (p : Sweeps w m) : nth (m+1) (Double.Seven.start w)=0 := by
  induction p with
  | out a => exact (no_return _).mpr a
  | next a _ ih => rw [nth,(returned a).1,mi]; exact ih

theorem LiveAt.blank (p : LiveAt (Double.Seven.start w)) : Blank (Enter w) := by
  intro v t
  change Full w v at t
  by_cases a : v=hit
  · subst v
    obtain ⟨j,g⟩ := Double.Seven.accept ((Joint.m7 w).mp ((Suffix.Run.hit_iff t).mpr rfl))
    have := (p j).2; omega
  · have e := always_sweep (sweep_of_result t a)
    have := (p ((score v - initialScore w)+1)).1
    exact (Nat.ne_of_gt this) e

theorem Blank.live (p : Blank (Enter w)) : LiveAt (Double.Seven.start w) := by
  intro j
  induction j generalizing w with
  | zero =>
    obtain ⟨r,a⟩ := Blank.moves p
    have d : March 1 w r := .more a (.done _)
    exact ⟨d.pos,d.safe 0 (by decide)⟩
  | succ j ih =>
    obtain ⟨r,a⟩ := Blank.moves p
    rw [nth,(returned a).1,mi]
    exact ih (blank_move p a)

theorem Keeps.live (p : Keeps m w) : LiveAt (Double.Seven.start w) := by
  intro j
  induction j generalizing w with
  | zero =>
    obtain ⟨r,a⟩ := p.adv
    have d : March 1 w r := .more a (.done _)
    exact ⟨d.pos,d.safe 0 (by decide)⟩
  | succ j ih =>
    obtain ⟨r,a⟩ := p.adv
    rw [nth,(returned a).1,mi]
    exact ih (p.later a)

theorem keeps_iff (m w) : Keeps m w ↔ Blank (Enter w) ∧ Box m (Enter w) :=
  ⟨fun p => ⟨p.live.blank,p.box⟩,fun p => p.2.keeps p.1⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
