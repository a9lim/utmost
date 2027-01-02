import Decidability.M4N2.Gliders.T19M7.Shared.T19Ready

/-!
# Transferring the level invariant of M7 to T19

A successful T19 call can be replayed using finitely many explicit
zeros, then any additional padding. These finite computations use
the same inner operation as M7.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Difference.Transfer

open Control (put_append)
open Utmost Program Blocks Invariant Small
open Decidability.M4N2.CDScan (zeros ones zeros_add zeros_unique)
open Sister (frame)
open Watched (Ready fixed_ready ready_one)
open Common (NeedExtra)

variable {s i j k l r n m a : Nat} {w x y z u v t : Word}

def Full (w : Word) : Prop :=
  ∃ k, ∀ n, k ≤ n → M7.Level 3 (frame (w ++ put O n []))

def Good (x : Word) : Prop := ∃ w, x = e w ∧ Full w

theorem Good.par (h : Good x) : parity x = I := by
  obtain ⟨_,rfl,_⟩ := h
  exact parity_edges _ _

theorem Good.full (h : Good (e w)) : Full w := by
  obtain ⟨_,g,f⟩ := h
  rw [edges_inj g]
  exact f

theorem Full.pad (h : Full w) (i : Nat) : Full (put I i w) := by
  obtain ⟨k,p⟩ := h
  refine ⟨k,fun n le => ?_⟩
  rw [put_append,← Sister.shift]
  exact (p n le).shift _

theorem Good.pad (h : Good x) (i : Nat) : Good (put O i x) := by
  obtain ⟨w,rfl,g⟩ := h
  exact ⟨_,(repeatBit _ _ _).symm,g.pad i⟩

theorem Full.eval (p : Full w) (h : J w (some y)) : Full y := by
  obtain ⟨k,a⟩ := p
  obtain ⟨i,e,d⟩ := Space.one h y rfl
  refine ⟨k,fun n ge => ?_⟩
  have t := a (i+n) (by omega)
  have f : Space.probe (w ++ put O (i+n) []) 0 = some (y ++ put O n []) := by
    rw [Space.probe,put,List.append_nil, List.length_append,length_put,List.length_nil,
      put_add]
    exact d _ (by omega) _
  have g := (Sister.bridge _ _).mpr ⟨_,f,rfl⟩
  exact (M7.Raise.lift (M7.raise_all _) g (Nat.le_refl _) t).lower (by decide)

theorem Good.eval (p : Good x) (h : T x (some y)) : Good y := by
  obtain ⟨w,b,rfl,r,g⟩ := decode h p.par
  cases b with
  | none => contradiction
  | some v =>
    cases r
    exact ⟨v,rfl,p.full.eval g⟩

theorem drop (p : M7.Level 3 (zeros n (O :: O :: x))) : M7.Level 3 (O :: O :: x) := by
  induction n with
  | zero => exact p
  | succ n ih =>
    apply ih
    obtain ⟨k,b,i,j,t,e,g,_⟩ := p
    have d := (List.cons.inj e).2
    cases k with
    | zero => cases n <;> cases d
    | succ k =>
      cases k with
      | zero => cases n with
        | zero => cases d
        | succ n => cases n <;> cases d
      | succ k =>
        exact ⟨_,_,_,_,_,d,g,fun _ e => False.elim (Nat.succ_ne_zero _ e)⟩

theorem Good.trim (p : Good (put O n (O :: x))) : Good (O :: x) := by
  have t := p.par
  rw [parity_put] at t
  rcases read t with h | ⟨w,g⟩
  · contradiction
  rw [g,← repeatBit] at p
  obtain ⟨l,a⟩ := p.full
  refine ⟨w,g,l,fun m ge => ?_⟩
  have q := a m ge
  rw [put_append,← Sister.shift] at q
  cases w with
  | nil => cases g
  | cons c w =>
    rcases bit c with rfl | rfl
    · cases g
    · exact drop q

theorem Good.fixed (p : Good (three s 0 i j v)) : Good (Small.fixed i j (toggle v)) := by
  have g : Good (three 0 0 i j v) := by
    rw [three,put,← put_end] at p
    exact Good.trim (n := 2*s) p
  have h : T (three 0 0 i j v) (some (O :: Small.fixed i j (toggle v))) := by
    rw [zero_case,zero_layer]
    rfl
  exact Good.trim (n := 1) (g.eval h)

theorem no_long (p : Good (special s i (gap (2*(a+1)) v))) : False := by
  have h := p.par
  rw [special_parity] at h
  have hv := parity_gap _ _ h
  obtain ⟨w,g⟩ : ∃ w, e w = I :: v := by
    rcases read hv with rfl | ⟨u,rfl⟩
    · exact ⟨[],rfl⟩
    · exact ⟨O :: u,rfl⟩
  rw [← Narrow.translate s i (a+1) g] at p
  obtain ⟨k,t⟩ := p.full
  have q := t k (Nat.le_refl _)
  rw [Narrow.body,T19.even,T19.odd,T19.odd,gap,gap,gap,put_append,put_append,
    List.cons_append,put_append,List.cons_append,put_append,List.cons_append] at q
  rw [frame,Sister.flip_i,Sister.flip_o] at q
  change M7.Level 3 (zeros (2*s+2)
    (ones 4 (O :: Sister.flip (put O (2*i+1)
      (I :: O :: I :: (put I (2*(a+1)+1) w ++ put O k [])))))) at q
  rw [Sister.flip_o] at q
  exact q.mark.last (by decide) rfl rfl _ rfl

def Check : Prop :=
  ∀ s i v, parity v = O → ∀ n,
    Small.D (n+1) (special s i (I :: v)) ∧ (NeedExtra s i → E n (special s i (I :: v)))

def StableAt (n : Nat) : Prop :=
  ∀ w, Good w → Has Tight w → Ready w → Small.D n w

theorem on_odd (p : Good (special s i (gap (2*a+1) v))) (ih : StableAt n) :
    Small.D (n+1) (special s i (gap (2*a+1) v)) ∧ E n (special s i (gap (2*a+1) v)) := by
  let w := put O (2*(a+1)) (delta v)
  have f : T (special s i (gap (2*a+1) v)) = layer s (val (three 0 i 1 0 w)) := by
    have d : T (O :: gap (2*a+1) v) = val (mark w) := by
      have z := base (a+1) v
      rw [Nat.mul_succ] at z
      exact z
    have q : T (mark w) = val (mark (pairBlock 0 w)) := push_direct 0 w
    rw [special,short,d,pow_val,q,zeros_val,pow_val]
    rw [show T (put O 2 (mark (pairBlock 0 w))) = _ from push_direct 1 _,zeros_val,layer_even 0]
    rfl
  have g : Has Tight (special s i (gap (2*a+1) v)) := fixed_tight _ _ _
  cases s with
  | zero =>
    rw [zero_layer] at f
    have d : T (special 0 i (gap (2*a+1) v)) (some (O :: three 0 i 1 0 w)) := by rw [f]; rfl
    exact ⟨d_more d (d_even n 1 _),.inr ⟨_,d,ih _ ((p.eval d).pad 1)
      ((preserve d g).pad 1) (ready_one i _)⟩⟩
  | succ s =>
    obtain ⟨y,d,b⟩ := Watched.lift s (Watched.one i 0 w)
    rw [← f] at d
    exact ⟨d_more d (ih _ (p.eval d) (preserve d g) b),.inr ⟨_,d,bound_flip b.bound n⟩⟩

theorem short_test (test : Check) (ih : StableAt n) (p : Good (special s i w)) :
    Small.D (n+1) (special s i w) ∧ (NeedExtra s i → E n (special s i w)) := by
  have h := p.par
  rw [special_parity] at h
  rcases Scan.split w with ⟨j,rfl⟩ | ⟨j,v,rfl⟩
  · rw [parity_put] at h
    contradiction
  rcases natCases j with ⟨a,rfl⟩ | ⟨a,rfl⟩
  · cases a with
    | zero => exact test s i v (parity_gap 0 _ h) n
    | succ a => exact (no_long p).elim
  · exact ⟨(on_odd p ih).1,fun _ => (on_odd p ih).2⟩

theorem direct_step (ih : StableAt n) (p : Good (three (s+1) (j+1) i l v))
    (h : Has Tight (three (s+1) (j+1) i l v)) :
    Small.D (n+1) (three (s+1) (j+1) i l v) ∧ E n (three (s+1) (j+1) i l v) := by
  obtain ⟨_,d,b⟩ := Watched.direct s j i l v
  exact ⟨d_more d (ih _ (p.eval d) (preserve d h) b),.inr ⟨_,d,bound_flip b.bound n⟩⟩

theorem fixed_tests (test : Check) (ih : StableAt n) (p : Good (Small.fixed s i v)) :
    Small.D (n+1) (Small.fixed s i v) ∧
      ((NeedExtra s i ∨ ∃ u, v = I :: u) → E n (Small.fixed s i v)) := by
  cases v with
  | nil =>
    have h := p.par
    rw [fixed_parity] at h
    contradiction
  | cons b t =>
    rcases bit b with rfl | rfl
    · have d := short_test (s := s) (i := i) (w := t) test ih p
      refine ⟨d.1,?_⟩
      rintro (f | ⟨_,e⟩)
      · exact d.2 f
      · cases e
    cases s with
    | zero =>
      have d : T (Small.fixed 0 i (I :: t)) (some (O :: intermediate 0 i 0 t)) := by
        change T (three 0 1 i 0 t) _
        rw [positive 0 0,zero_layer]
        rfl
      exact ⟨one_more _ 1 i 0 t,fun _ => .inr ⟨_,d,ih _ ((p.eval d).pad 1)
        ((preserve d (fixed_tight _ _ _)).pad 1) (ready_one i _)⟩⟩
    | succ s =>
      have q := direct_step (s := s) (j := 0) (i := i) (l := 0) (v := t) ih p
        (fixed_tight (s+1) i (I :: t))
      exact ⟨q.1,fun _ => q.2⟩

theorem stable_at (test : Check) (n : Nat) : StableAt n := by
  induction n with
  | zero => exact fun _ _ _ _ => ⟨_,.nil _⟩
  | succ n ih =>
    rintro w p a ⟨s,j,u,rfl,b⟩
    rcases a.get with ⟨m,y,e,i,v,rfl,l,t,rfl,_⟩ | ⟨i,v,e⟩
    · obtain ⟨q,g⟩ := zeros_eq e
      have j_eq : j = m := by omega
      subst m
      cases g
      cases s with
      | zero => exact one_more _ _ _ _ _
      | succ s =>
        cases j with
        | zero =>
          rcases b with e | e | ⟨e,c,j,v,g,f⟩
          · contradiction
          · contradiction
          obtain rfl : s = 0 := by omega
          rw [g] at p ⊢
          apply propagate
          apply (fixed_tests test ih (Good.fixed (s := 1) p)).2
          rcases f with f | ⟨t,rfl⟩
          · exact .inl f
          · exact .inr ⟨_,rfl⟩
        | succ j => exact (direct_step ih p a).1
    · rw [e] at p ⊢
      exact (fixed_tests test ih p).1

theorem enough_at (test : Check) (p : Good w) (a : Has Tight w) : ∃ z, T w z := by
  obtain ⟨k,u,rfl,h⟩ := a
  rcases natCases k with ⟨i,rfl⟩ | ⟨s,rfl⟩
  · exact ⟨_,T.even i (O :: u)⟩
  rcases h with ⟨j,u,rfl,i,w,rfl,l,t,rfl,h⟩ | ⟨i,v,rfl⟩
  · cases j with
    | zero =>
      obtain ⟨z,a⟩ := stable_at test s _ (Good.fixed (s := s) p)
          (fixed_tight _ _ _) (fixed_ready _ _ _)
      change ∃ z, T (three s 0 i l t) z
      rw [zero_case]
      exact ⟨_,z,.inr ⟨_,rfl,a⟩,rfl⟩
    | succ j =>
      apply Small.solved
      exact stable_at test 1 _ p ⟨_,_,rfl,.inl ⟨j+1,_,rfl,i,_,rfl,l,t,rfl,h⟩⟩
        ⟨s,j+1,_,rfl,.inr (.inl (by omega))⟩
  · exact Small.solved (stable_at test 1 _ p (fixed_tight s i v) (fixed_ready s i v))

theorem all_at (test : Check) (n : Nat) (p : Good w) (h : Has Tight w) :
    ∃ b, Repeat n w b ∧ ∀ z, b = some z → Good z ∧ Has Tight z := by
  induction n generalizing w with
  | zero => exact ⟨_,.nil _,by intro z e; cases e; exact ⟨p,h⟩⟩
  | succ n ih =>
    obtain ⟨b,t⟩ := enough_at test p h
    cases b with
    | none => exact ⟨_,.halt _ t,by intro z e; cases e⟩
    | some _ =>
      obtain ⟨_,q,c⟩ := ih (p.eval t) (preserve t h)
      exact ⟨_,.cons t q,c⟩

def strip : Nat → Word → Word
  | 0, x => x
  | n+1, x => I :: O :: strip n x

theorem strip_edge (r : Nat) (x : Word) :
    edges O (strip r x) = put I (2*r) (edges O x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [strip,edges,edges,ih,Nat.mul_succ,Nat.add_comm (2*r),put_add]
    rfl

abbrev start (r j : Nat) (x : Word) :=
  I :: O :: O :: strip r (O :: O :: I :: odd j (O :: I :: x))

theorem start_diff (r j : Nat) (h : e x = toggle v) :
    e (start r j x) = answer (push r 0 (put O (2*j) (I :: I :: I :: toggle v))) := by
  rw [start,e,edges,edges,edges,strip_edge]
  change answer (put I (2*r) (O :: O :: I :: e (odd j (O :: I :: x)))) = _
  rw [odd_edges]
  rw [← h]
  rfl

def Nice (w : Word) : Prop := ∃ i x, w = i :: I :: x

theorem nice (a : v = [] ∨ Data v) :
    ∃ x, e x = toggle v ∧ ∀ n, 2 ≤ n → Nice (Sister.flip (x ++ put O n [])) := by
  rcases a with rfl | d
  · refine ⟨[],rfl,?_⟩
    rintro (_|_|n) h
    · contradiction
    · contradiction
    · exact ⟨_,_,rfl⟩
  have b : ∀ w, (w = [] ∨ Data w) → ∃ t, e t = I :: w ∧ (t = [] ∨ ∃ u, t = O :: u) := by
    intro w a
    rcases read (show parity w = O from a.elim (fun h => h ▸ rfl) data_parity)
      with rfl | ⟨t,rfl⟩
    · exact ⟨[],rfl,.inl rfl⟩
    · exact ⟨O :: t,rfl,.inr ⟨_,rfl⟩⟩
  obtain ⟨i,w,rfl,a⟩ : ∃ i w, v = pairBlock i w ∧ (w = [] ∨ Data w) := by
    cases d with
    | one i => exact ⟨_,_,rfl,.inl rfl⟩
    | cons i h => exact ⟨_,_,rfl,.inr h⟩
  obtain ⟨t,h,g⟩ := b w a
  refine ⟨put O (2*i) (I :: t),?_,?_⟩
  · rw [← toggle_edges,repeatBit]
    change toggle (put O (2*i) (I :: e t)) = _
    rw [h]
  · intro n hn
    cases i with
    | zero =>
      rcases g with rfl | ⟨u,rfl⟩
      · cases n with
        | zero => contradiction
        | succ n => exact ⟨_,_,rfl⟩
      · exact ⟨_,_,rfl⟩
    | succ i => exact ⟨_,_,rfl⟩

theorem strip_frame (r : Nat) (x v : Word) :
    Sister.flip (strip (r+1) (O :: O :: I :: x) ++ v) =
      O :: M7.copies r (M7.A (Sister.flip (x ++ v))) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    exact congrArg (fun w => O :: I :: w) ih

theorem flip_run (j : Nat) (x v : Word) :
    Sister.flip (odd j (O :: I :: x) ++ v) =
      M7.oddRun j (M7.oddRun 0 (Sister.flip (x ++ v))) := by
  rw [odd,gap,put_append,Sister.flip_o]
  rfl

theorem mark_three (a b k : Nat) (r : ∀ t, w ≠ O :: O :: t) :
    M7.Level 3 (M7.oddPair 0 0 a b (M7.oddRun k w)) := by
  apply M7.Mark.frame
  have g : M7.Third (M7.oddRun k w) := ⟨_,_,rfl⟩
  refine ⟨fun _ => g,fun _ => .inl g,by omega,?_,by omega⟩
  intro _ _ u e
  cases k with
  | zero => exact r u (List.cons.inj (List.cons.inj e).2).2
  | succ k => cases e

theorem copies_head (k : Nat) (v : Word) : ∀ t, M7.copies k (M7.A v) ≠ O :: O :: t := by
  intro t h
  cases k <;> cases h

theorem start_level (r j : Nat) (p : Nice (Sister.flip (x ++ v))) :
    M7.Level 3 (frame (start r j x ++ v)) := by
  have guard : ∀ t, Sister.flip (x ++ v) ≠ O :: O :: t := by
    obtain ⟨b,y,g⟩ := p
    intro t h
    rw [g] at h
    cases h
  cases r with
  | zero =>
    change M7.Level 3 (CDScan.P (M7.B (Sister.flip (odd j (O :: I :: x) ++ v))))
    rw [flip_run]
    apply M7.Mark.frame (k := 0) (b := 1) (i := j) (j := 0)
    refine ⟨fun no => (Nat.succ_ne_zero 0 no).elim,fun _ => .inr ⟨rfl,rfl⟩,?_,
      fun _ no => (Nat.succ_ne_zero 0 no).elim,?_⟩
    · obtain ⟨b,u,g⟩ := p
      intro _ _ _ t h
      rw [g] at h
      cases h
    · intro _ _ _ t h
      exact guard (O :: t) h
  | succ r =>
    change M7.Level 3 (CDScan.P (I :: I :: Sister.flip
      (strip (r+1) (O :: O :: I :: odd j (O :: I :: x)) ++ v)))
    rw [strip_frame,flip_run]
    match r with
    | 0 => exact mark_three 1 j 0 guard
    | 1 => exact mark_three 0 1 j (w := M7.oddRun 0 _) (by intro t h; cases h)
    | 2 => exact mark_three 0 0 1 (w := M7.oddRun j _) (by intro t h; cases h)
    | k+3 => exact mark_three 0 0 0 (copies_head k _)

theorem start_good (r j : Nat) (h : v = [] ∨ Data v) :
    Good (answer (push r 0 (put O (2*j) (I :: I :: I :: toggle v)))) := by
  obtain ⟨x,g,p⟩ := nice h
  exact ⟨_,(start_diff r j g).symm,2,fun n le => start_level _ _ (p n le)⟩

theorem run_at (test : Check) (h : Test w) :
    ∃ b, T w b ∧ ∀ z, b = some z → Good z ∧ Has Tight z := by
  induction h with
  | core r d =>
    have f : ∀ j v, (v = [] ∨ Data v) → ∃ b, T (argT r 1 (O :: I :: pairBlock j v)) b ∧
        ∀ z, b = some z → Good z ∧ Has Tight z := by
      intro j v a
      exact ⟨_,core_value r j v,by intro z e; cases e; exact ⟨start_good r j a,initial r j v⟩⟩
    cases d with
    | one _ => exact f _ _ (.inl rfl)
    | cons _ d => exact f _ _ (.inr d)
  | front r s t ih =>
    obtain ⟨b,h,g⟩ := ih
    cases b with
    | none => exact ⟨_,.inner r s h,by intro z e; cases e⟩
    | some y =>
      obtain ⟨f,t⟩ := g y rfl
      obtain ⟨b,q,c⟩ := all_at test (r+1) (f.pad s) (t.pad s)
      refine ⟨_,.call r s h q,?_⟩
      intro z e
      cases b with
      | none => cases e
      | some x =>
        cases e
        exact ⟨(c x rfl).1.pad 1,(c x rfl).2.pad 1⟩

theorem check_total : Check ↔ Total .t19 := by
  constructor
  · intro test
    apply check_iff.mp
    intro w h
    obtain ⟨b,q,_⟩ := run_at test h
    exact ⟨b,q⟩
  · intro h s i v p n
    have d := boundary_iff.mpr h s i 0 v p n
    exact ⟨d.1,fun _ => d.2⟩

theorem short_end (s i : Nat) : T (special s i [I]) none := by
  rw [special,short]
  have z : T [O,I] none := T.last 0 0
  have p {m} {f : Values} (h : f none) : pow m f none := .inl ⟨h,rfl⟩
  have g {m} {f : Values} (h : f none) : Blocks.zeros m f none := ⟨_,h,rfl⟩
  exact g (p (g (p (g (p (g (p z)))))))

/-- The same words as Common.Tests for M7. -/
def Seeds : Prop :=
  ∀ s i x n, Depth (n+1) (chunk 0 (Common.seed s i x)) ∧
    (NeedExtra s i → T19.Extra n (chunk 0 (Common.seed s i x)))

theorem seeds_iff : Seeds ↔ Total .t19 := by
  constructor
  · intro test
    apply check_total.mp
    intro s i v q n
    rcases read q with rfl | ⟨w,rfl⟩
    · exact ⟨⟨_,.halt _ (short_end s i)⟩,fun _ => .inl (short_end s i)⟩
    obtain ⟨d,r⟩ := test s i w n
    have e : Difference.e (Common.seed s i w) = special s i (I :: edges O w) :=
      Narrow.translate s i 0 (w := O :: w) rfl
    rw [← e]
    exact ⟨Narrow.depth d,fun t => Narrow.extra (r t)⟩
  · intro h s i x n
    rw [Common.crossing]
    have d := narrow_iff.mpr h s i _ (Common.eligible x) n
    exact ⟨d.1,fun _ => d.2⟩

theorem decided_of_seeds (h : Seeds) :
    MachineDecidedBy (TM.ofCode 4 2 3854597411) (decider (seeds_iff.mp h)) :=
  code_decided _

end Decidability.M4N2.Gliders.Scan.T19.Power.Difference.Transfer
