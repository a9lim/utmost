import Decidability.M4N2.Gliders.T19M7.Words.T19Invariant

/-!
# Tests at the short boundary

All powers are finite runs with a stop allowed at any earlier step.
The second test inserts a zero after the first step.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Difference.Small

open Utmost Program Blocks Invariant

abbrev D (n : Nat) (w : Word) : Prop := ∃ z, Repeat n w z
def E (n : Nat) (w : Word) : Prop :=
  T w none ∨ ∃ y, T w (some y) ∧ D n (O :: y)

abbrev three (s j i l : Nat) (v : Word) : Word :=
  put O (2*s+1) (mark (pairBlock j (pairBlock i (pairBlock l v))))
abbrev special (s i : Nat) (v : Word) : Word :=
  put O (2*s+1) (mark (pairBlock 1 (pairBlock i (I :: O :: v))))

def Tests : Prop :=
  ∀ s i v, parity v = I → ∀ n, D (n+1) (special s i v) ∧ E n (special s i v)

variable {s i j k l r n : Nat} {w x y z u v t : Word} {b : Option Word}

theorem out_parity (h : T x (some y)) (p : parity x = I) : parity y = I := by
  obtain ⟨_,a,_,q,_⟩ := decode h p
  cases a with
  | none => contradiction
  | some _ => cases q; exact parity_edges _ _

theorem delta_parity (w : Word) : parity (delta w) = parity w := by
  cases w with
  | nil => rfl
  | cons i w =>
    rcases bit i with rfl | rfl <;> simp only [toggle,parity] <;>
      rcases bit (parity w) with eq | eq <;> rw [eq] <;> rfl

theorem parity_pair (i : Nat) (w : Word) : parity (pairBlock i w) = parity w := by
  rw [pairBlock,gap,parity_put,parity,parity]
  rcases bit (parity w) with eq | eq <;> rw [eq] <;> rfl

theorem three_parity (p : parity (three s j i l v) = I) : parity v = O := by
  rw [three,parity_put,mark,parity,parity,parity_pair,parity_pair,parity_pair] at p
  rcases bit (parity v) with e | e
  · exact e
  rw [e] at p; contradiction

theorem special_parity (s i : Nat) (v : Word) :
    parity (special s i v) = parity v := by
  rw [special,parity_put,mark,parity,parity,parity_pair,parity_pair,parity,parity]
  rcases bit (parity v) with e | e <;> rw [e] <;> rfl

theorem d_more (h : T w (some y)) (d : D n y) : D (n+1) w := by
  obtain ⟨_,g⟩ := d
  exact ⟨_,.cons h g⟩

theorem d_even (n k : Nat) (v : Word) : D n (put O (2*k) (mark v)) := by
  cases n with
  | zero => exact ⟨_,.nil _⟩
  | succ n => exact ⟨_,.cons (.even k (O :: v)) (insert n _)⟩

theorem d_every (h : TotalT) (n : Nat) (p : parity w = I) : D n w := by
  induction n generalizing w with
  | zero => exact ⟨_,.nil _⟩
  | succ n ih =>
    obtain ⟨b,t⟩ := h w p
    cases b with
    | none => exact ⟨_,.halt _ t⟩
    | some _ => exact d_more t (ih (out_parity t p))

theorem tests_of_total (h : TotalT) : Tests := by
  intro s i v p n
  have g : parity (special s i v) = I := (special_parity _ _ _).trans p
  refine ⟨d_every h _ g,?_⟩
  obtain ⟨b,t⟩ := h _ g
  cases b with
  | none => exact .inl t
  | some _ =>
    exact .inr ⟨_,t,d_every h n (by rw [parity,out_parity t g]; rfl)⟩

theorem prefix_pow (n : Nat) (w : Word) :
    pow n (val (mark w)) = val (mark (put I (2*n) w)) := by
  induction n generalizing w with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ n,pow_val]
    have a : T (mark w) = val (mark (I :: I :: w)) := push_direct 0 w
    rw [a,ih,Nat.mul_succ,put_add]
    rfl

theorem layer_even (n k : Nat) (w : Word) :
    layer (n+1) (val (put O (2*k) (mark w))) =
      val (answer (put I (2*n) (pairBlock k w))) := by
  rw [layer_succ,push_direct,layer,prefix_pow,zeros_val]
  rfl

theorem zero_layer (w : Word) : layer 0 (val w) = val (O :: w) := by
  rw [layer,pow_zero,zeros_val]
  rfl

abbrev Bound (w : Word) : Prop :=
  ∃ k j u, w = put O (2*k+1) (mark (pairBlock j u)) ∧ (k ≤ 1 ∨ j > 0)

def Stable (n : Nat) : Prop :=
  ∀ w, parity w = I → Has Tight w → Bound w → D n w

abbrev intermediate (j i l : Nat) (v : Word) : Word :=
  answer (put I (2*j) (pairBlock i (pairBlock 1 (pairBlock l (delta v)))))

theorem positive (s j i l : Nat) (v : Word) :
    T (three s (j+1) i l v) = layer s (val (intermediate j i l v)) := by
  rw [three,rich,layer_even]

theorem zero_case (s i l : Nat) (v : Word) :
    T (three s 0 i l v) =
      layer s (val (put O (2*i+1) (mark (pairBlock 1 (pairBlock l (delta v)))))) := by
  rw [three,rich,zero_layer]
  rfl

/-- A single pass at leading length one produces an even length.
Adding one outer zero gives an odd length at most three or first block 1. -/
theorem one (j i l : Nat) (v : Word) :
    ∃ k m w, T (three 0 j i l v) = val (put O (2*k) (mark (pairBlock m w))) ∧
      (k ≤ 1 ∨ m > 0) := by
  cases j with
  | zero =>
    rw [zero_case,zero_layer]
    exact ⟨i+1,1,_,by rw [Nat.mul_succ]; rfl,.inr (by decide)⟩
  | succ j =>
    rw [positive,zero_layer]
    cases j with
    | zero => exact ⟨1,i,_,rfl,.inl (by decide)⟩
    | succ j =>
      unfold intermediate answer
      rw [Nat.mul_succ]
      exact ⟨1,0,_,rfl,.inl (by decide)⟩

theorem middle (j i l : Nat) (v : Word) :
    ∃ k m w, T (intermediate j i l v) = val (put O (2*k) (mark (pairBlock m w))) ∧
      (k ≤ 1 ∨ m > 0) := by
  cases j with
  | zero => exact one i 1 l (delta v)
  | succ j =>
    cases j with
    | zero => exact one 0 i 1 (pairBlock l (delta v))
    | succ j =>
      cases j with
      | zero => exact one 0 0 i (pairBlock 1 (pairBlock l (delta v)))
      | succ j =>
        unfold intermediate answer
        rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ]
        exact one 0 0 0 _

theorem lift_bound (s : Nat) (h : ∃ k m w,
    T x = val (put O (2*k) (mark (pairBlock m w))) ∧ (k ≤ 1 ∨ m > 0)) :
    ∃ y, layer (s+1) (val x) (some y) ∧ Bound y := by
  rw [layer_succ]
  obtain ⟨k,m,w,a,g⟩ := h
  rw [a]
  cases s with
  | zero =>
    rw [zero_layer]
    exact ⟨_,rfl,k,m,w,rfl,g⟩
  | succ n =>
    rw [layer_even]
    cases n with
    | zero => exact ⟨_,rfl,0,k,_,rfl,.inl (by decide)⟩
    | succ n =>
      unfold answer
      rw [Nat.mul_succ]
      exact ⟨_,rfl,0,0,_,rfl,.inl (by decide)⟩

theorem direct (s j i l : Nat) (v : Word) :
    ∃ y, T (three (s+1) (j+1) i l v) (some y) ∧ Bound y := by
  rw [positive]
  exact lift_bound _ (middle j i l v)

abbrev fixed (s i : Nat) (v : Word) : Word :=
  put O (2*s+1) (mark (pairBlock 1 (pairBlock i (I :: v))))

theorem fixed_parity (s i : Nat) (v : Word) : parity (fixed s i v) = parity v := by
  rw [fixed,parity_put,mark,parity,parity,parity_pair,parity_pair,parity]
  rcases bit (parity v) with e | e <;> rw [e] <;> rfl

theorem fixed_tight (s i : Nat) (v : Word) : Has Tight (fixed s i v) :=
  ⟨_,_,rfl,.inr ⟨i,v,rfl⟩⟩

theorem fixed_bound (s i : Nat) (v : Word) : Bound (fixed s i v) :=
  ⟨s,1,_,rfl,.inr (by decide)⟩

theorem bound_flip (a : Bound w) (n : Nat) : D n (O :: w) := by
  obtain ⟨k,m,u,rfl,_⟩ := a
  have h := d_even n (k+1) (pairBlock m u)
  rw [Nat.mul_succ] at h
  exact h

def Needed : Prop := ∀ s i v, parity v = I → ∀ n, Stable n →
  D (n+1) (special s i v) ∧ E n (special s i v)

theorem extra (test : Needed) (ih : Stable n) (p : parity (fixed s i v) = I) :
    E n (fixed s i v) := by
  cases v with
  | nil => rw [fixed_parity] at p; contradiction
  | cons b t =>
    rcases bit b with rfl | rfl
    · exact (test s i t ((special_parity s i t).symm.trans p) n ih).2
    cases s with
    | zero =>
      have h : T (fixed 0 i (I :: t)) (some (O :: intermediate 0 i 0 t)) := by
        change T (three 0 1 i 0 t) _
        rw [positive 0 0,zero_layer]
        rfl
      refine .inr ⟨_,h,ih _ ?_ ((preserve h (fixed_tight _ _ _)).pad 1) ?_⟩
      · rw [parity,out_parity h p]; rfl
      · exact ⟨1,i,_,rfl,.inl (by decide)⟩
    | succ s =>
      obtain ⟨y,h,g⟩ := direct s 0 i 0 t
      exact .inr ⟨y,h,bound_flip g n⟩

theorem propagate (e : E n (fixed i l (toggle v))) :
    D (n+1) (three 1 0 i l v) := by
  have q : T (three 1 0 i l v) = zeros 1 (T (fixed i l (toggle v))) := by
    rw [zero_case,layer,pow_val]
  rcases e with h | ⟨y,h,d⟩
  · exact ⟨_,.halt _ (by rw [q]; exact ⟨none,h,rfl⟩)⟩
  · exact d_more (y := O :: y) (by rw [q]; exact ⟨_,h,rfl⟩) d

theorem toggle_odd (p : parity v = O) : parity (toggle v) = I := by
  cases v with
  | nil => rfl
  | cons i t =>
    rw [parity] at p
    rw [toggle,parity]
    rcases bit i with rfl | rfl <;> rcases bit (parity t) with e | e <;>
      rw [e] at p ⊢ <;> first | rfl | contradiction

theorem fixed_odd (p : parity (three s 0 i l v) = I) :
    parity (fixed i l (toggle v)) = I :=
  (fixed_parity _ _ _).trans (toggle_odd (three_parity p))

theorem direct_more (ih : Stable n) (p : parity (three (s+1) (j+1) i l v) = I)
    (a : Has Tight (three (s+1) (j+1) i l v)) :
    D (n+1) (three (s+1) (j+1) i l v) := by
  obtain ⟨_,h,g⟩ := direct s j i l v
  exact d_more h (ih _ (out_parity h p) (preserve h a) g)

theorem one_more (n j i l : Nat) (v : Word) : D (n+1) (three 0 j i l v) := by
  obtain ⟨k,m,w,h,_⟩ := one j i l v
  exact d_more (by rw [h]; rfl) (d_even n k (pairBlock m w))

theorem fixed_step (test : Needed) (ih : Stable n) (p : parity (fixed s i v) = I) :
    D (n+1) (fixed s i v) := by
  cases v with
  | nil => rw [fixed_parity] at p; contradiction
  | cons b t =>
    rcases bit b with rfl | rfl
    · exact (test s i t ((special_parity s i t).symm.trans p) n ih).1
    cases s with
    | zero => exact one_more _ 1 i 0 t
    | succ s =>
      exact direct_more (s := s) (j := 0) (i := i) (l := 0) (v := t) ih p
        (fixed_tight (s+1) i (I :: t))

theorem stable (test : Needed) (n : Nat) : Stable n := by
  induction n with
  | zero => exact fun _ _ _ _ => ⟨_,.nil _⟩
  | succ n ih =>
    rintro w p a ⟨s,j,u,rfl,b⟩
    have h := a.get
    rcases h with ⟨m,y,e,i,v,rfl,l,t,rfl,h⟩ | ⟨i,v,e⟩
    · obtain ⟨q,g⟩ := zeros_eq e
      have j_eq : j = m := by omega
      subst m
      cases g
      cases s with
      | zero => exact one_more _ _ _ _ _
      | succ s =>
        cases j with
        | zero =>
          have : s = 0 := by omega
          subst s
          exact propagate (extra test ih (fixed_odd (s := 1) p))
        | succ j => exact direct_more ih p a
    · rw [e] at p ⊢
      exact fixed_step test ih p

def Enough : Prop := ∀ w, parity w = I → Has Tight w → ∃ z, T w z

theorem solved (h : D 1 w) : ∃ z, T w z := by
  obtain ⟨_,q⟩ := h
  cases q with
  | halt _ d => exact ⟨_,d⟩
  | cons d _ => exact ⟨_,d⟩

theorem enough (test : Needed) : Enough := by
  rintro w p ⟨k,u,rfl,h⟩
  rcases natCases k with ⟨i,rfl⟩ | ⟨s,rfl⟩
  · exact ⟨_,T.even i (O :: u)⟩
  rcases h with ⟨j,u,rfl,i,w,rfl,l,t,rfl,h⟩ | ⟨i,v,rfl⟩
  · cases j with
    | zero =>
      obtain ⟨z,a⟩ := stable test s _ (fixed_odd (s := s) p)
          (fixed_tight _ _ _) (fixed_bound _ _ _)
      change ∃ z, T (three s 0 i l t) z
      rw [zero_case]
      exact ⟨_,z,.inr ⟨_,rfl,a⟩,rfl⟩
    | succ j =>
      apply solved
      exact stable test 1 _ p ⟨_,_,rfl,.inl ⟨j+1,_,rfl,i,_,rfl,l,t,rfl,h⟩⟩
        ⟨s,j+1,_,rfl,.inr (by omega)⟩
  · exact solved (stable test 1 _ p (fixed_tight s i v) (fixed_bound s i v))

theorem all_powers (a : Enough) (n : Nat) (p : parity w = I) (h : Has Tight w) :
    ∃ b, Repeat n w b ∧ ∀ z, b = some z → parity z = I ∧ Has Tight z := by
  induction n generalizing w with
  | zero =>
    exact ⟨_,.nil _,by intro z e; cases e; exact ⟨p,h⟩⟩
  | succ n ih =>
    obtain ⟨b,t⟩ := a w p h
    cases b with
    | none => exact ⟨_,.halt _ t,by intro z e; cases e⟩
    | some _ =>
      obtain ⟨_,q,c⟩ := ih (out_parity t p) (preserve t h)
      exact ⟨_,.cons t q,c⟩

theorem initial (r j : Nat) (v : Word) :
    Has Tight (answer (push r 0 (put O (2*j) (I :: I :: I :: toggle v)))) := by
  refine ⟨1,_,rfl,?_⟩
  cases r with
  | zero => exact .inr ⟨j,toggle v,rfl⟩
  | succ r =>
    apply Or.inl
    have a : ∀ n, Two (put I (2*n) (pairBlock 1 (pairBlock j (delta v)))) := by
      intro n
      induction n with
      | zero => exact ⟨1,_,rfl,j,_,rfl,0,_,rfl⟩
      | succ n ih =>
        rw [Nat.mul_succ]
        exact ⟨0,_,rfl,two_one ih⟩
    rw [push,Nat.mul_succ]
    exact ⟨0,_,rfl,a r⟩

theorem checked (a : Enough) (h : Test w) :
    ∃ b, T w b ∧ ∀ z, b = some z → Has Tight z := by
  induction h with
  | core r d =>
    have f : ∀ j v, ∃ b, T (argT r 1 (O :: I :: pairBlock j v)) b ∧
        ∀ z, b = some z → Has Tight z := by
      intro j v
      exact ⟨_,core_value r j v,by intro z e; cases e; exact initial r j v⟩
    cases d with
    | one _ => exact f _ _
    | cons _ _ => exact f _ _
  | front r s t ih =>
    obtain ⟨b,h,g⟩ := ih
    cases b with
    | none => exact ⟨_,.inner r s h,by intro z e; cases e⟩
    | some y =>
      have p := out_parity h (test_parity t)
      obtain ⟨b,q,c⟩ := all_powers a (r+1) ((parity_put s y).trans p) ((g _ rfl).pad s)
      refine ⟨_,.call r s h q,?_⟩
      intro z e
      cases b with
      | none => cases e
      | some x =>
        cases e
        exact (c x rfl).2.pad 1

theorem sufficient (a : Enough) : Total .t19 := by
  apply check_iff.mp
  intro w h
  obtain ⟨b,q,_⟩ := checked a h
  exact ⟨b,q⟩

theorem tests_iff : Tests ↔ Total .t19 :=
  ⟨fun h => sufficient (enough (fun s i v p n _ => h s i v p n)), fun t => tests_of_total (totalT_iff.mpr t)⟩

theorem decided_of_tests (h : Tests) :
    MachineDecidedBy (TM.ofCode 4 2 3854597411) (decider (tests_iff.mp h)) :=
  code_decided _

/-- The difficult test needs an odd initial zero count in the second
answer on 0v. Even counts give an explicit pass over three blocks. -/
theorem bypass (s i : Nat) (p : parity v = I) (ih : Stable n)
    (h : pow 1 (T (O :: v)) = val (put O (2*r) (mark (pairBlock j w)))) :
    D (n+1) (special s i v) ∧ E n (special s i v) := by
  have a : T (special s i v) = layer s (val (three 0 i (r+1) j w)) := by
    change T (put O (2*s+1) (mark (pairBlock 1 (pairBlock i (I :: O :: v))))) = _
    rw [short,h,zeros_val,pow_val]
    have e : put O 2 (put O (2*r) (mark (pairBlock j w))) =
        put O (2*(r+1)) (mark (pairBlock j w)) := by rw [Nat.mul_succ]; rfl
    rw [e,push_direct,zeros_val,layer_even 0]
    rfl
  have q : parity (special s i v) = I := (special_parity _ _ _).trans p
  have g : Has Tight (special s i v) := fixed_tight _ _ _
  cases s with
  | zero =>
    rw [zero_layer] at a
    have d : T (special 0 i v) (some (O :: three 0 i (r+1) j w)) := by rw [a]; rfl
    refine ⟨d_more d (d_even n 1 _),.inr ⟨_,d,ih _ ?_ ((preserve d g).pad 1) ?_⟩⟩
    · rw [parity,out_parity d q]; rfl
    · exact ⟨1,i,_,rfl,.inl (by decide)⟩
  | succ s =>
    obtain ⟨y,d,b⟩ := lift_bound s (one i (r+1) j w)
    rw [← a] at d
    exact ⟨d_more d (ih _ (out_parity d q) (preserve d g) b),.inr ⟨_,d,bound_flip b n⟩⟩

theorem bypass_odd (s i a : Nat) (p : parity (gap (2*a+1) v) = I)
    (ih : Stable n) : D (n+1) (special s i (gap (2*a+1) v)) ∧
      E n (special s i (gap (2*a+1) v)) := by
  refine bypass (r := 0) (j := 0) (w := put O (2*(a+1)) (delta v)) s i p ih ?_
  have h : T (O :: gap (2*a+1) v) = val (mark (put O (2*(a+1)) (delta v))) := by
    have z := base (a+1) v
    rw [Nat.mul_succ] at z ⊢
    exact z
  rw [h,pow_val]
  exact push_direct 0 _

def Boundary : Prop :=
  ∀ s i a v, parity v = O → ∀ n,
    D (n+1) (special s i (gap (2*a) v)) ∧ E n (special s i (gap (2*a) v))

theorem needed (h : Boundary) : Needed := by
  intro s i w p n ih
  rcases split w with ⟨j,rfl⟩ | ⟨j,v,rfl⟩
  · rw [parity_put] at p
    contradiction
  rcases natCases j with ⟨a,rfl⟩ | ⟨a,rfl⟩
  · exact h s i a v (parity_gap _ _ p) n
  · exact bypass_odd s i a p ih

theorem boundary_iff : Boundary ↔ Total .t19 := by
  refine ⟨fun h => sufficient (enough (needed h)),?_⟩
  intro t s i a v p
  apply tests_iff.mpr t
  rw [gap,parity_put,parity,p]
  rfl

theorem decided_of_boundary (h : Boundary) :
    MachineDecidedBy (TM.ofCode 4 2 3854597411) (decider (boundary_iff.mp h)) :=
  code_decided _

end Decidability.M4N2.Gliders.Scan.T19.Power.Difference.Small
