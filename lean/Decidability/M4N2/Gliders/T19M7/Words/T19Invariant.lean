import Decidability.M4N2.Gliders.T19M7.Words.T19Blocks

/-!
# What data can follow a program in the difference calculus?

For each successful T call we prove properties of the leading data
blocks. The induction carries the same properties at all strict subcalls.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Difference.Invariant

open Utmost Blocks

def Slot (u : Word) : Prop := ∃ i v, u = gap (2*i) v
def More (P : Word → Prop) (u : Word) : Prop := ∃ i v, u = pairBlock i v ∧ P v
abbrev One := More Slot
abbrev Two := More One
abbrev Three := More Two

def Wide (u : Word) : Prop := Three u ∨ ∃ i v, u = pairBlock 1 (pairBlock i v) ∧ Slot v
def Tight (u : Word) : Prop := Three u ∨ ∃ i v, u = pairBlock 1 (pairBlock i (I :: v))

def Has (P : Word → Prop) (w : Word) : Prop := ∃ k u, w = put O k (mark u) ∧ P u
abbrev Basic := Has Slot

variable {P Q : Word → Prop} {w x y z u v t : Word} {n i j k r s : Nat}

theorem More.mono (a : More P w) (h : ∀ {w}, P w → Q w) : More Q w := by
  obtain ⟨i,v,rfl,p⟩ := a
  exact ⟨i,v,rfl,h p⟩

theorem Has.mono (a : Has P w) (h : ∀ {w}, P w → Q w) : Has Q w := by
  obtain ⟨i,v,rfl,p⟩ := a
  exact ⟨i,v,rfl,h p⟩

theorem one_slot (a : One w) : Slot w := by
  obtain ⟨i,v,rfl,_⟩ := a
  exact ⟨i,I :: v,rfl⟩

theorem two_one (a : Two w) : One w := a.mono one_slot
theorem three_two (a : Three w) : Two w := a.mono two_one

theorem wide_two (a : Wide w) : Two w := by
  rcases a with h | ⟨i,v,rfl,h⟩
  · exact three_two h
  · exact ⟨1,_,rfl,i,v,rfl,h⟩

theorem tight_wide (a : Tight w) : Wide w := by
  rcases a with h | ⟨i,v,rfl⟩
  · exact .inl h
  · exact .inr ⟨i,_,rfl,0,v,rfl⟩

theorem Has.pad (a : Has P w) (k : Nat) : Has P (put O k w) := by
  obtain ⟨i,v,rfl,p⟩ := a
  exact ⟨k+i,v,(put_add _ _ _ _).symm,p⟩

theorem Has.get (a : Has P (put O k (mark w))) : P w := by
  obtain ⟨i,v,e,p⟩ := a
  obtain ⟨_,g⟩ := zeros_eq (i := k) (j := i) (x := O :: w) (y := O :: v) e
  cases g
  exact p

theorem Has.front (a : Has P (I :: w)) : ∃ v, w = O :: v ∧ P v := by
  obtain ⟨i,v,e,p⟩ := a
  cases i with
  | zero => exact ⟨v,(List.cons.inj e).2,p⟩
  | succ i => cases e

theorem Has.arg (a : Has P (argT r s w)) : ∃ i, s = i+1 ∧ P (gap i w) := by
  obtain ⟨i,v,e,p⟩ := a
  obtain ⟨_,g⟩ := zeros_eq (i := 2*r+1) (j := i) (x := gap s w) (y := O :: v) e
  cases s with
  | zero => cases g
  | succ s =>
    cases g
    exact ⟨s,rfl,p⟩

theorem Has.base (a : Has P (gap (2*r) w)) : ∃ v, w = O :: v ∧ P v := by
  obtain ⟨i,v,e,p⟩ := a
  obtain ⟨_,rfl⟩ := zeros_eq (i := 2*r) (j := i) (x := w) (y := O :: v) e
  exact ⟨v,rfl,p⟩

structure Facts (w y : Word) : Prop where
  basic : Basic y
  first : ∀ t, y = O :: t → Has One y
  next : Basic w → Has One y
  second : Basic w → ∀ t, y = O :: t → Has Two y
  step : Has One w → Has Two y
  wide : Has Two w → Has Wide y
  tight : Has Wide w → Has Tight y

theorem baseFacts (r : Nat) (u : Word) : Facts (gap (2*r) u) (baseT r u) := by
  have add : ∀ {P}, Has P (gap (2*r) u) → Has (More P) (baseT r u) := by
    intro P a
    obtain ⟨v,rfl,p⟩ := a.base
    exact ⟨0,_,rfl,r,v,rfl,p⟩
  refine ⟨⟨0,_,rfl,r,toggle u,rfl⟩,?_,add,?_,add,?_,?_⟩
  · intro t h; cases h
  · intro _ t h; cases h
  · intro a
    exact (add a).mono (fun h => Or.inl h)
  · intro a
    exact (add (a.mono wide_two)).mono (fun h => Or.inl h)

mutual
  inductive Good : Word → Word → Prop where
    | even (r : Nat) (u : Word) : Good (gap (2*r) u) (baseT r u)
    | odd {v y z : Word} (r s : Nat) : Good v y → Chain (r+1) (put O s y) z →
        Facts (argT r s v) (O :: z) → Good (argT r s v) (O :: z)
  inductive Chain : Nat → Word → Word → Prop where
    | nil (x : Word) : Chain 0 x x
    | cons {x y z : Word} {n : Nat} : Good x y → Chain n y z → Chain (n+1) x z
end

theorem Good.info (g : Good w y) : Facts w y := by
  cases g with
  | even r u => exact baseFacts r u
  | odd _ _ _ _ h => exact h

theorem Good.base (g : Good (gap (2*r) u) w) : w = baseT r u := by
  generalize e : gap (2*r) u = a at g
  cases g with
  | even i v =>
    obtain ⟨p,rfl⟩ := zeros_eq e
    have q : r = i := by omega
    rw [q]
  | odd i _ _ _ _ =>
    have := (zeros_eq e).1
    exfalso
    omega

theorem Good.openArg (g : Good (argT r s w) z) :
    ∃ x y, Good w x ∧ Chain (r+1) (put O s x) y ∧ z = O :: y := by
  generalize e : argT r s w = a at g
  cases g with
  | even i _ =>
    have := (zeros_eq e).1
    exfalso
    omega
  | odd i j h c _ =>
    obtain ⟨rfl,rfl,rfl⟩ := Blocks.inj e
    exact ⟨_,_,h,c,rfl⟩

theorem Chain.openFirst (c : Chain (n+1) w z) :
    ∃ y, Good w y ∧ Chain n y z := by
  cases c with
  | cons h q => exact ⟨_,h,q⟩

theorem Chain.first (c : Chain (n+1) w z) (a : Basic w) : Has One z := by
  induction n generalizing w with
  | zero =>
    obtain ⟨y,h,t⟩ := c.openFirst
    cases t
    exact h.info.next a
  | succ n ih =>
    obtain ⟨y,h,t⟩ := c.openFirst
    exact ih t h.info.basic

theorem Chain.second (c : Chain n w z) (a : Has Two w) : Has Two z := by
  induction n generalizing w with
  | zero => cases c; exact a
  | succ n ih =>
    obtain ⟨_,h,t⟩ := c.openFirst
    exact ih t ((h.info.wide a).mono wide_two)

theorem Chain.keep (c : Chain n w z) (a : Has Tight w) : Has Tight z := by
  induction n generalizing w with
  | zero => cases c; exact a
  | succ n ih =>
    obtain ⟨_,h,t⟩ := c.openFirst
    exact ih t (h.info.tight (a.mono tight_wide))

theorem Chain.keepWide (c : Chain n w z) (a : Has Wide w) : Has Wide z := by
    cases n with
    | zero => cases c; exact a
    | succ n =>
      obtain ⟨y,h,t⟩ := c.openFirst
      exact (t.keep (h.info.tight a)).mono tight_wide

theorem Good.zero (h : Good (gap (2*r+1) v) z) : ∃ t, z = O :: t := by
  generalize e : gap (2*r+1) v = a at h
  cases h with
  | even i _ =>
    have := (zeros_eq e).1
    exfalso
    omega
  | odd _ _ _ _ _ => exact ⟨_,rfl⟩

theorem second (a : Basic (argT r s w)) (h : Good w y)
    (c : Chain (r+1) (put O s y) z) : Has Two (O :: z) := by
  obtain ⟨j,rfl,i,u,q⟩ := a.arg
  obtain ⟨rfl,rfl⟩ := zeros_eq q
  obtain ⟨_,g,t⟩ := c.openFirst
  apply Has.pad (k := 1)
  apply t.second
  obtain ⟨k,v,e,p⟩ := h.info.basic
  cases k with
  | zero =>
    have b := h.info.basic.pad (2*i+1)
    rw [e] at g
    obtain ⟨u,d⟩ := g.zero
    rw [e] at b
    exact g.info.second b u d
  | succ k =>
    rw [put] at e
    exact g.info.step ((h.info.first _ e).pad _)

def Feed (w z : Word) : Prop := ∃ y, Good w y ∧ Good (O :: y) z

theorem feed_skip (i : Nat) (h : Feed (toggle (pairBlock i v)) z) :
    ∃ t, Feed (O :: I :: v) t ∧ z = put O (2*i) t := by
  induction i generalizing z with
  | zero => exact ⟨_,h,rfl⟩
  | succ i ih =>
    obtain ⟨a,p,q⟩ := h
    rw [pairBlock,Nat.mul_succ] at p
    have e : a = I :: O :: I :: I :: pairBlock i v :=
      Good.base (r := 0) (u := O :: pairBlock i v) p
    subst a
    obtain ⟨b,t,g,c,rfl⟩ := Good.openArg (r := 0) (s := 1) (w := I :: pairBlock i v) q
    have e : b = I :: O :: I :: toggle (pairBlock i v) :=
      Good.base (r := 0) (u := pairBlock i v) g
    subst b
    obtain ⟨_,f,u⟩ := c.openFirst
    cases u
    obtain ⟨d,t',b,c',rfl⟩ := Good.openArg (r := 0) (s := 1)
      (w := toggle (pairBlock i v)) f
    obtain ⟨_,q',u⟩ := c'.openFirst
    cases u
    obtain ⟨t,a,rfl⟩ := ih ⟨d,b,q'⟩
    exact ⟨t,a,by rw [Nat.mul_succ]; rfl⟩

theorem Good.sound (h : Good w y) : T w (some y) := by
  refine Good.rec (motive_1 := fun w y _ => T w (some y))
    (motive_2 := fun n x y _ => Repeat n x (some y)) ?_ ?_ ?_ ?_ h
  · exact fun i u => .even i u
  · exact fun r s _ _ _ a c => .call r s a c
  · exact fun x => .nil x
  · exact fun _ _ a c => .cons a c

theorem feed_rich (h : Feed (O :: I :: pairBlock i v) z) : Has Tight z := by
  obtain ⟨y,a,b⟩ := h
  have t := a.sound
  rw [seed_eq] at t
  cases t
  have g : z = mark (pairBlock 1 (pairBlock i (delta v))) :=
    Good.base (r := 1) (u := O :: pairBlock i (delta v)) b
  exact ⟨0,_,g,.inr ⟨i,_,rfl⟩⟩

theorem feed_wide (h : Feed (O :: I :: w) z) : Has Wide z := by
  obtain ⟨y,a,b⟩ := h
  generalize e : O :: I :: w = u at a
  cases a with
  | even i _ =>
    have := (zeros_eq (i := 1) (x := w) e).1
    exfalso
    omega
  | @odd v x t r s g c _ =>
    obtain ⟨eq,rfl⟩ := zeros_eq (i := 1) (x := w) e
    have d : r = 0 := by omega
    subst r
    obtain ⟨y,q,p⟩ := c.openFirst
    cases p
    have aa := g.info.basic.pad s
    obtain ⟨k,u,ee,hu⟩ := q.info.next aa
    cases k with
    | zero =>
      subst t
      have l : z = mark (pairBlock 1 u) := Good.base (r := 1) (u := O :: u) b
      obtain ⟨i,v,rfl,hv⟩ := hu
      exact ⟨0,_,l,.inr ⟨i,v,rfl,hv⟩⟩
    | succ k =>
      rw [put] at ee
      exact b.info.wide ((q.info.second aa _ ee).pad 2)

/-- The subcomputations implementing pop_direct, with their induction
hypotheses available at each subsequent call. -/
theorem pop_parts (h : Good (I :: pairBlock i v) y)
    (c : Chain (r+1) (put O (2*j+1) y) z) :
    ∃ a b, Feed (O :: I :: v) a ∧ Chain j (put O (2*i) a) b ∧ Chain r (O :: b) z := by
  have e : y = I :: O :: I :: toggle (pairBlock i v) :=
    Good.base (r := 0) (u := pairBlock i v) h
  subst y
  obtain ⟨_,q,c'⟩ := c.openFirst
  obtain ⟨d,b,g,t,rfl⟩ := Good.openArg (r := j) (s := 1)
    (w := toggle (pairBlock i v)) q
  obtain ⟨a,p,t'⟩ := t.openFirst
  obtain ⟨f,w,rfl⟩ := feed_skip (v := v) i ⟨d,g,p⟩
  exact ⟨f,b,w,t',c'⟩

theorem wide_step (a : Has Two (argT r s w)) (h : Good w y)
    (c : Chain (r+1) (put O s y) z) : Has Wide (O :: z) := by
  obtain ⟨k,rfl,j,u,e,i,v,rfl,_⟩ := a.arg
  obtain ⟨rfl,rfl⟩ := zeros_eq e
  obtain ⟨_,_,p,t,c'⟩ := pop_parts h c
  exact (c'.keepWide ((t.keepWide ((feed_wide p).pad _)).pad 1)).pad 1

theorem tight_step (a : Has Wide (argT r s w)) (h : Good w y)
    (c : Chain (r+1) (put O s y) z) : Has Tight (O :: z) := by
  obtain ⟨k,rfl,b⟩ := a.arg
  rcases b with ⟨j,u,e,i,v,rfl,l,t,rfl,_⟩ | ⟨i,v,e,_⟩
  · obtain ⟨rfl,rfl⟩ := zeros_eq e
    obtain ⟨_,_,p,t,c'⟩ := pop_parts h c
    exact (c'.keep ((t.keep ((feed_rich p).pad _)).pad 1)).pad 1
  · obtain ⟨rfl,rfl⟩ := zeros_eq e
    obtain ⟨_,_,p,t,c'⟩ := pop_parts (j := 1) h c
    obtain ⟨_,q,t⟩ := t.openFirst
    cases t
    exact (c'.keep ((q.info.tight ((feed_wide p).pad _)).pad 1)).pad 1

theorem oddFacts (h : Good w y) (c : Chain (r+1) (put O s y) z) :
    Facts (argT r s w) (O :: z) := by
  have a : Has One (O :: z) := (c.first (h.info.basic.pad s)).pad 1
  exact ⟨a.mono one_slot, fun _ _ => a, fun _ => a, fun b _ _ => second b h c,
      fun b => second (b.mono one_slot) h c, fun b => wide_step b h c,
      fun b => tight_step b h c⟩

theorem good (h : T w (some y)) : Good w y := by
  refine T.rec (motive_1 := fun w z _ => ∀ y, z = some y → Good w y)
    (motive_2 := fun n x z _ => ∀ y, z = some y → Chain n x y) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h y rfl
  · intro r u _ e
    cases e
    exact .even _ _
  · intro r s _ e; cases e
  · intro _ e; cases e
  · intro v r s _ _ _ e; cases e
  · intro v y z r s _ _ a it _ e
    cases z with
    | none => cases e
    | some t =>
      cases e
      exact .odd r s (a _ rfl) (it _ rfl) (oddFacts (a _ rfl) (it _ rfl))
  · intro x _ e
    cases e
    exact .nil _
  · intro x n _ _ _ e; cases e
  · intro x y z n _ _ a it u e
    exact .cons (a _ rfl) (it u e)

theorem improve (h : T w (some y)) (b : Has Wide w) : Has Tight y :=
  (good h).info.tight b

theorem preserve (h : T w (some y)) (b : Has Tight w) : Has Tight y :=
  improve h (b.mono tight_wide)

theorem either_form (h : Has Tight w) :
    (∃ k i j l v, w = put O k (mark (pairBlock i (pairBlock j (pairBlock l v))))) ∨
    (∃ k i v, w = put O k (mark (pairBlock 1 (pairBlock i (I :: v))))) := by
  obtain ⟨k,u,rfl,t⟩ := h
  rcases t with ⟨i,u,rfl,j,t,rfl,l,v,rfl,_⟩ | ⟨i,v,rfl⟩
  · exact .inl ⟨k,i,j,l,v,rfl⟩
  · exact .inr ⟨k,i,v,rfl⟩

/-- Five successful calls with arbitrary zero prefixes in between. -/
theorem five {a b c d : Nat} {p q : Word}
    (h : T x (some y)) (g : T (put O a y) (some z)) (f : T (put O b z) (some w))
    (j : T (put O c w) (some p)) (l : T (put O d p) (some q)) : Has Tight q := by
  have one := (good g).info.next ((good h).info.basic.pad a)
  have two := (good f).info.step (one.pad b)
  have wide := (good j).info.wide (two.pad c)
  exact improve l (wide.pad d)

/-- Without inserts, four successful calls suffice. -/
theorem four {p : Word} (h : T x (some y)) (g : T y (some z)) (f : T z (some w))
    (j : T w (some p)) : Has Tight p := by
  cases good h with
  | even r u =>
    have e : z = mark (pairBlock 0 (gap (2*r) (toggle u))) :=
      Good.base (r := 0) (u := O :: gap (2*r) (toggle u)) (good g)
    subst z
    have e : w = mark (pairBlock 0 (pairBlock 0 (gap (2*r) (toggle u)))) :=
      Good.base (r := 0) (u := O :: pairBlock 0 (gap (2*r) (toggle u))) (good f)
    subst w
    have e : p = mark (pairBlock 0 (pairBlock 0 (pairBlock 0 (gap (2*r) (toggle u))))) :=
      Good.base (r := 0) (u := O :: pairBlock 0 (pairBlock 0 (gap (2*r) (toggle u)))) (good j)
    exact ⟨0,_,e,.inl ⟨0,_,rfl,0,_,rfl,0,_,rfl,r,_,rfl⟩⟩
  | odd _ _ _ _ a =>
    exact improve j ((good f).info.wide ((good g).info.step (a.first _ rfl)))

theorem pair_eq (h : pairBlock i x = pairBlock j y) : i = j ∧ x = y := by
  obtain ⟨a,b⟩ := zeros_eq h
  exact ⟨by omega,(List.cons.inj b).2⟩

abbrev startWord : Word := [I,I,O,I,I,I]
abbrev third : Word := mark (pairBlock 0 (pairBlock 0 [I,O,O,I,I,I]))
abbrev fourth : Word := put O 2 (mark (pairBlock 1 (pairBlock 0 [O,O,I,O,I])))

theorem witnesses :
    parity startWord = I ∧ Repeat 3 startWord (some third) ∧
    T (O :: third) (some fourth) ∧ ¬ Has Tight third ∧ ¬ Has Tight fourth := by
  refine ⟨rfl,?_,?_,?_,?_⟩
  · exact .cons (.even 0 [I,O,I,I,I]) (.cons (.even 0 _) (.cons (.even 0 _) (.nil _)))
  · exact .call 0 1 (.even 0 [I,I,I,O,O,I,I,I]) (.cons
      (.call 0 1 (.call 0 0 (.even 1 [I,I]) (.cons (.even 0 [O,O,O,I,O,I]) (.nil _)))
        (.cons (.even 1 [O,I,I,O,O,I,O,I]) (.nil _))) (.nil _))
  · intro a
    rcases Has.get (k := 0) a with ⟨i,u,e,j,v,rfl,l,t,rfl,_⟩ | ⟨_,_,e⟩
    · obtain ⟨_,e⟩ := pair_eq e
      obtain ⟨_,e⟩ := pair_eq e
      cases l <;> cases e
    · have := (pair_eq e).1
      contradiction
  · intro a
    rcases Has.get (k := 2) a with ⟨i,u,e,j,v,rfl,l,t,rfl,_⟩ | ⟨i,v,e⟩
    · obtain ⟨_,e⟩ := pair_eq e
      obtain ⟨_,e⟩ := pair_eq e
      cases l with
      | zero => cases e
      | succ l =>
        rw [pairBlock,Nat.mul_succ] at e
        have q := (List.cons.inj (List.cons.inj e).2).2
        cases l <;> cases q
    · obtain ⟨_,e⟩ := pair_eq e
      obtain ⟨_,e⟩ := pair_eq e
      cases e

end Decidability.M4N2.Gliders.Scan.T19.Power.Difference.Invariant
