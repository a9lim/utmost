import Decidability.M4N2.Gliders.T19M7.Words.T19Difference

/-!
# Interpreting A and B blocks

A block A(r,s) packages a program instruction. B(j) holds a natural.
The statements use predicates of possible answers. The empty predicate
means that no finite derivation exists. A stop is the value none.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Difference.Blocks

open Utmost Program

def val (w : Word) : Values := fun z => z = some w
def zeros (s : Nat) (f : Values) : Values :=
  fun z => ∃ a, f a ∧ z = a.map (put O s)

def pow (n : Nat) (f : Values) : Values :=
  fun z => (f none ∧ z = none) ∨ ∃ w, f (some w) ∧ Repeat n w z

def layer (r : Nat) (f : Values) : Values := zeros 1 (pow r f)

theorem pow_zero (f : Values) : pow 0 f = f := by
  funext z
  apply propext
  constructor
  · rintro (⟨a,rfl⟩ | ⟨_,a,q⟩)
    · exact a
    · cases q; exact a
  · intro a
    cases z with
    | none => exact .inl ⟨a,rfl⟩
    | some w => exact .inr ⟨w,a,.nil w⟩

theorem pow_succ (n : Nat) (f : Values) : pow (n+1) f = pow n (pow 1 f) := by
  funext z
  apply propext
  constructor
  · rintro (⟨a,rfl⟩ | ⟨v,a,q⟩)
    · exact .inl ⟨.inl ⟨a,rfl⟩,rfl⟩
    · cases q with
      | halt _ d => exact .inl ⟨.inr ⟨_,a,.halt 0 d⟩,rfl⟩
      | cons d p => exact .inr ⟨_,.inr ⟨_,a,.cons d (.nil _)⟩,p⟩
  · rintro (⟨q,rfl⟩ | ⟨y,q,h⟩)
    · rcases q with ⟨t,_⟩ | ⟨w,t,r⟩
      · exact .inl ⟨t,rfl⟩
      cases r with
      | halt _ d => exact .inr ⟨_,t,.halt _ d⟩
      | cons _ e => cases e
    · rcases q with ⟨_,e⟩ | ⟨w,t,r⟩
      · contradiction
      cases r with
      | cons d p => cases p; exact .inr ⟨_,t,.cons d h⟩

theorem pow_val (w : Word) : pow 1 (val w) = T w := by
  funext z
  apply propext
  constructor
  · rintro (⟨a,rfl⟩ | ⟨v,a,q⟩)
    · cases a
    · cases a
      cases q with
      | halt _ d => exact d
      | cons d p => cases p; exact d
  · intro a
    cases z with
    | none => exact .inr ⟨_,rfl,.halt _ a⟩
    | some w => exact .inr ⟨_,rfl,.cons a (.nil _)⟩

theorem zeros_val (s : Nat) (w : Word) : zeros s (val w) = val (put O s w) := by
  funext z
  apply propext
  constructor
  · rintro ⟨a,h,rfl⟩
    cases h
    rfl
  · exact fun h => ⟨_,rfl,h⟩

theorem layer_succ (n : Nat) (w : Word) :
    layer (n+1) (val w) = layer n (T w) := by
  rw [layer,pow_succ n,pow_val]
  rfl

theorem base (r : Nat) (u : Word) :
    T (gap (2*r) u) = val (baseT r u) := by
  funext z
  apply propext
  constructor
  · intro h
    generalize e : gap (2*r) u = w at h
    cases h with
    | even i v =>
      obtain ⟨a,rfl⟩ := zeros_eq e
      have g : r = i := by omega
      rw [g]
      rfl
    | last i _ | inner i _ _ | call i _ _ _ =>
      have := (zeros_eq (j := 2*i+1) e).1
      exfalso
      omega
    | wall =>
      have := (zeros_eq (j := 1) (y := [O,I,I]) e).1
      exfalso
      omega
  · intro q
    cases q
    exact .even _ _

theorem inj {r s i j : Nat} {v w : Word} (h : argT r s v = argT i j w) :
    r = i ∧ s = j ∧ v = w := by
  obtain ⟨a,b⟩ := zeros_eq h
  exact ⟨by omega,zeros_eq b⟩

theorem active (r s : Nat) (w : Word) :
    T (argT r s w) = layer (r+1) (zeros s (T w)) := by
  funext z
  apply propext
  constructor
  · intro j
    generalize e : argT r s w = v at j
    cases j with
    | even i _ =>
      have := (zeros_eq e).1
      exfalso
      omega
    | last i k =>
      have := (zeros_eq e).2
      exact (LongGap.nil_ne_gap _ _ _ this.symm).elim
    | wall =>
      obtain ⟨rfl,rfl,rfl⟩ := inj (i := 0) (j := 1) (w := [I]) e
      exact ⟨none,.inr ⟨_,⟨_,T.even 0 [],rfl⟩,.halt _ .wall⟩,rfl⟩
    | inner v k h =>
      obtain ⟨rfl,rfl,rfl⟩ := inj e
      exact ⟨none,.inl ⟨⟨none,h,rfl⟩,rfl⟩,rfl⟩
    | call v k h m =>
      obtain ⟨rfl,rfl,rfl⟩ := inj e
      exact ⟨_,.inr ⟨_,⟨_,h,rfl⟩,m⟩,rfl⟩
  · rintro ⟨z, (⟨⟨a,h,e⟩,rfl⟩ | ⟨y,⟨a,h,e⟩,m⟩),rfl⟩
    · cases a with
      | none => exact .inner _ _ h
      | some _ => contradiction
    · cases a with
      | none => contradiction
      | some t =>
        cases e
        exact .call _ _ h m

/-- Pop the top number j. The feedback uses j+1 further calls to T. -/
theorem pop (r s j : Nat) (v : Word) :
    layer (r+1) (zeros (2*s) (val (answer (pairBlock j v)))) =
    layer r (layer s (layer (j+1) (zeros 1 (T (toggle v))))) := by
  have a : put O (2*s) (answer (pairBlock j v)) = argT s (2*j+1) (I :: v) := by
    rw [answer,put_end]
    rfl
  rw [zeros_val,a,layer_succ,active]
  have b : T (I :: v) = val (I :: O :: I :: toggle v) := base 0 v
  rw [b,zeros_val,layer_succ]
  exact congrArg (layer r) (congrArg (layer s) (active j 1 (toggle v)))

theorem pop_rule (r s j : Nat) {x v : Word}
    (h : T x = val (answer (pairBlock j v))) :
    T (argT r (2*s) x) =
    layer r (layer s (layer (j+1) (zeros 1 (T (toggle v))))) := by
  rw [active,h,pop]

theorem zeros_add (n k : Nat) (f : Values) :
    zeros (n+k) f = zeros n (zeros k f) := by
  funext z
  apply propext
  constructor
  · rintro ⟨a,h,rfl⟩
    refine ⟨_,⟨a,h,rfl⟩,?_⟩
    cases a <;> simp [put_add]
  · rintro ⟨_,⟨a,h,rfl⟩,rfl⟩
    exact ⟨a,h,by cases a <;> simp [put_add]⟩

theorem zeros_zero (f : Values) : zeros 0 f = f := by
  funext z
  apply propext
  constructor
  · rintro ⟨a,h,rfl⟩
    cases a <;> exact h
  · intro h
    exact ⟨z,h,by cases z <;> rfl⟩

abbrev feed (v : Word) : Values := pow 1 (zeros 1 (T v))

theorem skip (i : Nat) (v : Word) :
    feed (toggle (pairBlock i v)) =
    zeros (2*i) (feed (O :: I :: v)) := by
  induction i with
  | zero => rw [zeros_zero]; rfl
  | succ i ih =>
    rw [Nat.mul_succ, Nat.add_comm (2*i),zeros_add,← ih]
    have h : toggle (pairBlock (i+1) v) = I :: O :: pairBlock i v := by
      rw [pairBlock,Nat.mul_succ]
      rfl
    have a : T (I :: O :: pairBlock i v) = val (I :: O :: I :: I :: pairBlock i v) :=
      base 0 (O :: pairBlock i v)
    have b : T (O :: I :: O :: I :: I :: pairBlock i v) =
        layer 1 (zeros 1 (T (I :: pairBlock i v))) := active 0 1 _
    have c : T (I :: pairBlock i v) = val (I :: O :: I :: toggle (pairBlock i v)) :=
      base 0 (pairBlock i v)
    unfold feed
    rw [h,a,zeros_val,pow_val]
    change T (O :: I :: O :: I :: I :: pairBlock i v) = _
    rw [b,c,zeros_val,layer,pow_val]
    change zeros 1 (T (argT 0 1 (toggle (pairBlock i v)))) = _
    rw [active,layer,← zeros_add]

theorem two_pop (r s j i : Nat) (v : Word) :
    layer (r+1) (zeros (2*s) (val (answer (pairBlock j (pairBlock i v))))) =
    layer r (layer s (layer j (zeros (2*i) (feed (O :: I :: v))))) := by
  rw [pop,← skip]
  unfold layer
  rw [pow_succ j]

abbrev mark (w : Word) : Word := I :: O :: w
abbrev delta (v : Word) : Word := I :: toggle v

theorem push_direct (s : Nat) (w : Word) :
    T (put O (2*s) (mark w)) = val (mark (pairBlock s w)) := base s (O :: w)

theorem pop_direct (s j i : Nat) (v : Word) :
    T (put O (2*s+1) (mark (pairBlock j (pairBlock i v)))) =
    layer s (layer j (zeros (2*i) (feed (O :: I :: v)))) := by
  change T (argT s (2*j+1) (I :: pairBlock i v)) = _
  rw [active]
  have h : T (I :: pairBlock i v) = val (I :: O :: I :: toggle (pairBlock i v)) :=
    base 0 (pairBlock i v)
  rw [h,zeros_val,layer_succ]
  change layer s (T (argT j 1 (toggle (pairBlock i v)))) = _
  rw [active,← skip]
  unfold layer
  rw [pow_succ j]

theorem seed_eq (l : Nat) (v : Word) :
    T (O :: I :: pairBlock l v) = val (answer (pairBlock l (delta v))) := by
  change T (argT 0 (2*l) (I :: v)) = _
  rw [active]
  have h : T (I :: v) = val (I :: O :: I :: toggle v) := base 0 v
  rw [h,zeros_val,layer,pow_val]
  have g : T (put O (2*l) (I :: O :: I :: toggle v)) =
      val (mark (pairBlock l (delta v))) := push_direct l _
  rw [g,zeros_val]
  rfl

theorem rich (s j i l : Nat) (v : Word) :
    T (put O (2*s+1) (mark (pairBlock j (pairBlock i (pairBlock l v))))) =
    layer s (layer j (val (put O (2*i) (mark (pairBlock 1 (pairBlock l (delta v))))))) := by
  rw [pop_direct,feed,seed_eq,zeros_val,pow_val]
  have a : T (put O 1 (answer (pairBlock l (delta v)))) =
      val (mark (pairBlock 1 (pairBlock l (delta v)))) := push_direct 1 _
  rw [a,zeros_val]

theorem short (s j i : Nat) (v : Word) :
    T (put O (2*s+1) (mark (pairBlock j (pairBlock i (I :: v))))) =
    layer s (layer j (zeros (2*i) (pow 1 (zeros 2 (pow 1 (T v)))))) := by
  rw [pop_direct,feed]
  change layer s (layer j (zeros (2*i) (pow 1 (zeros 1 (T (argT 0 0 v)))))) = _
  rw [active,zeros_zero]
  unfold layer
  rw [← zeros_add]

end Decidability.M4N2.Gliders.Scan.T19.Power.Difference.Blocks
