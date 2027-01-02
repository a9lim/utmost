import Decidability.M4N2.Gliders.T19M7.Words.T19Stack

/-!
# Compiling programs for J into ordinary input strings

A program is a word over two instructions. An O invokes J and an I
prepends a one. Programs are written in function composition order.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Program

open Utmost

abbrev Values := Option Word → Prop

def plus (k : Nat) (f : Values) : Values :=
  fun z => ∃ a, f a ∧ z = a.map (put I k)

def times (n : Nat) (f : Values) : Values :=
  fun z => (f none ∧ z = none) ∨ ∃ w, f (some w) ∧ Many n w z

theorem times_zero (f : Values) : times 0 f = f := by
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

theorem times_succ (n : Nat) (f : Values) : times (n+1) f = times 1 (times n f) := by
  funext z
  apply propext
  constructor
  · rintro (⟨a,rfl⟩ | ⟨v,a,q⟩)
    · exact .inl ⟨.inl ⟨a,rfl⟩,rfl⟩
    · induction n generalizing f v with
      | zero => rw [times_zero]; exact .inr ⟨_,a,q⟩
      | succ n ih =>
        cases q with
        | halt _ d => exact .inl ⟨.inr ⟨_,a,.halt _ d⟩,rfl⟩
        | cons d p =>
          rcases ih (J v) _ d p with ⟨q,rfl⟩ | ⟨y,q,h⟩
          · rcases q with ⟨t,_⟩ | ⟨w,t,r⟩
            · exact .inl ⟨.inr ⟨_,a,.halt _ t⟩,rfl⟩
            · exact .inl ⟨.inr ⟨_,a,.cons t r⟩,rfl⟩
          · rcases q with ⟨_,e⟩ | ⟨w,t,r⟩
            · contradiction
            exact .inr ⟨_,.inr ⟨_,a,.cons t r⟩,h⟩
  · rintro (⟨q,rfl⟩ | ⟨y,q,h⟩)
    · rcases q with ⟨t,_⟩ | ⟨w,t,r⟩
      · exact .inl ⟨t,rfl⟩
      exact .inr ⟨_,t,r.snocStop⟩
    · rcases q with ⟨_,e⟩ | ⟨w,t,r⟩
      · contradiction
      cases h with
      | halt _ d => exact .inr ⟨_,t,r.snoc d⟩
      | cons d p => cases p; exact .inr ⟨_,t,r.snoc d⟩

theorem arg_form (r s : Nat) (w : Word) :
    arg r s w = put I (2*r+1) (O :: gap s w) := by
  rw [put, ← put_end]
  rfl

theorem arg_inj {r s r' s' : Nat} {w w' : Word}
    (e : arg r s w = arg r' s' w') : r = r' ∧ s = s' ∧ w = w' := by
  rw [arg_form,arg_form] at e
  obtain ⟨a,b⟩ := ones_eq e
  exact ⟨by omega,zeros_eq b⟩

/-- The extra stop at 1001 agrees with the unrolled rule.
Its two children are J(ε) = 001 and J(1001) = stop. -/
theorem expand (r s : Nat) (w : Word) :
    J (arg r s w) = plus 1 (times (r+1) (plus s (J w))) := by
  funext z
  apply propext
  constructor
  · intro j
    generalize e : arg r s w = v at j
    cases j with
    | eof i =>
      rw [arg_form] at e
      exact (ones_nil_ne _ _ _ e).elim
    | zero i _ =>
      rw [arg_form] at e
      have := (ones_eq e).1
      exfalso
      omega
    | last i k =>
      rw [arg_form,put_end] at e
      cases k with
      | zero => exact (ones_nil_ne _ (2*i+1) _ e).elim
      | succ k =>
        have a := (ones_eq (j := 2*i+1) e).2
        exact (LongGap.nil_ne_gap _ _ _ a.symm).elim
    | wall =>
      obtain ⟨rfl,rfl,rfl⟩ := arg_inj (r' := 0) (s' := 1) (w' := []) e
      exact ⟨none,.inr ⟨_,⟨_,J.eof 0,rfl⟩,.halt _ .wall⟩,rfl⟩
    | inner v k h =>
      obtain ⟨rfl,rfl,rfl⟩ := arg_inj e
      exact ⟨none,.inl ⟨⟨none,h,rfl⟩,rfl⟩,rfl⟩
    | call v k h m =>
      obtain ⟨rfl,rfl,rfl⟩ := arg_inj e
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

/-- Execute P after the initial call J(x). -/
def execute : Word → Word → Values
  | [], x => J x
  | b :: p, x =>
    if b = O then times 1 (execute p x) else plus 1 (execute p x)

/-- Encode the program in bits, followed by 01 and arbitrary data. -/
def pack : Word → Word → Word
  | [], x => O :: I :: x
  | b :: p, x =>
    if b = O then I :: I :: pack p x else O :: pack p x

theorem plus_zero (f : Values) : plus 0 f = f := by
  funext z
  apply propext
  constructor
  · rintro ⟨a,h,rfl⟩
    cases a <;> exact h
  · intro h
    exact ⟨z,h,by cases z <;> rfl⟩

theorem plus_add (n k : Nat) (f : Values) :
    plus (n+k) f = plus n (plus k f) := by
  funext z
  apply propext
  constructor
  · rintro ⟨a,h,rfl⟩
    refine ⟨_,⟨a,h,rfl⟩,?_⟩
    cases a <;> simp [put_add]
  · rintro ⟨_,⟨a,h,rfl⟩,rfl⟩
    exact ⟨a,h,by cases a <;> simp [put_add]⟩

theorem pack_zero (n : Nat) (p x : Word) :
    pack (put O n p) x = put I (2*n) (pack p x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    change I :: I :: pack (put O n p) x = _
    rw [ih]
    rfl

theorem pack_one (n : Nat) (p x : Word) :
    pack (put I n p) x = put O n (pack p x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change O :: pack (put I n p) x = _
    rw [ih]
    rfl

theorem exec_zero (n : Nat) (p x : Word) :
    execute (put O n p) x = times n (execute p x) := by
  induction n with
  | zero => rw [times_zero]; rfl
  | succ n ih =>
    change times 1 (execute (put O n p) x) = _
    rw [ih, times_succ n]

theorem exec_one (n : Nat) (p x : Word) :
    execute (put I n p) x = plus n (execute p x) := by
  induction n with
  | zero => rw [plus_zero]; rfl
  | succ n ih =>
    change plus 1 (execute (put I n p) x) = _
    rw [ih, ← plus_add,Nat.add_comm]

theorem atom (r s : Nat) (x : Word) :
    J (I :: pack (put O r (put I s [])) x) =
    plus 1 (times 1 (execute (put O r (put I s [])) x)) := by
  rw [pack_zero,pack_one,← put_end,exec_zero,exec_one,← times_succ r]
  change J (put I (2*r) (I :: put O s (O :: I :: x))) = _
  rw [put_end O]
  exact expand r s x

/-- J(1 φ(P) 01 x) = 1 J P J(x), as an equality of result sets.
The equality covers success, a propagated stop and a missing result. -/
theorem compile (p x : Word) :
    J (I :: pack p x) = plus 1 (times 1 (execute p x)) := by
  generalize e : p.length = n
  induction n using Nat.strongRecOn generalizing p with
  | _ n ih =>
    subst n
    rcases split p with ⟨r,rfl⟩ | ⟨r,u,rfl⟩
    · exact atom r 0 x
    rcases leading u with ⟨s,rfl⟩ | ⟨s,v,rfl⟩
    · exact atom r (s+1) x
    have low : v.length < (put O r (I :: put I s (O :: v))).length := by
      simp only [length_put,List.length_cons]
      omega
    have hyp := ih _ low v rfl
    change J (I :: pack (put O r (put I (s+1) (O :: v))) x) =
      plus 1 (times 1 (execute (put O r (put I (s+1) (O :: v))) x))
    rw [pack_zero,pack_one,← put_end,exec_zero,exec_one,← times_succ r]
    change J (arg r s (I :: pack v x)) =
      plus 1 (times (r+1) (plus (s+1) (times 1 (execute v x))))
    rw [expand,hyp,← plus_add]

/-- The earlier stack notation lists the innermost frame first. -/
def frames : List Nat → Word → Word
  | [], p => p
  | k :: s, p => frames s (put I k (O :: p))

def blocks : List Nat → Word → Word
  | [], t => t
  | k :: s, t => blocks s (put O k (I :: I :: t))

theorem pack_frames (s : List Nat) (p x : Word) :
    pack (frames s p) x = blocks s (pack p x) := by
  induction s generalizing p with
  | nil => rfl
  | cons k s ih =>
    rw [frames,ih,pack_one]
    rfl

theorem peel {k : Nat} {s : List Nat} {f : Values} {z : Option Word}
    (h : times 1 (plus k f) z) (q : Continue s z) :
    ∃ v, f v ∧ Continue (k :: s) v := by
  rcases h with ⟨⟨a,g,e⟩,rfl⟩ | ⟨w,⟨a,g,e⟩,u⟩
  · cases a with
    | none => exact ⟨none,g,trivial⟩
    | some => contradiction
  · cases a with
    | none => contradiction
    | some y =>
      cases e
      refine ⟨_,g,?_⟩
      change End s (put I k y)
      cases u with
      | halt _ d => exact .halt d
      | cons d p => cases p; exact .start d q

theorem stack (s : List Nat) (p x : Word)
    (h : ∃ z, times 1 (execute (frames s p) x) z) :
    ∃ a, times 1 (execute p x) a ∧ Continue s a := by
  induction s generalizing p with
  | nil =>
    obtain ⟨a,h⟩ := h
    exact ⟨a,h,by cases a <;> trivial⟩
  | cons k s ih =>
    obtain ⟨a,g,c⟩ := ih _ h
    rw [exec_one] at g
    exact peel g c

theorem unpack (s : List Nat) (k : Nat) (x : Word)
    (h : ∃ z, J (I :: blocks s (gap (k+1) x)) z) :
    End (k :: s) x := by
  have eq : blocks s (gap (k+1) x) = pack (frames s (put I k [])) x := by
    rw [pack_frames,pack_one]
    change _ = blocks s (put O k (O :: I :: x))
    rw [put_end]
    rfl
  rw [eq,compile] at h
  obtain ⟨_,a,q,_⟩ := h
  obtain ⟨a,u,c⟩ := stack s (put I k []) x ⟨a,q⟩
  rw [exec_one] at u
  obtain ⟨_,j,k⟩ := peel u c
  exact .start j k

/-- The regular language 1 (0* 11)* 00 11 (0 (00)* 1)+. -/
def Restricted : Prop :=
  ∀ s c t, Odds t → ∃ z, J (I :: blocks s (O :: O :: I :: I :: odd c t)) z

theorem restricted_targets (h : Restricted) : Targets := by
  intro s r a b c t ht
  unfold afterTriple
  apply unpack
  exact h _ c t ht

theorem restricted_iff : Restricted ↔ Total .t19 :=
  ⟨fun h => targets_iff.mp (restricted_targets h),
   fun t _ _ _ _ => total_iff.mpr t _⟩

theorem decided_of_restricted (h : Restricted) :
    MachineDecidedBy (TM.ofCode 4 2 3854597411) (decider (restricted_iff.mp h)) :=
  code_decided _

end Decidability.M4N2.Gliders.Scan.T19.Power.Program
