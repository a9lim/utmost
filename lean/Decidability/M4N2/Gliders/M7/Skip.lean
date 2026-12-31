import Decidability.M4N2.Gliders.M7.Seven
import Decidability.M4N2.Gliders.M7.OddPair

/-!
# Compressing visits to the four-run family

An edge of Cross is one ordinary return from an uncovered word
and at most seven more returns up to the next uncovered word.
These are the only edges left to study.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant Utmost

def afterOdd (f : Test) : Test
  | 1 :: 0 :: w => f w
  | 1 :: 1 :: w => afterOdd f w
  | _ => false

theorem afterOdd_iff (f w) :
    afterOdd f w = true ↔ ∃ i x, w = oddRun i x ∧ f x = true := by
  constructor
  · intro h
    induction w using afterOdd.induct with
    | case1 => exact ⟨0,_,rfl,h⟩
    | case2 _ ih =>
      obtain ⟨i,x,rfl,e⟩ := ih h
      exact ⟨i+1,x,rfl,e⟩
    | case3 => rw [afterOdd] at h <;> first | assumption | contradiction
  · rintro ⟨i,x,rfl,h⟩
    induction i with
    | zero => exact h
    | succ i ih => exact ih

def atOne : Test
  | 1 :: _ => true
  | 0 :: 0 :: w => atOne w
  | _ => false

theorem atOne_iff (w) : atOne w = true ↔ ∃ m x, w = zeros (2*m) (I :: x) := by
  constructor
  · intro h
    induction w using atOne.induct with
    | case1 => exact ⟨0,_,rfl⟩
    | case2 _ ih =>
      obtain ⟨m,x,rfl⟩ := ih h
      exact ⟨m+1,x,rfl⟩
    | case3 => rw [atOne] at h <;> first | assumption | contradiction
  · rintro ⟨m,x,rfl⟩
    induction m with
    | zero => rfl
    | succ m ih => exact ih

def covered : Test
  | 0 :: 0 :: 1 :: w => afterOdd (afterOdd (afterOdd atOne)) w
  | _ => false

theorem covered_iff (w) : covered w = true ↔ Covered w := by
  constructor
  · intro h
    unfold covered at h
    split at h
    · obtain ⟨b,t,rfl,h₁⟩ := (afterOdd_iff _ _).mp h
      obtain ⟨i,u,rfl,h₂⟩ := (afterOdd_iff _ _).mp h₁
      obtain ⟨j,v,rfl,h₃⟩ := (afterOdd_iff _ _).mp h₂
      obtain ⟨m,x,rfl⟩ := (atOne_iff _).mp h₃
      exact ⟨b,i,j,m,x,rfl⟩
    · contradiction
  · rintro ⟨b,i,j,m,x,rfl⟩
    exact (afterOdd_iff _ _).mpr ⟨b,_,rfl,
      (afterOdd_iff _ _).mpr ⟨i,_,rfl,
        (afterOdd_iff _ _).mpr ⟨j,_,rfl,(atOne_iff _).mpr ⟨m,x,rfl⟩⟩⟩⟩

def Cross (z x : Word) : Prop :=
  covered x = false ∧ covered z = false ∧
  ∃ y n, Step y x ∧ Streak n y z ∧ n ≤ 7

def Outside : Prop :=
  ∀ a b i j t, covered (oddPair a b i j t) = false → Acc Cross (oddPair a b i j t)

variable {x y z : Word} {n : Nat}

theorem compressFrom (p : Acc Step x) :
    ∀ {n z}, Streak n x z → Acc Cross z := by
  induction p with
  | intro w _ ih =>
    intro n z h
    cases h with
    | done =>
      constructor
      rintro z ⟨_,_,u,k,s,f,_⟩
      exact ih u s f
    | more s h => exact ih _ s h

theorem restore (x : Word)
    (out : ∀ n z, Streak n x z → covered z = false → Acc Step z) :
    Acc Step x := by
  suffices ∀ m w, (∀ n z, Streak n w z → n ≤ m) →
      (∀ n z, Streak n w z → covered z = false → Acc Step z) → Acc Step w from
    this 7 x (fun _ _ h => h.le_seven) out
  intro m
  induction m with
  | zero =>
    intro w bound stop
    cases e : covered w with
    | false => exact stop _ _ .done e
    | true =>
      obtain ⟨b,i,j,m,t,rfl⟩ := (covered_iff _).mp e
      constructor
      intro y p
      exact False.elim (Nat.not_succ_le_zero _ (bound _ _ (.more p .done)))
  | succ m ih =>
    intro w bound stop
    cases e : covered w with
    | false => exact stop _ _ .done e
    | true =>
      obtain ⟨b,i,j,m,t,rfl⟩ := (covered_iff _).mp e
      constructor
      intro y p
      exact ih y (fun _ _ h => Nat.le_of_succ_le_succ (bound _ _ (.more p h)))
        fun _ _ h => stop _ _ (.more p h)

theorem expand (p : Acc Cross x) (e : covered x = false) : Acc Step x := by
  induction p with
  | intro w _ ih =>
    constructor
    intro y s
    apply restore
    intro n z h f
    exact ih z ⟨e,f,y,n,s,h,h.le_seven⟩ f

theorem Streak.last (h : Streak n x z) :
    (∃ w, Step x (P w)) → ∃ w, Step z (P w) := by
  induction h with
  | done => exact id
  | more p _ ih => exact fun _ => ih ⟨_,p⟩

theorem outside_iff : Outside ↔ Termination := by
  constructor
  · intro h a b t
    constructor
    intro w s
    constructor
    intro y p
    obtain ⟨k,c,i,j,u,rfl⟩ := two_odd s.2 p.2
    suffices Acc Step (oddPair k c i j u) from this.inv p
    apply restore
    intro n z d e
    apply expand _ e
    generalize eq : oddPair k c i j u = xx at d
    cases d with
    | done =>
      rw [← eq] at e ⊢
      exact h k c i j u e
    | more f g =>
      obtain ⟨v,q⟩ := g.last ⟨_,f⟩
      constructor
      intro r jmp
      obtain ⟨_,_,a,_,_⟩ := jmp.2.2
      obtain ⟨l,m,i,j,d,rfl⟩ := two_odd q.2 a.2
      exact (h l m i j d e).inv jmp
  · intro h a b i j t _
    exact compressFrom (h a b _) .done

theorem decided_of_outside (h : Outside) :
    MachineDecidedBy (TM.ofCode 4 2 255486813) (decider (outside_iff.mp h)) :=
  decided_of_termination _

end Decidability.M4N2.Gliders.M7
