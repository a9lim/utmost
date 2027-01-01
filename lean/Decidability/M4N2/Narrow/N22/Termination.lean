import Decidability.M4N2.Narrow.N22.Pairs

/-!
# Termination on digit words

A U prefix passes on D returns unchanged. A V prefix can persist
only through pairs of returns. W starts a probe, which reduces
the mass of the tail after removing the new S prefix.
-/

namespace Decidability.M4N2.Narrow.N22

open Out

def Step (y x : Word) := G x (d y)

variable {x y : Word}

theorem accW (h : Acc Step (Q x)) : Acc Step (W x) := by
  constructor
  intro _ p
  cases invW p
  exact h

theorem accProbeS (i x) : Acc Step (Q (S i x)) := by
  constructor
  intro _ p
  obtain ⟨_,_,_,e⟩ := probeS p
  cases e

theorem accU (h : Acc Step x) : Acc Step (U x) := by
  induction h with
  | intro x _ ih =>
    constructor
    intro _ p
    rcases invU p with ⟨_,t,e⟩ | ⟨_,a,_,q,e⟩
    · cases e
      exact ih _ t
    · cases a <;> cases e
      cases probeShape q
      exact accW (accProbeS _ _)

theorem accProbe (x) : Acc Step (Q x) := by
  generalize e : mass x = n
  induction n using Nat.strongRecOn generalizing x with
  | _ n ih =>
    constructor
    intro _ p
    cases probeShape p with
    | @d i y =>
      cases i with
      | zero => exact accU (accW (ih _ (e ▸ tail_lt p) y rfl))
      | succ i => exact accW (accProbeS _ _)

/-- Count V prefixes, looking through U and stopping at W or Q. -/
inductive Grade : Nat → Word → Prop where
  | short {n : Nat} {w : Word} : w.length ≤ 2 → Grade n w
  | w {n : Nat} {x : Word} : Grade n (W x)
  | q {n : Nat} {x : Word} : Grade n (Q x)
  | u {n : Nat} {x : Word} : Grade n x → Grade n (U x)
  | v {n : Nat} {x : Word} : Grade n x → Grade (n+1) (V x)

theorem Grade.up {n} (g : Grade n x) : Grade (n+1) x := by
  induction g with
  | short l => exact .short l
  | w => exact .w
  | q => exact .q
  | u _ ih => exact .u ih
  | v _ ih => exact .v ih

theorem gradeS (n i x) : Grade n (S i x) := by
  cases i
  · exact .u .w
  · exact .w

theorem readShort {a} (h : Read x a) : 2 ≤ x.length := by
  induction h <;> simp [W] at * <;> omega

theorem shortHit {a} (l : x.length ≤ 2) (p : G x a) : ∃ t, a = d (Q t) := by
  cases p with
  | hit => exact ⟨_,rfl⟩
  | first h | second h | third h =>
    have := readShort h
    simp at l
    exfalso
    omega

theorem Grade.after {n} (b : Grade n x) : ∀ {a}, G x a → Grade n (payload a) := by
  induction n using Nat.strongRecOn generalizing x with
  | _ n prev =>
    induction b with
    | short l =>
      intro a p
      obtain ⟨_,rfl⟩ := shortHit l p
      exact .q
    | w => intro a p; cases invW p; exact .q
    | q => intro a p; cases probeShape p <;> exact gradeS _ _ _
    | u _ ih =>
      intro a p
      rcases invU p with ⟨_,g,rfl⟩ | ⟨_,b,_,h,rfl⟩
      · exact .u (ih prev g)
      · cases probeShape h
        · exact gradeS _ _ _
        · exact .w
    | @v k _ f _ =>
      intro a p
      have ih : ∀ {w}, Grade k w → ∀ {v}, G w v → Grade k (payload v) := prev k (by omega)
      rcases invG p with ⟨_,g,rfl⟩ | ⟨_,_,g,t,rfl⟩ | ⟨_,_,a,g,t,u,rfl⟩
      · exact .u (ih f g).up
      · exact .v (ih (ih f g) t)
      · cases a with
        | c => exact .w
        | d => exact (ih (ih (ih f g) t) u).up

theorem accV {n} (prev : ∀ {w}, Grade n w → Acc Step w) (b : Grade n x) :
    Acc Step (V x) := by
  induction dcAll x with
  | intro x _ ih =>
    constructor
    intro _ p
    rcases invG p with ⟨_,h,e⟩ | ⟨_,_,g,t,e⟩ | ⟨_,_,a,_,_,_,e⟩
    · cases e
      exact accU (prev (b.after h))
    · cases e
      exact ih _ (.pair g t) ((b.after g).after t)
    · cases a <;> cases e
      exact accW (accProbe _)

theorem Grade.acc {n} (b : Grade n x) : Acc Step x := by
  induction n using Nat.strongRecOn generalizing x with
  | _ n prev =>
    induction b with
    | short l =>
      constructor
      intro _ p
      obtain ⟨_,e⟩ := shortHit l p
      cases e
      exact accProbe _
    | w => exact accW (accProbe _)
    | q => exact accProbe _
    | u _ ih => exact accU (ih prev)
    | v g _ => exact accV (prev _ (by omega)) g

theorem bit : ∀ i : Fin 2, i = O ∨ i = I := by decide

theorem graded (x) : ∃ n, Grade n x := by
  match x with
  | [] => exact ⟨0,.short (by decide)⟩
  | [_] => exact ⟨0,.short (by simp)⟩
  | [_,_] => exact ⟨0,.short (by simp)⟩
  | i :: j :: k :: w =>
    rcases bit i with rfl | rfl
    · rcases bit j with rfl | rfl
      · rcases bit k with rfl | rfl
        · exact ⟨0,.q⟩
        · obtain ⟨_,b⟩ := graded w
          exact ⟨_,.u b⟩
      · obtain ⟨_,b⟩ := graded (k :: w)
        exact ⟨_,.v b⟩
    · exact ⟨0,.w⟩

theorem termination (x) : Acc Step x := by
  obtain ⟨_,b⟩ := graded x
  exact b.acc

end Decidability.M4N2.Narrow.N22
