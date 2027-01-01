import Decidability.M4N2.Narrow.N22.Beta

/-!
# Prefixes after a return

The three prefixes W, Q and U are closed under D returns. A C
return on any of them exposes an S. Adding copies of V in front
gives a larger class closed under both returns.
-/

namespace Decidability.M4N2.Narrow.N22

open Out

inductive Base : Word → Prop where
  | w : Base (W x)
  | q : Base (Q x)
  | u : Base (U x)

variable {i j k : Nat} {x y z : Word} {a : Out}

theorem baseS (i x) : Base (S i x) := by
  cases i
  · exact .u
  · exact .w

theorem Base.d_next (b : Base x) (g : G x (d y)) : Base y := by
  cases b with
  | w => cases invW g; exact .q
  | q => cases probeShape g; exact baseS _ _
  | u =>
    rcases invU g with ⟨_,_,e⟩ | ⟨_,a,_,_,e⟩
    · cases e; exact .u
    · cases a <;> cases e
      exact .w

theorem Base.c_next (b : Base x) (g : G x (c y)) : ∃ i t, y = S i t := by
  cases b with
  | w => cases invW g
  | q => cases probeShape g; exact ⟨_,_,rfl⟩
  | u =>
    rcases invU g with ⟨_,_,e⟩ | ⟨_,a,_,p,e⟩
    · cases e
    · cases a <;> cases e
      cases probeShape p
      exact ⟨_,_,rfl⟩

theorem Term.read (t : Term x) (g : Read x (d y)) : Base y := by
  cases t with
  | @s i w =>
    cases invS g
    match i with
    | 0 => exact .w
    | 1 => exact .u
    | _+2 => exact .q
  | alpha => cases invW g; exact .q
  | beta =>
    rcases invBeta g with ⟨_,_,_,e⟩ | ⟨_,_,_,_,_,_,e⟩ <;> cases e
    · exact .u
    · exact .w
  | gamma => obtain ⟨_,_,_,e⟩ := probeS g; cases e

inductive Depth : Nat → Word → Prop where
  | base {w : Word} : Base w → Depth 0 w
  | next {n : Nat} {w : Word} : Depth n w → Depth (n+1) (V w)

def After (n : Nat) : Out → Prop
  | d t => ∃ k, k ≤ n ∧ Depth k t
  | c t => ∃ k, k ≤ n - 1 ∧ Depth k t

theorem Depth.after (b : Depth i x) : ∀ {a}, G x a → After i a := by
  induction i using Nat.strongRecOn generalizing x with
  | _ n ih =>
    intro a h
    cases b with
    | base r =>
      cases a with
      | d => exact ⟨0, Nat.le_refl _, .base (r.d_next h)⟩
      | c =>
        obtain ⟨_,_,rfl⟩ := r.c_next h
        exact ⟨0, Nat.le_refl _, .base (baseS _ _)⟩
    | @next n w r =>
      rcases invG h with ⟨_,_,rfl⟩ | ⟨_,_,g,t,rfl⟩ | ⟨_,_,a,g,t,u,rfl⟩
      · exact ⟨0, Nat.zero_le _, .base .u⟩
      · obtain ⟨j,l,b⟩ := ih n (by omega) r g
        obtain ⟨k,m,f⟩ := ih j (by omega) b t
        exact ⟨k+1, by omega, .next f⟩
      · obtain ⟨j,l,b⟩ := ih n (by omega) r g
        obtain ⟨k,m,f⟩ := ih j (by omega) b t
        cases a with
        | c => exact ⟨0, Nat.zero_le _, .base .w⟩
        | d =>
          obtain ⟨q,v,s⟩ := ih k (by omega) f u
          exact ⟨q, by omega, s⟩

def payload : Out → Word
  | d t | c t => t

theorem Read.depth (g : Read x a) : ∃ n, Depth n (payload a) := by
  induction g with
  | hit => exact ⟨_,.base .q⟩
  | first => exact ⟨_,.base .u⟩
  | second _ _ _ ih =>
    obtain ⟨_,f⟩ := ih
    exact ⟨_,.next f⟩
  | @zero _ a _ ih | @third _ _ _ a _ _ _ _ _ ih =>
    cases a with
    | c => exact ⟨_,.base .w⟩
    | d => exact ih

end Decidability.M4N2.Narrow.N22
