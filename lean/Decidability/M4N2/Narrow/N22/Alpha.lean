import Decidability.M4N2.Narrow.N22.Prefixes

/-!
# Probes on the Alpha tail

A probe on two leading ones always returns in C. For Alpha applied
to a term the possible indices narrow enough to control a pair
of further responses.
-/

namespace Decidability.M4N2.Narrow.N22

open Out

variable {i j k : Nat} {x y z : Word} {a : Out}

theorem invWW (h : Probe (W (W x)) a) :
    (∃ y, Read x (d y) ∧ a = c (S 0 (W y))) ∨
    ∃ y b, Read x (c y) ∧ Probe (W (W y)) b ∧ a = m (m b) := by
  rcases invProbe h with ⟨_,g,rfl⟩ | ⟨_,_,g,v,rfl⟩ <;> cases invW g
  rcases invProbe v with ⟨_,f,rfl⟩ | ⟨_,_,f,p,rfl⟩ <;>
    obtain ⟨b,t,e⟩ := invQ f <;> cases b <;> cases e
  · exact .inl ⟨_,t,rfl⟩
  · exact .inr ⟨_,_,t,p,rfl⟩

theorem noWW (h : Probe (W (W x)) (d y)) : False := by
  generalize e : mass x = n
  induction n using Nat.strongRecOn generalizing x y with
  | _ n ih =>
    rcases invWW h with ⟨_,_,b⟩ | ⟨z,a,t,p,b⟩
    · cases b
    cases a <;> cases b
    have := t.size_eq
    simp only [size] at this
    exact ih (mass z) (by omega) p rfl

inductive Quiet : Word → Prop where
  | s {n : Nat} {w : Word} : Quiet (S n w)
  | ww {w : Word} : Quiet (W (W w))

theorem Quiet.noD (q : Quiet x) (h : Probe x (d y)) : False := by
  cases q with
  | s => obtain ⟨_,_,_,e⟩ := probeS h; cases e
  | ww => exact noWW h

theorem Quiet.resp (q : Quiet x) (r : R i x j y) (l : i ≤ 1) :
    j = 0 ∧ ∃ n w, y = S n w := by
  cases r with
  | high => exfalso; omega
  | low => exact ⟨rfl,_,_,rfl⟩
  | more _ p _ => exact (q.noD p).elim

theorem R.high_eq (r : R (i+2) x j y) : j = 0 ∧ y = W (headS i x) := by
  cases r with
  | high => exact ⟨rfl,rfl⟩
  | low | more => exfalso; omega

def Clean (i : Nat) (x : Word) : Prop :=
  ∀ {j y}, R i x j y → (j = 0 ∧ Quiet y) ∨ j = 1

theorem cleanOne (b : Base x) : Clean 1 (W x) := by
  intro j y r
  cases r with
  | low => exact .inl ⟨rfl,.s⟩
  | @more _ i k _ t _ _ p u =>
    apply Or.inr
    cases i with
    | succ i => rw [u.high_eq.1]
    | zero =>
      rcases invProbe p with ⟨_,g,e⟩ | ⟨_,a,_,s,e⟩
      · have : Function.Injective (S 0) := by
          intro w v eq
          simpa [S,U,W] using eq
        have eq := this (Out.d.inj e)
        subst t
        obtain ⟨_,_,rfl⟩ := b.c_next g
        rw [(Quiet.resp .s u (by decide)).1]
      · cases a <;> cases e

theorem cleanAlpha (t : Term x) (p : Probe (Alpha x) a) :
    ∃ i y, a = c (S i y) ∧ Clean i y := by
  rcases invWW p with ⟨_,g,rfl⟩ | ⟨_,_,g,v,rfl⟩ <;>
    obtain ⟨b,f,e⟩ := invQ g <;> cases b <;> cases e
  · refine ⟨0,_,rfl,?_⟩
    intro j y r
    obtain ⟨rfl,_,_,rfl⟩ := Quiet.resp .ww r (by decide)
    exact .inl ⟨rfl,.s⟩
  · have l := t.read f
    rcases invWW v with ⟨_,g1,rfl⟩ | ⟨_,_,g1,u,rfl⟩
    · exact ⟨1,_,rfl,cleanOne (l.d_next g1)⟩
    obtain ⟨_,_,rfl⟩ := l.c_next g1
    rcases invWW u with ⟨_,_,rfl⟩ | ⟨_,_,g2,_,rfl⟩
    · refine ⟨2,_,rfl,?_⟩
      intro j y r
      obtain ⟨rfl,rfl⟩ := R.high_eq (i := 0) r
      exact .inl ⟨rfl,.ww⟩
    · cases invS g2

theorem S.inj {i j x y} : S i x = S j y → i = j ∧ x = y := by
  induction i generalizing j x y with
  | zero =>
    cases j with
    | zero => intro e; exact ⟨rfl, (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).2).2⟩
    | succ => intro e; cases (List.cons.inj e).1
  | succ i ih =>
    cases j with
    | zero => intro e; cases (List.cons.inj e).1
    | succ j =>
      intro eq
      obtain ⟨rfl,rfl⟩ := ih (List.cons.inj eq).2
      exact ⟨rfl,rfl⟩

theorem H.alpha (t : Term x) (h : H (Alpha x) k y) : k = 1 ∧ Quiet y := by
  cases h with
  | carry p | stop p => exact (noWW p).elim
  | twice p r u =>
    obtain ⟨_,_,e,v⟩ := cleanAlpha t p
    obtain ⟨rfl,rfl⟩ := S.inj (Out.c.inj e)
    rcases v r with ⟨rfl,q⟩ | rfl
    · obtain ⟨rfl,_,_,rfl⟩ := q.resp u (by decide)
      exact ⟨rfl,.s⟩
    · obtain ⟨rfl,rfl⟩ := R.high_eq (i := 0) u
      exact ⟨rfl,.ww⟩

end Decidability.M4N2.Narrow.N22
