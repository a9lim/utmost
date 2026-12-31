import Decidability.M4N2.Gliders.M7.Height

/-!
# Two forced odd runs

Once a word beginning in 00 has returned, its first even run of
ones is followed by an odd run. If it can return again, there
are two such odd runs, both terminated by zero.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant

def oddPair (a b i j : Nat) (x : Word) :=
  frame turn a b (oddRun i (oddRun j x))

variable {x y z : Word} {k b : Nat}

theorem head_eq {m c u v}
    (h : zeros k (evenRun b u) = zeros m (evenRun c v)) :
    k = m ∧ b = c ∧ u = v := by
  obtain ⟨rfl,e⟩ := zeros_unique h
  obtain ⟨e,rfl⟩ := ones_unique (n := 2*b+1) (m := 2*c+1) e
  exact ⟨rfl,by omega,rfl⟩

theorem peel (p : R turn (P x) y) :
    (∃ n c t, R turn x (zeros (2*n+1) (evenRun c t)) ∧
      y = O :: evenRun n (oddRun c t)) ∨
    (∃ a c t u, R turn x (frame turn a c t) ∧ R turn (frame turn a c t) u ∧
      y = O :: u) := by
  cases p with
  | pair r h =>
    cases h with
    | odd n s =>
      obtain ⟨k,c,t,e⟩ := shape r
      change zeros (2*n+1) (I :: s) = zeros k (O :: evenRun c t) at e
      rw [show zeros k (O :: evenRun c t) = zeros (k+1) (evenRun c t) by
        rw [show k+1 = 1+k by omega,zeros_add]; rfl] at e
      obtain ⟨_,rfl⟩ := zeros_unique e
      exact .inl ⟨n,c,t,r,rfl⟩
    | even q =>
      obtain ⟨a,c,t,rfl⟩ := consecutive (by decide : turn ≠ plain) r q
      exact .inr ⟨a,c,t,_,r,q,rfl⟩

theorem first_odd (p : R turn (P x) (zeros k (evenRun b y))) :
    ∃ i t, y = oddRun i t := by
  induction k generalizing x with
  | zero =>
    rcases peel p with ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,_,_,e⟩ <;> cases e
  | succ k ih =>
    rcases peel p with ⟨n,c,t,_,e⟩ | ⟨a,c,t,u,_,q,e⟩
    · obtain ⟨_,_,rfl⟩ := head_eq (m := 1) (c := n) e
      exact ⟨_,_,rfl⟩
    · have h := (List.cons.inj e).2
      subst u
      exact ih q

theorem strip_ones (n : Nat) (p : inner (ones n x) y) :
    ∃ t, inner x t ∧ y = zeros n t := by
  induction n generalizing y with
  | zero => exact ⟨_,p,rfl⟩
  | succ n ih =>
    change inner (I :: ones n x) y at p
    cases p with
    | even h =>
      cases h with
      | one q =>
        obtain ⟨u,f,rfl⟩ := ih q
        exact ⟨u,f,rfl⟩

theorem odd_after_even {c}
    (p : R turn (evenRun c x) (zeros (2*k+1) (evenRun b y))) :
    ∃ i t, y = oddRun i t := by
  cases p with
  | one h =>
    obtain ⟨u,q,e⟩ := strip_ones (2*c+1) h
    cases q with
    | odd n s =>
      change zeros (2*k+1) (evenRun b y) =
        zeros (2*c+1) (zeros 1 (evenRun n s)) at e
      rw [← zeros_add] at e
      have := (head_eq e).1
      exfalso
      omega
    | even r =>
      cases r with
      | @pair _ _ _ a d =>
        obtain ⟨m,f,t,h⟩ := shape d
        rw [h] at e
        change zeros (2*k+1) (evenRun b y) =
          zeros (2*c+1) (zeros 1 (zeros m (zeros 1 (evenRun f t)))) at e
        rw [← zeros_add, ← zeros_add, ← zeros_add] at e
        obtain ⟨_,_,rfl⟩ := head_eq e
        have fwd := Act.pair a d
        rw [h] at fwd
        exact first_odd (k := 1+m) (b := f) (by rw [zeros_add]; exact fwd)

theorem frame_odd {a c}
    (p : R turn (frame turn a c x) (zeros k (evenRun b y))) :
    ∃ i j t, y = oddRun i (oddRun j t) := by
  induction k generalizing a c x with
  | zero =>
    rcases peel p with ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,_,_,e⟩ <;> cases e
  | succ k ih =>
    rcases peel p with ⟨n,d,t,r,e⟩ | ⟨f,d,t,u,_,q,e⟩
    · obtain ⟨_,_,rfl⟩ := head_eq (m := 1) (c := n) e
      have aux : ∃ j w, t = oddRun j w := by
        cases a with
        | zero => exact odd_after_even (c := c) r
        | succ a => exact first_odd r
      obtain ⟨j,w,rfl⟩ := aux
      exact ⟨_,_,_,rfl⟩
    · have h := (List.cons.inj e).2
      subst u
      exact ih q

theorem two_odd (p : R turn (P x) y) (q : R turn y z) :
    ∃ a b i j t, y = oddPair a b i j t := by
  obtain ⟨a,b,t,rfl⟩ := consecutive (by decide : turn ≠ plain) p q
  rcases peel p with ⟨_,_,_,_,e⟩ | ⟨c,d,u,v,_,r,e⟩
  · cases e
  · have h := (List.cons.inj e).2
    subst v
    obtain ⟨i,j,x,rfl⟩ := frame_odd (k := 2*a+1) (b := b) r
    exact ⟨a,b,i,j,x,rfl⟩

end Decidability.M4N2.Gliders.M7
