import Decidability.M4N2.Few.F12.Check

/-!
# The prefix produced by growth

A result always starts with Rⁱ TRR for some positive i. The next
part starts with TR or is itself a growth result. This last case
matters even on finite words.
-/

namespace Decidability.M4N2.Few.F12

open Cmd Out

def Out.more (z : Stack) : Out → Out
  | done => done
  | three k => three (k ++ z)
  | four k => four (k ++ z)

theorem Scan.append {k u} (p : Scan k u) (z : Stack) (ne : u ≠ done) :
    Scan (k ++ z) (u.more z) := by
  induction p with
  | tr => exact .tr
  | tt g ih =>
    cases ‹Out› with
    | done => exact (ne rfl).elim
    | three | four => exact .tt (ih (by intro h; cases h))
  | rr3 g ih => exact .rr3 (ih (by intro h; cases h))
  | rr4 g j ih jh =>
    cases ‹Out› with
    | done => exact (ne rfl).elim
    | three | four => exact .rr4 (ih (by intro h; cases h)) (jh (by intro h; cases h))
  | rt3 g ih => exact .rt3 (ih (by intro h; cases h))
  | rt43 g j ih jh => exact .rt43 (ih (by intro h; cases h)) (jh (by intro h; cases h))
  | rt44 g j p ih jh ph =>
    cases ‹Out› with
    | done => exact (ne rfl).elim
    | three | four =>
      exact .rt44 (ih (by intro h; cases h)) (jh (by intro h; cases h)) (ph (by intro h; cases h))
  | _ => exact (ne rfl).elim

theorem Next.append {u k} (h : Next u k) (z : Stack) : Next (u ++ z) (k ++ z) := by
  cases h with
  | mk g j => exact .mk (g.append z (by intro h; cases h)) (j.append z (by intro h; cases h))

def lead : Nat → Stack → Stack
  | 0, k => k
  | n+1, k => R :: lead n k

inductive Tail : Stack → Prop where
  | tr : Tail (T :: R :: w)
  | nested : Next w k → Tail w

def Pattern (w : Stack) : Prop :=
  ∃ n a, w = lead n (T :: R :: R :: a) ∧ Tail a

theorem pair_four {k v} (h : Scan (pair k) (four v)) : Tail v := by
  generalize e : four v = u at h
  cases h with
  | last => cases e
  | rr3 => cases e; exact .tr
  | rr4 g j =>
    cases ‹Out› <;> cases e
    exact .nested (.mk g j)

theorem r_three {k v} (h : Scan (R :: k) (three v)) :
    ∃ a, v = R :: a ∧ Tail a := by
  generalize e : three v = u at h
  cases h with
  | rr4 g j =>
    cases ‹Out› <;> cases e
    exact ⟨_, rfl, pair_four j⟩
  | rt44 g j p =>
    cases ‹Out› <;> cases e
    exact ⟨_, rfl, pair_four p⟩
  | _ => cases e

def Form : Out → Prop
  | done => True
  | three v => ∃ a, v = R :: a ∧ Pattern a
  | four v => Pattern v

theorem Form.one {u} (h : Form u) : Form (one u) := by
  cases u with
  | done => trivial
  | three v =>
    obtain ⟨a,rfl,n,t,rfl,p⟩ := h
    exact ⟨n+1,t,rfl,p⟩
  | four v => exact ⟨v,rfl,h⟩

theorem Scan.triple_form {k u} (p : Scan k u) : ∀ t, k = triple t → Form u := by
  induction p with
  | rr3 g ih =>
    intro t h
    cases h
    obtain ⟨a,rfl,j⟩ := r_three g
    exact ⟨0,a,rfl,j⟩
  | rr4 g j ih jh =>
    intro _ _
    exact (jh _ rfl).one
  | last => exact fun _ _ => True.intro
  | _ => intro _ h; cases h

theorem Next.shape {u k} (h : Next u k) :
    ∃ n a, u = lead (n+1) (T :: R :: R :: a) ∧ Tail a := by
  cases h with
  | mk g j =>
    obtain ⟨a,rfl,n,t,rfl,p⟩ := j.triple_form _ rfl
    exact ⟨n,t,rfl,p⟩

theorem next_iff {u k} :
    Next u k ↔ Scan (pair k) (four u) ∧ ∃ w, u = R :: w := by
  constructor
  · intro h
    obtain ⟨n,a,e,_⟩ := h.shape
    cases h with
    | mk g j => exact ⟨.rr4 g j,_,e⟩
  · rintro ⟨g,w,rfl⟩
    generalize e : four (R :: w) = u at g
    cases g with
    | rr4 p j =>
      cases ‹Out› <;> cases e
      exact .mk p j
    | _ => cases e

/-- The non-nested odd case alternates between two types of return.
The 3 return also describes the glider on the actual wall. -/
def Blocked (k : Stack) : Prop :=
  ∃ w, Scan k (three (R :: T :: R :: w)) ∨ Scan k (four (T :: R :: R :: T :: R :: w))

theorem odd_base (w) : Scan (R :: T :: R :: R :: T :: R :: w)
    (three (R :: T :: R :: T :: T :: T :: w)) := by
  have g : Scan [R,T,R,R,T,R] (three [R,T,R,T,T,T]) := scan_iff.mp (by decide +kernel)
  exact g.append w (by intro h; cases h)

theorem Blocked.pair {k} (h : Blocked k) : Blocked (pair k) := by
  obtain ⟨w,g | g⟩ := h
  · exact ⟨w, .inr (.rr3 g)⟩
  · exact ⟨R :: T :: R :: T :: T :: T :: w, .inl (.rr4 g (.rr3 (odd_base w)))⟩

theorem Blocked.last {k} (h : Blocked k) : grow k = none := by
  obtain ⟨w,g | g⟩ := h
  · unfold grow
    rw [scan_iff.mpr g]
  · have j := Scan.rr3 (odd_base w)
    unfold grow
    rw [scan_iff.mpr g]
    dsimp only
    rw [scan_iff.mpr j]

theorem odd_stop (n w) : grow (lead (2*n+1) (T :: R :: R :: T :: R :: w)) = none := by
  apply Blocked.last
  induction n with
  | zero => exact ⟨_, .inl (odd_base w)⟩
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+2 by omega]
    exact ih.pair

/-- Only simple even tops and nested returns still require a proof. -/
structure Remaining : Prop where
  even : ∀ n w, Acc Next (lead (2*n+2) (T :: R :: R :: T :: R :: w))
  nested : ∀ n {w k}, Next w k → Acc Next (lead (n+1) (T :: R :: R :: w))

theorem termination_iff : Termination ↔ Remaining := by
  constructor
  · intro h
    exact ⟨fun _ _ => h.apply _, fun _ {_ _} _ => h.apply _⟩
  · intro h
    constructor
    intro k
    constructor
    intro u p
    obtain ⟨n,a,rfl,t⟩ := p.shape
    cases t with
    | nested g => exact h.nested n g
    | @tr w =>
      by_cases m : n % 2 = 0
      · rw [show n+1 = 2*(n/2)+1 by omega]
        constructor
        intro v g
        have e := grow_iff.mpr g
        rw [odd_stop] at e
        cases e
      · rw [show n+1 = 2*(n/2)+2 by omega]
        exact h.even _ w

end Decidability.M4N2.Few.F12
