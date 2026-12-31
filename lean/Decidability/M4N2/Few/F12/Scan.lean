/-!
# A left scan for #12 on isolated ones

A command T stands for 0 and R for 10, nearest cell first. Start in C
with a 1 immediately to the right, followed by arbitrary data. The scan
either exhausts the commands or hands control to B on 111 or 1111 in
front of the same data. The new commands weigh two or three less than
the old ones respectively, even in the rules with three recursive calls.
-/

namespace Decidability.M4N2.Few.F12

inductive Cmd where
  | T
  | R
  deriving DecidableEq, Repr

open Cmd

abbrev Stack := List Cmd

def mass : Stack → Nat
  | [] => 0
  | T :: k => mass k + 1
  | R :: k => mass k + 2

inductive Out where
  | done
  | three (k : Stack)
  | four (k : Stack)
  deriving DecidableEq, Repr

open Out

def push : Out → Out
  | done => done
  | three k => three (R :: k)
  | four k => four (R :: k)

/-- Consume a single 1 from the data after a scan. -/
def one : Out → Out
  | done => done
  | three k => four k
  | four k => three (R :: k)

abbrev pair (k : Stack) := R :: R :: k
abbrev triple (k : Stack) := R :: pair k

inductive Scan : Stack → Out → Prop where
  | nil : Scan [] done
  | single : Scan [d] done
  | tr : Scan (T :: R :: k) (three (T :: k))
  | tt : Scan k u → Scan (T :: T :: k) (push u)
  | last : Scan k done → Scan (R :: d :: k) done
  | rr3 : Scan k (three t) → Scan (pair k) (four (T :: R :: t))
  | rr4 : Scan k (four t) → Scan (triple t) u → Scan (pair k) (one u)
  | rt3 : Scan k (three t) → Scan (R :: T :: k) (four (T :: T :: t))
  | rt4end : Scan k (four t) → Scan (pair t) done → Scan (R :: T :: k) done
  | rt43 : Scan k (four t) → Scan (pair t) (three v) →
      Scan (R :: T :: k) (four (T :: v))
  | rt44 : Scan k (four t) → Scan (pair t) (four v) → Scan (pair v) u →
      Scan (R :: T :: k) (one u)

def Cost (k : Stack) : Out → Prop
  | done => True
  | three t => mass k = mass t + 2
  | four t => mass k = mass t + 3

theorem Scan.cost {k u} (h : Scan k u) : Cost k u := by
  induction h with
  | tt g ih => cases ‹Out› <;> simp only [push, Cost, mass] at * <;> omega
  | rr4 g j ih jh => cases ‹Out› <;> simp only [one, Cost, mass, pair, triple] at * <;> omega
  | rt44 g j p ih jh ph => cases ‹Out› <;> simp only [one, Cost, mass, pair] at * <;> omega
  | _ => simp only [Cost, mass, pair] at * <;> omega

theorem total (k) : ∃ u, Scan k u := by
  suffices ∀ n k, mass k = n → ∃ u, Scan k u from this _ k rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n prev =>
    intro k eq
    match k with
    | [] => exact ⟨_, .nil⟩
    | [_] => exact ⟨_, .single⟩
    | T :: R :: _ => exact ⟨_, .tr⟩
    | T :: T :: k =>
      obtain ⟨_, g⟩ := prev (mass k) (by simp only [mass] at eq; omega) k rfl
      exact ⟨_, .tt g⟩
    | R :: d :: k =>
      cases d <;> simp only [mass] at eq
      · obtain ⟨u, g⟩ := prev (mass k) (by omega) k rfl
        cases u with
        | done => exact ⟨_, .last g⟩
        | three => exact ⟨_, .rt3 g⟩
        | four t =>
          have e := g.cost
          simp only [Cost] at e
          obtain ⟨u, j⟩ := prev (mass (pair t)) (by simp only [mass]; omega) _ rfl
          cases u with
          | done => exact ⟨_, .rt4end g j⟩
          | three => exact ⟨_, .rt43 g j⟩
          | four v =>
            have f := j.cost
            simp only [Cost, mass] at f
            obtain ⟨_, p⟩ := prev (mass (pair v)) (by simp only [mass]; omega) _ rfl
            exact ⟨_, .rt44 g j p⟩
      · obtain ⟨u, g⟩ := prev (mass k) (by omega) k rfl
        cases u with
        | done => exact ⟨_, .last g⟩
        | three => exact ⟨_, .rr3 g⟩
        | four t =>
          have e := g.cost
          simp only [Cost] at e
          obtain ⟨_, j⟩ := prev (mass (triple t)) (by simp only [mass]; omega) _ rfl
          exact ⟨_, .rr4 g j⟩

/-- An extra 1 at the blank end gives exactly this pair of returns. -/
inductive Next : Stack → Stack → Prop where
  | mk : Scan k (four t) → Scan (triple t) (three u) → Next u k

theorem Next.mass_eq {u k} (h : Next u k) : mass u = mass k + 1 := by
  cases h with
  | mk g j =>
    have e := g.cost
    have f := j.cost
    simp only [Cost, mass] at e f
    omega

abbrev Termination := WellFounded Next

end Decidability.M4N2.Few.F12
