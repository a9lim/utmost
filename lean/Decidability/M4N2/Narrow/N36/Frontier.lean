import Decidability.M4N2.Narrow.N36.Bounds
import Decidability.M4N2.Narrow.N36.Tape

/-!
# Visits to blank tape on the right in #36

A return in D on 0101x halts in thirteen steps. Only C on 101w
needs another scan. On 101(P x), with P x = 101x, the only way
to need another such visit is to have two C returns in a row
from x, say with final result z. Replace x by P z and use the
strict inequality from the six-state table.
-/

namespace Decidability.M4N2.Narrow.N36

open Utmost Phase Out

variable {s : Config 4 2} {w x : Word} {u : Out}

theorem leftScan (w r) : ∃ t, Arrive (start w r) r t := by
  induction w generalizing r with
  | nil => exact ⟨stop, 0, rfl⟩
  | cons i w ih =>
    rcases bit i with rfl | rfl
    · obtain ⟨_, p⟩ := ih (I :: r)
      exact ⟨_, p.next.before (lead _ _)⟩
    obtain ⟨_, p⟩ := scans w
    exact ⟨_, p.sound r⟩

abbrev Visit (x) := Settles (exit c x [])

def Safe : Out → Prop
  | ret c x => Visit x
  | _ => True

theorem Arrive.finish (p : Arrive s [] u) (h : Safe u) : Settles s := by
  cases u with
  | stop => exact p
  | ret q =>
    apply Rank.reaches_of_reaches p
    cases q with
    | c => exact h
    | d => exact ⟨13, rfl⟩
    | a => exact ⟨1, rfl⟩

theorem Scan.visit (p : Scan w u) (h : Safe (tick (tick u))) : Visit w := by
  apply Rank.reaches_of_reaches (show Reaches machine (exit c w [])
    (start (I :: w) [I, I]) from ⟨4, rfl⟩)
  exact (p.sound [I, I]).next.next.finish h

theorem visits (x) : Visit (P x) := by
  generalize he : measure x = n
  induction n using Nat.strongRecOn generalizing x with
  | _ n prev =>
    have step : ∀ {u}, Scan (I :: x) u → Safe (tick (tick (tick (tick u)))) →
        Visit (P x) :=
      fun p h => (Scan.nest .zero p).visit h
    obtain ⟨t, p⟩ := scans x
    cases t with
    | stop => exact step (.done p) trivial
    | ret q y =>
      cases q with
      | d => exact step (.back p) trivial
      | a => exact step (.halt p) trivial
      | c =>
        obtain ⟨v, h⟩ := scans y
        apply step (.nest p h)
        cases v with
        | stop => trivial
        | ret r z =>
          cases r with
          | a | d => trivial
          | c => exact prev (measure (P z)) (he ▸ p.drop h) (P z) rfl

theorem visit (w) : Visit w := by
  obtain ⟨t, p⟩ := scans w
  apply p.visit
  cases t with
  | stop => trivial
  | ret q x =>
    cases q with
    | c | a => trivial
    | d => exact visits x

theorem frontier (l) : Settles (enter 2 l []) := by
  match l with
  | [] => exact ⟨2, rfl⟩
  | i :: l =>
    rcases bit i with rfl | rfl
    · exact ⟨2, rfl⟩
    obtain ⟨t, p⟩ := leftScan l [I]
    apply Rank.reaches_of_reaches (show Reaches machine (enter 2 (I :: l) [])
      (start l [I]) from ⟨1, rfl⟩)
    apply p.next.finish
    cases t with
    | stop => trivial
    | ret q =>
      cases q with
      | c | d => trivial
      | a => exact visit _

end Decidability.M4N2.Narrow.N36
