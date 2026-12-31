import Decidability.M4N2.Few6.F19.Block
import Decidability.M4N2.Few6.F19.Decided

/-!
# Removing blocks from #19

A single Y may always be added to a word on which every plan
terminates. A block Y X Y Y passes the entire plan to the suffix
with J and V exchanged. This also handles arbitrarily many blocks.
-/

namespace Decidability.M4N2.Few6.F19

open Decidability.M4N2.BDScan Op Utmost

def Safe (w) := ∀ p, ∃ t, Plan p w t

theorem allSafe (h : Totality) (w) : Safe w := by
  intro p
  induction p generalizing w with
  | nil => exact ⟨_,.nil⟩
  | cons o p ih =>
    have step : ∃ t, Act o w t := by
      cases o with
      | j =>
        obtain ⟨_,g⟩ := h (Y w)
        exact ⟨_,.lead g⟩
      | v =>
        obtain ⟨_,g⟩ := h w
        exact ⟨_,.trail g⟩
    obtain ⟨t,g⟩ := step
    cases t with
    | none => exact ⟨_,.stop g⟩
    | some u =>
      obtain ⟨_,f⟩ := ih u
      exact ⟨_,.more g f⟩

theorem Safe.run {w} (h : Safe w) : ∃ t, Run w t := by
  obtain ⟨_,g⟩ := h [v]
  cases once g with
  | trail p => exact ⟨_,p⟩

theorem Safe.wall {w} (h : Safe w) (n) : Safe (F19.wall n w) := by
  intro p
  obtain ⟨_,g⟩ := h (through p n).2
  exact ⟨_,pass_plan p n g⟩

theorem double {p w t} (h : Plan (v :: v :: p) w t) : Plan (j :: p) (Y w) t := by
  cases h with
  | stop g =>
    generalize e : (none : Option Word) = z at g
    cases g with
    | @trail _ u g =>
      cases u with
      | none => exact .stop (.lead (.abort 0 _ g))
      | some => cases e
  | @more _ _ _ a _ g r =>
    generalize e : (some a : Option Word) = z at g
    cases g with
    | @trail _ u g =>
      cases u with
      | none => cases e
      | some u =>
        cases e
        cases r with
        | stop f =>
          generalize d : (none : Option Word) = z at f
          cases f with
          | @trail _ b f =>
            cases b with
            | none => exact .stop (.lead (.twice 0 _ _ g f))
            | some => cases d
        | @more _ _ _ b _ f q =>
          generalize d : (some b : Option Word) = z at f
          cases f with
          | @trail _ z f =>
            cases z with
            | none => cases d
            | some =>
              cases d
              exact .more (.lead (.twice 0 _ _ g f)) q

def move : List Op → List Op
  | [] => []
  | j :: p => v :: v :: p
  | v :: p => j :: move p

theorem moved (p) {w t} (h : Plan (move p) w t) : ∃ z, Plan p (Y w) z := by
  induction p generalizing w t with
  | nil => exact ⟨_,.nil⟩
  | cons o p ih =>
    cases o with
    | j => exact ⟨_,double h⟩
    | v =>
      rw [move] at h
      cases h with
      | stop g =>
        cases g with
        | lead r => exact ⟨_,.stop (.trail r)⟩
      | more g q =>
        cases g with
        | lead r =>
          obtain ⟨_,s⟩ := ih q
          exact ⟨_,.more (.trail r) s⟩

theorem Safe.addY {w} (h : Safe w) : Safe (Y w) := by
  intro p
  obtain ⟨_,g⟩ := h (move p)
  exact moved p g

def swap : Op → Op
  | j => v
  | v => j

theorem swap_wall (p) : through p 0 = (0,p.map swap) := by
  induction p with
  | nil => rfl
  | cons o p ih =>
    cases o <;> simp only [through,pass,height,send,Nat.zero_add,Nat.sub_self,ih] <;> rfl

def train : Nat → Word → Word
  | 0, w => w
  | k+1, w => wall 0 (train k w)

def exchange : Nat → List Op → List Op
  | 0, p => p
  | n+1, p => exchange n (p.map swap)

theorem trains (n p) {w t} (h : Plan (exchange n p) w t) :
    Plan p (train n w) (t.map (train n)) := by
  induction n generalizing p with
  | zero =>
    cases t <;> exact h
  | succ n ih =>
    have e := ih (p.map swap) h
    have g : Plan (through p 0).2 (train n w) (t.map (train n)) := by
      rw [swap_wall]
      exact e
    have u := pass_plan p 0 g
    rw [swap_wall] at u
    cases t <;> exact u

def StartsX := ∀ w, Safe (X w)

theorem starts_iff : StartsX ↔ Totality := by
  refine ⟨fun h w => Safe.run ?_,fun h _ => allSafe h _⟩
  induction w with
  | nil =>
    intro p
    match p with
    | [] => exact ⟨_,.nil⟩
    | .j :: _ => exact ⟨_,.stop (.lead (.lastY 0))⟩
    | .v :: _ => exact ⟨_,.stop (.trail .nil)⟩
  | cons i w ih =>
    rcases bit i with rfl | rfl
    · exact h _
    exact ih.addY

theorem decided_of_plans (h : StartsX) :
    MachineDecidedBy (TM.ofCode 4 2 262871378) (deciderOfTotal (starts_iff.mp h)) :=
  decided_of_total _

end Decidability.M4N2.Few6.F19
