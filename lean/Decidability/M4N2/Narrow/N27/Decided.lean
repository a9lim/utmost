import Decidability.M4N2.Narrow.N27.Tape

/-!
# Deciding #27 on arbitrary finite tapes

The rank on the blank right frontier is six times the number of
odd runs after ignoring leading zeros, plus the remaining allowance
of equal-cost restarts. On a nonempty right half, a C excursion and
the step on its waiting 1 consume one cell.
-/

namespace Decidability.M4N2.Narrow.N27

open Utmost Out

variable {w : Word} {u : Out} {m : Nat}

theorem Scan.pay (p : Scan w u) (hu : u ≠ stop) (b : Budget m w) :
    ∃ k, Budget k (restart u) ∧ 6 * cost (restart u) + k < 6 * cost w + m := by
  have cert : cost (restart u) ≤ cost w ∧
      (cost (restart u) = cost w → Clean w u) := by
    cases u with
    | stop => exact (hu rfl).elim
    | c => exact p.cert.2
    | d =>
      rw [restart, cost_O]
      exact p.cert.2
  rcases Nat.eq_or_lt_of_le cert.1 with e | lt
  · have g := cert.2 e
    cases m with
    | zero => exact (b g).elim
    | succ k => exact ⟨k, b g, by rw [e]; omega⟩
  · exact ⟨5, budget _, by omega⟩

/-- D on a fresh blank returns to C on another fresh blank, with
two extra zeros on the left. One of them starts the next input. -/
theorem blankD (x) : Reaches machine (enter sD x []) (start (O :: x) []) := ⟨4, rfl⟩

theorem frontierAux (b : Budget m w) : Settles (start w []) := by
  generalize he : 6 * cost w + m = n
  induction n using Nat.strongRecOn generalizing m w with
  | _ n prev =>
    obtain ⟨u, p⟩ := scans w
    cases u with
    | stop => exact p.sound []
    | c x =>
      obtain ⟨k, g, lt⟩ := p.pay (by intro h; cases h) b
      exact Rank.reaches_of_reaches (p.sound [])
        (prev _ (he ▸ lt) g rfl)
    | d x =>
      obtain ⟨k, g, lt⟩ := p.pay (by intro h; cases h) b
      exact Rank.reaches_of_reaches (Reaches.trans (p.sound []) (blankD x))
        (prev _ (he ▸ lt) g rfl)

theorem frontier (w) : Settles (start w []) := frontierAux (budget w)

structure Right (r : Word) : Prop where
  b : ∀ l, Settles (enter sB l r)
  c : ∀ l, Settles (enter sC l r)
  d : ∀ l, Settles (enter sD l r)

theorem finish {r} (hc : ∀ l, Settles (enter sC l r)) (hd : ∀ l, Settles (enter sD l r))
    (l : Word) : Settles (launch l r) := by
  match l with
  | [] => exact escape (l := []) r rfl
  | i :: l =>
    rcases bit i with rfl | rfl
    · match l with
      | [] => exact escape (l := []) r rfl
      | j :: l =>
        rcases bit j with rfl | rfl
        · obtain ⟨u, p⟩ := scans l
          cases u with
          | stop => exact p.sound r
          | c => exact Rank.reaches_of_reaches (p.sound r) (hc _)
          | d => exact Rank.reaches_of_reaches (p.sound r) (hd _)
        · exact ⟨2, rfl⟩
    · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (hd (O :: l))

theorem launchOne {r} (hc : ∀ l, Settles (enter sC l r)) (hd : ∀ l, Settles (enter sD l r))
    (l : Word) : Settles (launch l (I :: r)) :=
  finish (fun x => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (hd (O :: x)))
    (fun x => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (hc (O :: x))) l

theorem rightNil : Right [] := by
  have hc (l) : Settles (enter sC l []) := by
    match l with
    | [] => exact escape (l := []) [] rfl
    | i :: l =>
      rcases bit i with rfl | rfl
      · exact frontier l
      · exact ⟨2, rfl⟩
  have hd (l) : Settles (enter sD l []) :=
    Rank.reaches_of_reaches (blankD l) (frontier _)
  exact ⟨fun l => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (launchOne hc hd l), hc, hd⟩

theorem right (r) : Right r := by
  induction r with
  | nil => exact rightNil
  | cons i r h =>
    rcases bit i with rfl | rfl
    · exact ⟨fun l => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (launchOne h.c h.d l),
        fun l => finish h.c h.d (O :: l),
        fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.b (I :: l))⟩
    · exact ⟨fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.d (I :: l)),
        fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.d (O :: l)),
        fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.c (O :: l))⟩

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = sA ∨ q = sB ∨ q = sC ∨ q = sD := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · rcases bit i with rfl | rfl
      · cases l with
        | nil => exact Rank.reaches_of_reaches ⟨1, rfl⟩ ((right (O :: O :: r)).b [])
        | cons j l => exact Rank.reaches_of_reaches ⟨1, rfl⟩ ((right (j :: O :: r)).b l)
      · exact ⟨1, rfl⟩
    · exact (right (i :: r)).b l
    · exact (right (i :: r)).c l
    · exact (right (i :: r)).d l

def decider : Fin 4 → Tape 2 → Bool := Rank.decideOfReaches closed machine settles

theorem decided : MachineDecidedBy (TM.ofCode 4 2 837678883) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_reaches closed_check settles

end Decidability.M4N2.Narrow.N27
