import Decidability.M4N2.Narrow.N30.Bound
import Decidability.M4N2.GapScan.Frontiers
import Utmost.Cell

/-!
# All starts of #30

Induct on the even-gap count, then the cost through the first even
gap, then length. At count zero the separate induction on odd gaps
applies. The resulting totality statement covers arbitrary starts
in B, and hence A. The other states only need one or two steps.
-/

namespace Decidability.M4N2.Narrow.N30

open Utmost Decidability.M4N2.GapScan

theorem scan_step (w) (ih : Earlier w) : Scan w := by
  rcases Nat.eq_zero_or_pos (count w) with h | h
  · exact scan_pure w h
  match w with
  | [] => exact scan_pure _ rfl
  | 0 :: _ => exact .stop (G_zero _)
  | (k+2) :: w =>
    exact .back (G_long _ _) (pos1 _) ⟨by simp, fun _ => .long _ _, fun _ _ => cost_shift _ _⟩
  | [1] => exact .stop one_done
  | 1 :: 0 :: w => exact scan_zero (ih _ (.inl (by simp)))
  | 1 :: 1 :: w => exact scan_units (by simpa using h) ih
  | 1 :: (k+2) :: w =>
    rcases Nat.lt_or_ge (k%2) 1 with l | l
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2*j := ⟨k/2, by omega⟩
      exact scan_even j (ih _ (.inl (by simp)))
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2*j+1 := ⟨k/2, by omega⟩
      exact scan_odd j (by simpa using h) ih

theorem scan (w) : Scan w := by
  suffices ∀ n k l, ∀ w : Gaps, count w = n → cost w = k → w.length = l → Scan w from
    this _ _ _ w rfl rfl rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n outer =>
    intro k
    induction k using Nat.strongRecOn with
    | _ k mid =>
      intro l
      induction l using Nat.strongRecOn with
      | _ l inner =>
        intro w hn hk hl
        apply scan_step
        rintro x (lt | ⟨e, lt | ⟨a, lt⟩⟩)
        · exact outer _ (hn ▸ lt) _ _ x rfl rfl rfl
        · exact mid _ (hk ▸ lt) _ x (e.trans hn) rfl rfl
        · exact inner _ (hl ▸ lt) x (e.trans hn) (a.trans hk) rfl

theorem total : GapScan.Total lastAction := by
  intro w
  cases scan w with
  | stop s => exact .stop s
  | back r p _ => exact .back r p

/-- `0LA0LB_1RB0RC_0RD---_1LA0RB`. -/
abbrev machine := table lastAction

theorem stateD (t) : Settles lastAction (.running 3 t) := by
  obtain ⟨l, i, r⟩ := t
  rcases bit i with rfl | rfl
  · refine Rank.reaches_of_reaches ⟨1, ?_⟩ (stateA total (Tape.atL l (I :: r)))
    cases l <;> rfl
  · refine Rank.reaches_of_reaches ⟨1, ?_⟩ (stateB total (Tape.atR (O :: l) r))
    cases r <;> rfl

theorem all_settle (c) : Settles lastAction c := by
  cases c with
  | halted => exact ⟨0, rfl⟩
  | running q t =>
    have cases4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact stateA total t
    · exact stateB total t
    · obtain ⟨l, i, r⟩ := t
      rcases bit i with rfl | rfl
      · refine Rank.reaches_of_reaches ⟨1, ?_⟩ (stateD (Tape.atR (O :: l) r))
        cases r <;> rfl
      · exact ⟨1, rfl⟩
    · exact stateD t

def decider : Fin 4 → Tape 2 → Bool := Rank.decideOfReaches closedSet machine all_settle

theorem decided_table : MachineDecidedBy machine decider :=
  machineDecidedBy_of_reaches (by decide +kernel : closedSet.check machine = true) all_settle

theorem code_eq : machine.code = 479115919 := by decide +kernel

/-- All starts of `0LA0LB_1RB0RC_0RD---_1LA0RB`. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 479115919) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Narrow.N30
