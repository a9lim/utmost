import Decidability.M4N2.Few2.F15.Total

/-!
# All starts of #15

A left scan returns in C or D on the first unprocessed right cell.
On a blank half-tape both states escape. Otherwise that cell can
be included in a new left scan or crossed to the right. Induct on
the length of the unprocessed word. This includes the one frontier
exempted from the rank.
-/

namespace Decidability.M4N2.Few2.F15

open Utmost

def Right (r : Word) : Prop :=
  ∀ (l : Word) (q : Fin 4), q = sC ∨ q = 3 → Settles (.running q (Tape.atR l r))

theorem Right.blank : Right [] := by
  have closed : ∀ i : Fin 11, machineClosed.nonhalt i.val 2 0 0 = true ∧
      machineClosed.nonhalt i.val 3 0 0 = true := by decide +kernel
  obtain ⟨hl, _, hd, _⟩ := machineClosed.wellFormed_spec 2 hwf
  intro l q h
  have p := closed ⟨_, machineClosed.classL_lt hl hd l⟩
  rcases h with rfl | rfl
  · exact ⟨0, p.1⟩
  · exact ⟨0, p.2⟩

theorem Right.scan {r} (h : Right r) (w : Word) : Settles (G w r) := by
  have ret : ∀ x, G w ⟹ C x → Settles (G w r) :=
    fun x t => Rank.reaches_of_reaches (t r) (h (b x) _ (.inl rfl))
  cases F15.scan w with
  | stop s =>
    cases s with
    | stop s => exact s _
    | back t _ => exact ret _ t
  | back t _ =>
    cases t.pass with
    | direct u => exact Rank.reaches_of_reaches (u _) (h _ _ (.inr rfl))
    | again u _ => exact ret _ u

theorem right (r : Word) : Right r := by
  induction r with
  | nil => exact Right.blank
  | cons i r ih =>
    intro l q h
    rcases h with rfl | rfl
    · exact ih.scan (i :: l)
    · rcases sym_cases i with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (ih (I :: l) _ (.inl rfl))
      · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (ih (O :: l) _ (.inr rfl))

theorem frontier : FrontierSettles := fun r => (right (I :: O :: O :: r)).scan []

def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check (exempt_settles frontier))

/-- All starts of `---0LB_0LC1LC_1RD0LA_1RC0RD`. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 53532600) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_of_frontier frontier

end Decidability.M4N2.Few2.F15
