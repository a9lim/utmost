import Decidability.M4N2.Few6.F17.Scan
import Utmost.Cell

/-!
# The left continuation of #17, and all starts

Induct on the unscanned left word. A 1 is crossed, or halts A. A 0 turns A, B and D into B,
C and A, and C scans again on `1` and its answer with two more 1s to the left. On a blank
left half A and D are in the closed set, B goes to C, and C scans again: only a B return gets
back to C, which needs an odd first run and leaves an even one, so there is one retry at most.
-/

namespace Decidability.M4N2.Few6.F17

open Utmost Calls

theorem cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide

theorem bit : ∀ i : Fin 2, i = O ∨ i = I := by decide

def up (q : Fin 4) : Fin 4 := if q = 1 then 1 else 3
def grow (q : Fin 4) (x : Word) : Word := if q = 2 then x else I :: x

theorem up_step (q x l) (h : q ≠ 0) :
    Reaches machine (back q x (I :: l)) (back (up q) (grow q x) l) := by
  rcases cases4 q with rfl | rfl | rfl | rfl
  · contradiction
  · exact ⟨3, by cases l <;> rfl⟩
  · exact ⟨1, by cases l <;> rfl⟩
  · exact ⟨9, by cases l <;> rfl⟩

theorem up_twice (r y l) (ne : r ≠ 0) :
    Reaches machine (back r y (I :: I :: l)) (back (up r) (I :: grow r y) l) := by
  have k : up r ≠ 0 := by rcases cases4 r with rfl | rfl | rfl | rfl <;> decide
  have u := (up_step r y (I :: l) ne).trans (up_step _ _ l k)
  rcases cases4 r with rfl | rfl | rfl | rfl <;> first | contradiction | exact u

theorem escapeA (x) : Settles (back 0 x []) := by
  obtain ⟨_, hr, _, hd, _⟩ := machineClosed.wellFormed_spec 2 wf
  have check : ∀ i : Fin 12, machineClosed.nonhalt 0 0 0
      (machineClosed.dR (machineClosed.dR i.val 0) 1) = true := by decide +kernel
  exact ⟨0, check ⟨_, machineClosed.classR_lt hr hd (I :: O :: I :: x)⟩⟩

theorem escapeD (x) : Settles (back 3 x []) := by
  obtain ⟨_, hr, _, hd, _⟩ := machineClosed.wellFormed_spec 2 wf
  have check : ∀ i : Fin 12, machineClosed.nonhalt 0 3 0 (machineClosed.dR i.val 0) = true := by
    decide +kernel
  exact ⟨0, check ⟨_, machineClosed.classR_lt hr hd (I :: O :: I :: x)⟩⟩

theorem color_one (x : Word) : parity.color (I :: x) = by4 2 2 3 2 (parity.color x) := rfl

/-- C on a blank left half settles, or has an odd first run and comes back to C with an even
    one. -/
theorem blankC (x) :
    Settles (back 2 x []) ∨ parity.color x = 2 ∧
      ∃ y, parity.color y ≠ 2 ∧ Reaches machine (back 2 x []) (back 2 y []) := by
  have move : Reaches machine (back 2 x []) (start (I :: x) [I, I]) := ⟨5, rfl⟩
  rcases scan (I :: x) with h | ⟨q, y, s, r⟩
  · exact .inl (rank_of_reaches move (h _))
  have t := move.trans (r _)
  have par := s.parity
  rcases cases4 q with rfl | rfl | rfl | rfl
  · exact .inl (rank_of_reaches t ⟨1, rfl⟩)
  · have h1 := par.1
    have h2 := par.2 rfl
    rw [color_one] at h1 h2
    have hx : parity.color x = 2 := by
      revert h1; generalize parity.color x = c; revert c; decide
    rw [hx] at h2
    have hy : parity.color y ≠ 2 := h2 (by decide) (by decide)
    refine .inr ⟨hx, I :: I :: y, ?_, (t.trans (up_twice _ _ _ (by decide))).trans ⟨1, rfl⟩⟩
    rw [color_one, color_one]
    revert hy; generalize parity.color y = c; revert c; decide
  · exact .inl (rank_of_reaches (t.trans (up_twice _ _ _ (by decide))) (escapeD _))
  · exact .inl (rank_of_reaches (t.trans (up_twice _ _ _ (by decide))) (escapeD _))

theorem escapeC (x) : Settles (back 2 x []) := by
  rcases blankC x with s | ⟨_, y, even, move⟩
  · exact s
  apply rank_of_reaches move
  rcases blankC y with s | ⟨h, _⟩
  · exact s
  · exact absurd h even

theorem left (l) : ∀ q x, Settles (back q x l) := by
  induction l with
  | nil =>
    intro q x
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact escapeA x
    · exact rank_of_reaches ⟨1, rfl⟩ (escapeC x)
    · exact escapeC x
    · exact escapeD x
  | cons i l ih =>
    intro q x
    rcases bit i with rfl | rfl
    · rcases cases4 q with rfl | rfl | rfl | rfl
      · exact rank_of_reaches ⟨1, by cases l <;> rfl⟩ (ih 1 (O :: I :: O :: I :: x))
      · exact rank_of_reaches ⟨1, by cases l <;> rfl⟩ (ih 2 x)
      · have move : Reaches machine (back 2 x (O :: l)) (start (I :: x) (I :: I :: l)) :=
          ⟨5, rfl⟩
        rcases scan (I :: x) with h | ⟨r, y, _, t⟩
        · exact rank_of_reaches move (h _)
        apply rank_of_reaches (move.trans (t _))
        by_cases ne : r = 0
        · subst r
          exact ⟨1, rfl⟩
        · exact rank_of_reaches (up_twice _ _ _ ne) (ih _ _)
      · exact rank_of_reaches ⟨1, by cases l <;> rfl⟩ (ih 0 x)
    · by_cases ne : q = 0
      · subst q
        exact ⟨1, rfl⟩
      · exact rank_of_reaches (up_step q x l ne) (ih _ _)

theorem start_settles (w l) : Settles (start w l) := by
  rcases scan w with h | ⟨_, _, _, t⟩
  · exact h l
  · exact rank_of_reaches (t l) (left l _ _)

/-! ## All starts -/

theorem stateD (t : Tape 2) : Settles (.running 3 t) := by
  obtain ⟨l, i, r⟩ := t
  rcases bit i with rfl | rfl
  · match l with
    | [] => exact rank_of_reaches ⟨2, rfl⟩ (left [] 1 r)
    | j :: l =>
      rcases bit j with rfl | rfl
      · exact rank_of_reaches ⟨2, by cases l <;> rfl⟩ (left l 1 r)
      · exact ⟨2, rfl⟩
  · exact rank_of_reaches ⟨1, by cases r <;> rfl⟩ (start_settles r l)

theorem stateB (t : Tape 2) : Settles (.running 1 t) := by
  obtain ⟨l, i, r⟩ := t
  rcases bit i with rfl | rfl
  · match l with
    | [] => exact rank_of_reaches ⟨3, by cases r <;> rfl⟩ (start_settles r [I])
    | j :: l =>
      rcases bit j with rfl | rfl
      · exact start_settles (O :: r) l
      · exact rank_of_reaches ⟨2, by cases l <;> rfl⟩ (stateD (Tape.atL l (O :: I :: r)))
  · exact rank_of_reaches ⟨1, by cases r <;> rfl⟩ (stateD (Tape.atR (O :: l) r))

theorem settles (conf) : Settles conf := by
  match conf with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    rcases cases4 q with rfl | rfl | rfl | rfl
    · rcases bit i with rfl | rfl
      · exact rank_of_reaches ⟨1, by cases l <;> rfl⟩ (stateB (Tape.atL l (O :: r)))
      · exact ⟨1, rfl⟩
    · exact stateB _
    · rcases bit i with rfl | rfl
      · exact rank_of_reaches ⟨1, by cases r <;> rfl⟩ (stateD (Tape.atR (I :: l) r))
      · exact rank_of_reaches ⟨1, by cases l <;> rfl⟩ (stateD (Tape.atL l (O :: r)))
    · exact stateD _

def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine settles

theorem code_eq : machine.code = 837043864 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 837043864) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_reaches machineClosed_check settles

end Decidability.M4N2.Few6.F17
