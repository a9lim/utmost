import Utmost.Cell
import Decidability.M4N2.Narrow.N31.Frontier

/-!
# All states and finite tapes of #31

Process the unexamined left half one cell at a time in B, C
and D (`Calls.settles_left`), using the right scan in B on zero. From A, first cross
the initial string of zeros in the left half.
-/

namespace Decidability.M4N2.Narrow.N31

open Utmost Calls

/-- Crossing a left cell from a return in B, C or D: B on 0 is a scan again, C on 1 halts, and
    the rest step left. -/
def cross : Fin 3 → Fin 2 → Prog 1 3 2 :=
  by3 (by2 (.jump 0 [] 1) (.ret 1 [O] 0)) (by2 (.ret 2 [I] 0) (.stop 1))
    (by2 (.ret 0 [I] 0) (.ret 2 [O] 0))

theorem crossed : crosses machine (fun _ => frame) escapes 0 cross = true := by decide +kernel

/-- At the blank left end, B is the frontier, and C and D write 1s and become it. -/
theorem base (q : Fin 3) (r : Word) : Settles (frame.back q r []) := by
  match q with
  | ⟨0, _⟩ => exact frontier r
  | ⟨1, _⟩ => exact Rank.reaches_of_reaches ⟨2, rfl⟩ (frontier (I :: I :: r))
  | ⟨2, _⟩ => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (frontier (I :: r))

theorem left (l q r) : Settles (frame.back q r l) :=
  settles_left linkedG (fun _ => rfl) escaped (fun _ w => total (i := 0) (w := w) ranked rfl)
    crossed base l q r

theorem stateA (l r) : Settles (exit 0 l r) := by
  induction l generalizing r with
  | nil => exact escape r
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih (O :: r))
    match r with
    | [] => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (left (O :: O :: l) 0 [])
    | j :: r => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (left (j :: O :: l) 0 r)

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact stateA (i :: l) r
    · exact left (i :: l) 0 r
    · exact left (i :: l) 1 r
    · exact left (i :: l) 2 r

def decider : Fin 4 → Tape 2 → Bool := decideByStop machine perpetual settles

theorem code_eq : machine.code = 573931921 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 573931921) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop perpetual_sound settles

end Decidability.M4N2.Narrow.N31
