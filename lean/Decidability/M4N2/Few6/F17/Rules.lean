import Decidability.M4N2.Few6.F17.Cost
import Utmost.Exempt
import Utmost.Sweep

/-!
# Realizing the scan rules on the tape

The closed set comes from evtc. The scan uses the right escape
B on a blank right half with a zero immediately to the left.
At the other end A and D returns with only zeros to the left
will settle by the same closed set.
-/

namespace Decidability.M4N2.Few6.F17

/-- Standard-format TM (4, 2): `0LB---_1LC0RD_1RD0LD_1LA0RB` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 9 12
    [0, 1, 2, 3, 4, 5, 6, 5, 7, 5, 7, 5, 8, 5, 7, 5, 7, 5]
    [0, 1, 2, 3, 4, 5, 6, 7, 4, 8, 9, 10, 4, 11, 6, 7, 2, 3, 4, 5, 6, 7, 9, 10]
    0xfff000002000001000000000000000002000001000000000000000002255001000daa001000000002000000000000000daa000002000001000000923000000002000244000000000000000002244923000488a2500082040a000040000000200255800422000a25000922

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

open Utmost Phase

abbrev Settles (c) := Rank.Reaches machine (Rank.settled machineClosed) c

def start (w l : Word) : Config 4 2 := .running 1 (Tape.atR (O :: l) w)

def back (q : Phase) (x l : Word) : Config 4 2 :=
  match q with
  | a => .running 0 (Tape.atL l (one (block x)))
  | b => .running 1 (Tape.atL l (O :: I :: x))
  | c => .running 2 (Tape.atL l (I :: O :: I :: x))
  | d => .running 3 (Tape.atL l (block x))

theorem wf : machineClosed.wellFormed 2 = true := Mitm.wellFormed_of_check machineClosed_check

theorem start_nil (l) : Settles (start [] l) := by
  obtain ⟨hl, _, hd, _⟩ := machineClosed.wellFormed_spec 2 wf
  have check : ∀ i : Fin 9, machineClosed.nonhalt (machineClosed.dL i.val 0) 1 0 0 = true := by
    decide +kernel
  exact ⟨0, check ⟨_, machineClosed.classL_lt hl hd l⟩⟩

theorem step_zero (w l) :
    Reaches machine (start (O :: w) l) (start w (one l)) :=
  ⟨3, by cases w <;> rfl⟩

theorem step_two (w l) :
    Reaches machine (start (two w) l) (start w (O :: O :: l)) :=
  ⟨2, by cases w <;> rfl⟩

theorem up_step (q x l) (h : q ≠ a) :
    Reaches machine (back q x (one l)) (back (up q) (grow q x) l) := by
  cases q with
  | a => contradiction
  | b => exact ⟨3, by cases l <;> rfl⟩
  | c => exact ⟨1, by cases l <;> rfl⟩
  | d => exact ⟨9, by cases l <;> rfl⟩

theorem flat_step (q x l) (h : ¬ Nest q) :
    Reaches machine (back q x (O :: O :: l)) (back (cross q) (block x) l) := by
  cases q <;> first | exact absurd (by decide) h | exact ⟨2, by cases l <;> rfl⟩

def rest (q : Phase) (l : Word) := if q = b then l else O :: l

theorem retry (q x l) (h : Nest q) :
    Reaches machine (back q x (O :: O :: l)) (start (one x) (two (rest q l))) := by
  rcases h with rfl | rfl
  · exact ⟨6, rfl⟩
  · exact ⟨5, rfl⟩

theorem up_twice (r y l) (ne : r ≠ a) :
    Reaches machine (back r y (two l)) (back (up r) (one (grow r y)) l) := by
  have k : up r ≠ a := by cases r <;> decide
  have u := (up_step r y (one l) ne).trans (up_step _ _ l k)
  cases r <;> exact u

theorem finish_retry (q r y l) (h : Nest q) (ne : r ≠ a) :
    Reaches machine (back r y (two (rest q l))) (back (nested q r) (one (grow r y)) l) := by
  apply (up_twice r y (rest q l) ne).trans
  rcases h with rfl | rfl
  · exact ⟨0, rfl⟩
  · cases r <;> exact ⟨1, by cases l <;> rfl⟩

theorem Scan.sound {w q x} (s : Scan w q x) (l) :
    Reaches machine (start w l) (back q x l) := by
  induction s generalizing l with
  | last | turn => exact ⟨4, by cases l <;> rfl⟩
  | zero _ ne ih => exact (step_zero _ _).trans ((ih _).trans (up_step _ _ _ ne))
  | flat _ h ih => exact (step_two _ _).trans ((ih _).trans (flat_step _ _ _ h))
  | pair _ h _ ne ih ig =>
    exact (step_two _ _).trans ((ih _).trans ((retry _ _ _ h).trans
      ((ig _).trans (finish_retry _ _ _ _ h ne))))

theorem bit : ∀ i : Fin 2, i = O ∨ i = I := by decide

end Decidability.M4N2.Few6.F17
