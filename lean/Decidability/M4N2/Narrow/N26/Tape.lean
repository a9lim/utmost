import Decidability.M4N2.Narrow.N26.Scan
import Utmost.Exempt
import Utmost.Sweep

/-!
# Realizing the left scans of #26

The closed set is the output of `decidability/docket4x2/evtc.py`
(seed 1), converted by `utmost rank`. The two entries used here
are the left escape and one phase of a right-moving glider.
-/

namespace Decidability.M4N2.Narrow.N26

/-- Standard-format TM (4, 2): `0LA0LB_1LA0RC_1RD---_1RB0RD` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .halt
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 24 13
    [0, 1, 2, 3, 4, 5, 6, 3, 4, 1, 7, 3, 4, 8, 4, 9, 10, 3, 7, 11, 4, 12, 13, 3, 14, 3, 4, 15, 16, 17, 18, 3, 4, 19, 7, 20, 4, 21, 22, 3, 13, 3, 14, 3, 4, 23, 7, 3]
    [0, 1, 2, 3, 3, 4, 3, 3, 5, 3, 3, 6, 7, 3, 8, 3, 3, 9, 10, 3, 3, 11, 12, 3, 3, 3]
    0x200000000000088000050000000000804000800800000000400020000000000008808001000040000000000000081010050000002008000000000800001100000000008080008008000000100000200010400000088000010040000000000000802800000002000020200000000008000401000000000080000088180200800000000000000000810800000040000020000000000008800001000040000000000000081010010000000000800000800800000010000020001000000008800001000000200000000000080004010000000000800000880800000000000000000000008008000000400000200000000000088000010000000000000000800800000000000000000000000008001001000000000080000080080000000000002000000000000800000100000000000000008008000000001fff

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

open Utmost Out

abbrev Settles (s) := Rank.Reaches machine (Rank.settled machineClosed) s

def enter (q : Fin 4) (x r : Word) : Config 4 2 :=
  .running q (Tape.atR x r)

def start (w r : Word) : Config 4 2 := .running 0 (Tape.atL w r)

def Arrive (s : Config 4 2) (r : Word) : Out → Prop
  | stop => Settles s
  | b x => Reaches machine s (enter 1 x r)
  | c x => Reaches machine s (enter 2 x r)
  | d x => Reaches machine s (enter 3 x r)

variable {s s' : Config 4 2} {r w x : Word} {u : Out}

theorem escape (r) : Settles (start [] r) := by
  obtain ⟨_, h, _, d, _⟩ :=
    machineClosed.wellFormed_spec 2 (Mitm.wellFormed_of_check machineClosed_check)
  have f : ∀ i : Fin 13, machineClosed.nonhalt 0 0 0 i.val = true := by decide
  exact ⟨0, f ⟨_, machineClosed.classR_lt h d r⟩⟩

theorem glider (w) : Settles (enter 1 (P (P (O :: P (P (Z w))))) []) := by
  obtain ⟨h, _, d, _⟩ :=
    machineClosed.wellFormed_spec 2 (Mitm.wellFormed_of_check machineClosed_check)
  let f := machineClosed.dL
  let g := fun j => f (f j 0) 1
  have a : ∀ i : Fin 24,
      machineClosed.nonhalt (g (g (f (g (g (f (f i.val 1) 1))) 0))) 1 0 0 = true := by
    decide +kernel
  exact ⟨0, a ⟨_, machineClosed.classL_lt h d w⟩⟩

theorem Arrive.before (p : Arrive s' r u) (h : Reaches machine s s') :
    Arrive s r u := by
  cases u with
  | stop => exact Rank.reaches_of_reaches h p
  | b | c | d => exact h.trans p

theorem Arrive.one (p : Arrive s (I :: r) u) : Arrive s r (N26.one u) := by
  cases u with
  | stop => exact p
  | c => exact Rank.reaches_of_reaches p ⟨1, rfl⟩
  | b | d => exact Reaches.trans p ⟨1, by cases r <;> rfl⟩

theorem Arrive.pair (p : Arrive s (P r) u) : Arrive s r (N26.pair u) := by
  cases u with
  | stop => exact p
  | c => exact Rank.reaches_of_reaches p ⟨1, rfl⟩
  | b | d => exact Reaches.trans p ⟨2, by cases r <;> rfl⟩

theorem start0 (w r) :
    Reaches machine (start (O :: w) r) (start w (O :: r)) :=
  ⟨1, by cases w <;> rfl⟩

theorem launch (x r) : Reaches machine (enter 1 x (O :: r)) (start x (I :: r)) :=
  ⟨1, by cases x <;> rfl⟩

theorem Scan.sound (p : Scan w u) (r) : Arrive (start w r) r u := by
  induction p generalizing r with
  | nil => exact escape _
  | single => exact Rank.reaches_of_reaches ⟨2, rfl⟩ (escape (P r))
  | zz => exact ⟨3, by cases r <;> rfl⟩
  | @p w _ _ ih => exact (ih (P r)).pair.before ⟨2, by cases w <;> rfl⟩
  | end0 _ ih => exact Rank.reaches_of_reaches (start0 _ _) (ih _)
  | d0 _ ih | c0 _ ih =>
    exact (start0 _ _).trans ((ih _).trans ⟨1, by cases r <;> rfl⟩)
  | b0 _ _ ih ig =>
    exact (ig (I :: r)).one.before ((start0 _ _).trans ((ih _).trans (launch _ _)))

end Decidability.M4N2.Narrow.N26
