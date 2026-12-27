import Utmost.Sweep
import Utmost.OptStep

/-!
# The (4, 5) machine

haskallcurry's universal machine with 4 states and 5 symbols
(`haskallcurry/UTMs`, 2026-12-27; `UTMs/FourFive/Machine.lean` there), and
the tools the rest of `Universality/M4N5/` uses to follow it one step at a
time.

The four symbols other than the blank are two digits in two forms: `1` and
`2` are the *low* digits zero and one, `3` and `4` the *high* ones (`Sym`).
The tape of every statement is a pair of lists of symbols: `fwd q l r` is
state `q` with `l` left of the head, nearest cell first, and the head on the
first cell of `r`; `back l r` is state `A`, the only state that moves left,
with the head on the first cell of `l` instead. They are `Tape.atR` and
`Tape.atL` of `Utmost/Sweep.lean`.

A single step is one of eight lemmas, "one step, then the rest": `fwdR`,
`fwdL`, `backR`, `backL` when the scanned cell is the head of a list, and
`fwdNilR`, `fwdNilL`, `backNilR`, `backNilL` when the head has run past the end
of the written tape and reads a blank. Each asks for the entry of the table
as an equation `act q a = some (w, d, q')`, which `rfl` settles and which
fills in what is written and the next state. The tactic `tm_step` tries the
eight.
-/

namespace Utmost

namespace M4N5

/-- Standard-format TM (4, 5): `0RC3LA4LA1LA2LA_2LA3RB4RB1RB2RC_---3RD4RD2RC1RB_1LA3RD4RD3RA3LA` -/
def machine : Utmost.TM 4 5 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 0, 1 => .step ⟨3, by omega⟩ .L ⟨0, by omega⟩
  | 0, 2 => .step ⟨4, by omega⟩ .L ⟨0, by omega⟩
  | 0, 3 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 4 => .step ⟨2, by omega⟩ .L ⟨0, by omega⟩
  | 1, 0 => .step ⟨2, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨3, by omega⟩ .R ⟨1, by omega⟩
  | 1, 2 => .step ⟨4, by omega⟩ .R ⟨1, by omega⟩
  | 1, 3 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 4 => .step ⟨2, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .halt
  | 2, 1 => .step ⟨3, by omega⟩ .R ⟨3, by omega⟩
  | 2, 2 => .step ⟨4, by omega⟩ .R ⟨3, by omega⟩
  | 2, 3 => .step ⟨2, by omega⟩ .R ⟨2, by omega⟩
  | 2, 4 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨3, by omega⟩ .R ⟨3, by omega⟩
  | 3, 2 => .step ⟨4, by omega⟩ .R ⟨3, by omega⟩
  | 3, 3 => .step ⟨3, by omega⟩ .R ⟨0, by omega⟩
  | 3, 4 => .step ⟨3, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

/-! ## States -/

/-- `A`: the way back to the left, turning every low digit into its high
    form and every high one into its low form; on a blank it goes right as
    `C`, which at the left end of the tape starts the next sweep. The start
    state. -/
abbrev qA : Fin 4 := 0
/-- `B`: the sweep over the register with carry `0`; then the append
    command, across the gap, a closed gate and the data, where it writes a
    `2` on the first blank. -/
abbrev qB : Fin 4 := 1
/-- `C`: the sweep over the register with carry `1`, the delete command
    until the first cell of the gap, and the cell after an open gate that an
    append has crossed. On a blank it halts, the only halt. -/
abbrev qC : Fin 4 := 2
/-- `D`: the delete command across the gap to the gate; also an append that
    has crossed an open gate, across the data, where it writes a `1` on the
    first blank. -/
abbrev qD : Fin 4 := 3

/-! ## Symbols -/

/-- The symbols: the blank `0`, the low digits `1` and `2`, and the high
    digits `3` and `4`. -/
inductive Sym
  | blank
  | low (bit : Bool)
  | high (bit : Bool)
  deriving DecidableEq, Repr

open Sym

/-- A symbol as a cell of the tape. -/
def cs : Sym → Fin 5
  | .blank => 0
  | low false => 1
  | low true => 2
  | high false => 3
  | high true => 4

/-- State `q`, `l` left of the head, nearest cell first, the head on the
    first cell of `r`, or on a blank if `r` is empty. -/
def fwd (q : Fin 4) (l r : List Sym) : Config 4 5 :=
  .running q (Tape.atR (l.map cs) (r.map cs))

/-- State `A`, `r` right of the head, the head on the first cell of `l`,
    which is stored nearest cell first; on a blank if `l` is empty. -/
def back (l r : List Sym) : Config 4 5 :=
  .running qA (Tape.atL (l.map cs) (r.map cs))

theorem back_cons (a : Sym) (l r : List Sym) : back (a :: l) r = fwd qA l (a :: r) := rfl

/-- A blank written out at the left end is the blank that is there
    anyway. -/
theorem back_blank (r : List Sym) : back [.blank] r = back [] r := rfl

/-- The table on symbols: what is written, the move and the next state, and
    `none` for the halt. -/
def act (q : Fin 4) (a : Sym) : Option (Sym × Dir × Fin 4) :=
  match q.val, a with
  | 0, .blank => some (.blank, .R, qC)
  | 0, low b => some (high b, .L, qA)
  | 0, high b => some (low b, .L, qA)
  | 1, .blank => some (low true, .L, qA)
  | 1, low b => some (high b, .R, qB)
  | 1, high false => some (low false, .R, qB)
  | 1, high true => some (low true, .R, qC)
  | 2, .blank => none
  | 2, low b => some (high b, .R, qD)
  | 2, high false => some (low true, .R, qC)
  | 2, high true => some (low false, .R, qB)
  | 3, .blank => some (low false, .L, qA)
  | 3, low b => some (high b, .R, qD)
  | 3, high false => some (high false, .R, qA)
  | 3, high true => some (high false, .L, qA)
  | _, _ => none

/-- `act` is the table of `machine`. -/
theorem act_spec (q : Fin 4) (a : Sym) : machine.trans q (cs a) =
    match act q a with
    | none => .halt
    | some (w, d, q') => .step (cs w) d q' := by
  cases a with
  | blank => revert q; decide
  | low b => revert q b; decide
  | high b => revert q b; decide

theorem trans_of_act {q q' : Fin 4} {a w : Sym} {d : Dir} (h : act q a = some (w, d, q')) :
    machine.trans q (cs a) = .step (cs w) d q' := by
  rw [act_spec, h]

/-! ## One step, then the rest -/

variable {q q' : Fin 4} {a w : Sym} {l r : List Sym} {c : Config 4 5}

/-- A step to the right from the first cell of the right list. -/
theorem fwdR (h : act q a = some (w, .R, q')) (k : Reaches machine (fwd q' (w :: l) r) c) :
    Reaches machine (fwd q l (a :: r)) c :=
  (Reaches.atR_right machine (trans_of_act h) (l.map cs) (r.map cs)).trans k

/-- A step to the left from the first cell of the right list. -/
theorem fwdL (h : act q a = some (w, .L, qA)) (k : Reaches machine (back l (w :: r)) c) :
    Reaches machine (fwd q l (a :: r)) c :=
  (Reaches.atR_left machine (trans_of_act h) (l.map cs) (r.map cs)).trans k

/-- A step to the right from the first cell of the left list. -/
theorem backR (h : act qA a = some (w, .R, q')) (k : Reaches machine (fwd q' (w :: l) r) c) :
    Reaches machine (back (a :: l) r) c :=
  fwdR h k

/-- A step to the left from the first cell of the left list. -/
theorem backL (h : act qA a = some (w, .L, qA)) (k : Reaches machine (back l (w :: r)) c) :
    Reaches machine (back (a :: l) r) c :=
  fwdL h k

/-- A step to the right from the blank past the end of the right list. -/
theorem fwdNilR (h : act q .blank = some (w, .R, q')) (k : Reaches machine (fwd q' (w :: l) []) c) :
    Reaches machine (fwd q l []) c :=
  fwdR (r := []) h k

/-- A step to the left from the blank past the end of the right list. -/
theorem fwdNilL (h : act q .blank = some (w, .L, qA)) (k : Reaches machine (back l [w]) c) :
    Reaches machine (fwd q l []) c :=
  fwdL (r := []) h k

/-- A step to the right from the blank past the end of the left list. -/
theorem backNilR (h : act qA .blank = some (w, .R, q')) (k : Reaches machine (fwd q' [w] r) c) :
    Reaches machine (back [] r) c :=
  fwdR (l := []) h k

/-- A step to the left from the blank past the end of the left list. -/
theorem backNilL (h : act qA .blank = some (w, .L, qA)) (k : Reaches machine (back [] (w :: r)) c) :
    Reaches machine (back [] r) c :=
  fwdL (l := []) h k

/-- `C` on the blank past the end of the right list: the halt. -/
theorem halts_C_nil (l : List Sym) : Halts machine (fwd qC l []) :=
  ⟨1, rfl⟩

/-- One step of the machine from a configuration whose scanned cell is
    known, leaving the rest of the chain as the goal. -/
scoped macro "tm_step" : tactic => `(tactic| first
  | refine fwdR (by rfl) ?_ | refine fwdL (by rfl) ?_
  | refine backR (by rfl) ?_ | refine backL (by rfl) ?_
  | refine fwdNilR (by rfl) ?_ | refine fwdNilL (by rfl) ?_
  | refine backNilR (by rfl) ?_ | refine backNilL (by rfl) ?_)

/-! ## Reaching in at least one step -/

/-- `c'` is reached from `c` in at least one step. -/
def ReachesP (c c' : Config 4 5) : Prop := ∃ k, 0 < k ∧ iter (step machine) k c = c'

namespace ReachesP

variable {c₁ c' : Config 4 5}

theorem reaches (h : ReachesP c c') : Reaches machine c c' := by
  obtain ⟨k, _, rfl⟩ := h
  exact ⟨k, run_eq_iter machine k c⟩

theorem trans_reaches (h₁ : ReachesP c c₁) (h₂ : Reaches machine c₁ c') : ReachesP c c' := by
  obtain ⟨a, ha, rfl⟩ := h₁
  obtain ⟨b, rfl⟩ := h₂
  exact ⟨a + b, by omega, by rw [iter_add, run_eq_iter]⟩

/-- A first step to the right from the blank past the end of the left
    list. -/
theorem backNilR (h : act qA .blank = some (w, .R, q')) (k : Reaches machine (fwd q' [w] r) c) :
    ReachesP (back [] r) c :=
  Reaches.iter_pos (step_atR_right machine (trans_of_act h) [] (r.map cs)) k

/-- At least one step to a running configuration, for `machine.ostep`. -/
theorem ostep (h : ReachesP c c') (hc' : c'.isHalted = false) :
    Opt.Reaches₁ machine.ostep c c' :=
  Opt.reaches₁_ostep machine h hc'

end ReachesP

end M4N5

end Utmost
