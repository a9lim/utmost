import Utmost.Sweep
import Utmost.OptStep

/-!
# The (14, 2) machine

haskallcurry's universal machine with 14 states and 2 symbols
(`haskallcurry/UTMs`, 2026; `UTMs/Binary14/Machine.lean` there), its states in
their order `A B C D F I J L M U V W X Y`, and the tools the rest of
`Universality/M14N2/` uses to follow it one step at a time.

The tape of every statement is a pair of lists of bits, `0` the blank:
`fwd q l r` is state `q` with `l` left of the head, nearest cell first, and the
head on the first cell of `r`; `back q l r` is the head on the first cell of
`l` instead. They are `Tape.atR` and `Tape.atL` of `Utmost/Sweep.lean` with the
bits written as symbols.

A single step is one of eight lemmas, "one step, then the rest": `fwdR`,
`fwdL`, `backR`, `backL` when the scanned cell is the head of a list, and
`fwdNilR`, `fwdNilL`, `backNilR`, `backNilL` when the head has run past the end
of the written tape and reads a blank. Each asks for the entry of the table
as an equation `act q a = some (w, d, q')`, which `rfl` settles and which
fills in what is written and the next state. The tactic `tm_step` tries the
eight.
-/

namespace Utmost

namespace M14N2

/-- Standard-format TM (14, 2): `0RB1RA_0RG1RA_---1LH_1RE1RD_0RC0LC_0RG1RF_1LD1RF_0LI1LH_1LN1LH_0RA1RK_0RJ1RL_0RD1RM_1RL0RJ_0RJ1RE` -/
def machine : Utmost.TM 14 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .R ⟨6, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 2, 0 => .halt
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨7, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨4, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 4, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 4, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 5, 0 => .step ⟨0, by omega⟩ .R ⟨6, by omega⟩
  | 5, 1 => .step ⟨1, by omega⟩ .R ⟨5, by omega⟩
  | 6, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 6, 1 => .step ⟨1, by omega⟩ .R ⟨5, by omega⟩
  | 7, 0 => .step ⟨0, by omega⟩ .L ⟨8, by omega⟩
  | 7, 1 => .step ⟨1, by omega⟩ .L ⟨7, by omega⟩
  | 8, 0 => .step ⟨1, by omega⟩ .L ⟨13, by omega⟩
  | 8, 1 => .step ⟨1, by omega⟩ .L ⟨7, by omega⟩
  | 9, 0 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 9, 1 => .step ⟨1, by omega⟩ .R ⟨10, by omega⟩
  | 10, 0 => .step ⟨0, by omega⟩ .R ⟨9, by omega⟩
  | 10, 1 => .step ⟨1, by omega⟩ .R ⟨11, by omega⟩
  | 11, 0 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 11, 1 => .step ⟨1, by omega⟩ .R ⟨12, by omega⟩
  | 12, 0 => .step ⟨1, by omega⟩ .R ⟨11, by omega⟩
  | 12, 1 => .step ⟨0, by omega⟩ .R ⟨9, by omega⟩
  | 13, 0 => .step ⟨0, by omega⟩ .R ⟨9, by omega⟩
  | 13, 1 => .step ⟨1, by omega⟩ .R ⟨4, by omega⟩
  | _, _ => .halt

/-! ## States

Named as in the source, in its order. -/

/-- `A`: the append command, across the gap and the marker; also across a
    queue whose first bit is `1`. -/
abbrev qA : Fin 14 := 0
/-- `B`: `A` one cell after a `0`. -/
abbrev qB : Fin 14 := 1
/-- `C`: after `F`; on a `0` it halts, the only halt. -/
abbrev qC : Fin 14 := 2
/-- `D`: the delete command, across the gap to the marker, which it turns
    into a `1`; also what `J` hands to at the end of the queue. -/
abbrev qD : Fin 14 := 3
/-- `F`: one cell after `D` or `Y` has written a `1`. -/
abbrev qF : Fin 14 := 4
/-- `I`: across a queue whose first bit is `0`. -/
abbrev qI : Fin 14 := 5
/-- `J`: `I` one cell after a `0`. -/
abbrev qJ : Fin 14 := 6
/-- `L`: the way back to the left, over ones; the start state. -/
abbrev qL : Fin 14 := 7
/-- `M`: `L` one cell after a `0`. -/
abbrev qM : Fin 14 := 8
/-- `U`: the prefix-XOR sweep with carry `0`, on the first cell of a pair. -/
abbrev qU : Fin 14 := 9
/-- `V`: carry `0`, on the second cell of a pair. -/
abbrev qV : Fin 14 := 10
/-- `W`: carry `1`, on the first cell of a pair. -/
abbrev qW : Fin 14 := 11
/-- `X`: carry `1`, on the second cell of a pair. -/
abbrev qX : Fin 14 := 12
/-- `Y`: `M` one cell after a second `0`. -/
abbrev qY : Fin 14 := 13

/-! ## Bits as symbols -/

/-- A bit as a tape symbol. -/
def cb : Bool → Fin 2
  | false => 0
  | true => 1

/-- State `q`, `l` left of the head, nearest cell first, the head on the
    first cell of `r`, or on a blank if `r` is empty. -/
def fwd (q : Fin 14) (l r : List Bool) : Config 14 2 :=
  .running q (Tape.atR (l.map cb) (r.map cb))

/-- State `q`, `r` right of the head, the head on the first cell of `l`,
    which is stored nearest cell first; on a blank if `l` is empty. -/
def back (q : Fin 14) (l r : List Bool) : Config 14 2 :=
  .running q (Tape.atL (l.map cb) (r.map cb))

theorem back_cons (q : Fin 14) (a : Bool) (l r : List Bool) :
    back q (a :: l) r = fwd q l (a :: r) := rfl

/-- The table on bits: what is written, the move and the next state, and
    `none` for the halt. -/
def act (q : Fin 14) (a : Bool) : Option (Bool × Dir × Fin 14) :=
  match q.val, a with
  | 0, false => some (false, .R, qB)
  | 0, true => some (true, .R, qA)
  | 1, false => some (false, .R, qJ)
  | 1, true => some (true, .R, qA)
  | 2, false => none
  | 2, true => some (true, .L, qL)
  | 3, false => some (true, .R, qF)
  | 3, true => some (true, .R, qD)
  | 4, false => some (false, .R, qC)
  | 4, true => some (false, .L, qC)
  | 5, false => some (false, .R, qJ)
  | 5, true => some (true, .R, qI)
  | 6, false => some (true, .L, qD)
  | 6, true => some (true, .R, qI)
  | 7, false => some (false, .L, qM)
  | 7, true => some (true, .L, qL)
  | 8, false => some (true, .L, qY)
  | 8, true => some (true, .L, qL)
  | 9, false => some (false, .R, qA)
  | 9, true => some (true, .R, qV)
  | 10, false => some (false, .R, qU)
  | 10, true => some (true, .R, qW)
  | 11, false => some (false, .R, qD)
  | 11, true => some (true, .R, qX)
  | 12, false => some (true, .R, qW)
  | 12, true => some (false, .R, qU)
  | 13, false => some (false, .R, qU)
  | 13, true => some (true, .R, qF)
  | _, _ => none

/-- `act` is the table of `machine`. -/
theorem act_spec : ∀ (q : Fin 14) (a : Bool), machine.trans q (cb a) =
    match act q a with
    | none => .halt
    | some (w, d, q') => .step (cb w) d q' := by
  decide

theorem trans_of_act {q q' : Fin 14} {a w : Bool} {d : Dir} (h : act q a = some (w, d, q')) :
    machine.trans q (cb a) = .step (cb w) d q' := by
  rw [act_spec, h]

/-! ## One step, then the rest -/

variable {q q' : Fin 14} {a w : Bool} {l r : List Bool} {c : Config 14 2}

/-- A step to the right from the first cell of the right list. -/
theorem fwdR (h : act q a = some (w, .R, q')) (k : Reaches machine (fwd q' (w :: l) r) c) :
    Reaches machine (fwd q l (a :: r)) c :=
  (Reaches.atR_right machine (trans_of_act h) (l.map cb) (r.map cb)).trans k

/-- A step to the left from the first cell of the right list. -/
theorem fwdL (h : act q a = some (w, .L, q')) (k : Reaches machine (back q' l (w :: r)) c) :
    Reaches machine (fwd q l (a :: r)) c :=
  (Reaches.atR_left machine (trans_of_act h) (l.map cb) (r.map cb)).trans k

/-- A step to the right from the first cell of the left list. -/
theorem backR (h : act q a = some (w, .R, q')) (k : Reaches machine (fwd q' (w :: l) r) c) :
    Reaches machine (back q (a :: l) r) c :=
  fwdR h k

/-- A step to the left from the first cell of the left list. -/
theorem backL (h : act q a = some (w, .L, q')) (k : Reaches machine (back q' l (w :: r)) c) :
    Reaches machine (back q (a :: l) r) c :=
  fwdL h k

/-- A step to the right from the blank past the end of the right list. -/
theorem fwdNilR (h : act q false = some (w, .R, q')) (k : Reaches machine (fwd q' (w :: l) []) c) :
    Reaches machine (fwd q l []) c :=
  fwdR (r := []) h k

/-- A step to the left from the blank past the end of the right list. -/
theorem fwdNilL (h : act q false = some (w, .L, q')) (k : Reaches machine (back q' l [w]) c) :
    Reaches machine (fwd q l []) c :=
  fwdL (r := []) h k

/-- A step to the right from the blank past the end of the left list. -/
theorem backNilR (h : act q false = some (w, .R, q')) (k : Reaches machine (fwd q' [w] r) c) :
    Reaches machine (back q [] r) c :=
  fwdR (l := []) h k

/-- A step to the left from the blank past the end of the left list. -/
theorem backNilL (h : act q false = some (w, .L, q'))
    (k : Reaches machine (back q' [] (w :: r)) c) : Reaches machine (back q [] r) c :=
  fwdL (l := []) h k

/-- `C` on a `0`: the halt. -/
theorem halts_C (l r : List Bool) : Halts machine (fwd qC l (false :: r)) :=
  ⟨1, rfl⟩

/-- `C` on the blank past the end of the right list: the halt. -/
theorem halts_C_nil (l : List Bool) : Halts machine (fwd qC l []) :=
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
def ReachesP (c c' : Config 14 2) : Prop := ∃ k, 0 < k ∧ iter (step machine) k c = c'

namespace ReachesP

variable {c₁ c' : Config 14 2}

theorem reaches (h : ReachesP c c') : Reaches machine c c' := by
  obtain ⟨k, _, rfl⟩ := h
  exact ⟨k, run_eq_iter machine k c⟩

theorem trans_reaches (h₁ : ReachesP c c₁) (h₂ : Reaches machine c₁ c') : ReachesP c c' := by
  obtain ⟨a, ha, rfl⟩ := h₁
  obtain ⟨b, rfl⟩ := h₂
  exact ⟨a + b, by omega, by rw [iter_add, run_eq_iter]⟩

/-- A chain and then at least one step is at least one step. -/
theorem of_reaches_trans (h₁ : Reaches machine c c₁) (h₂ : ReachesP c₁ c') : ReachesP c c' := by
  obtain ⟨a, rfl⟩ := h₁
  obtain ⟨b, hb, rfl⟩ := h₂
  exact ⟨a + b, by omega, by rw [iter_add, run_eq_iter]⟩

theorem trans (h₁ : ReachesP c c₁) (h₂ : ReachesP c₁ c') : ReachesP c c' :=
  h₁.trans_reaches h₂.reaches

/-- A first step to the left from the first cell of the left list. -/
theorem backL (h : act q a = some (w, .L, q')) (k : Reaches machine (back q' l (w :: r)) c) :
    ReachesP (back q (a :: l) r) c :=
  Reaches.iter_pos (step_atL_left machine (trans_of_act h) (l.map cb) (r.map cb)) k

/-- At least one step to a running configuration, for `machine.ostep`. -/
theorem ostep (h : ReachesP c c') (hc' : c'.isHalted = false) :
    Opt.Reaches₁ machine.ostep c c' :=
  Opt.reaches₁_ostep machine h hc'

end ReachesP

end M14N2

end Utmost
