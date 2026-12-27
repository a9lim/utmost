import Universality.M4N5.Reader

/-!
# The queue sweeps of the (4, 5) machine

`UTMs/FourFive/Queue.lean` of `haskallcurry/UTMs`, and from its `Halt.lean`
the delete that halts.

Right of the register the tape is a gap of low zeros, at least one, then the
*gate*, a high digit, then the data, low digits, and blank tape: `line g b w`.
The gate is *closed* when it is the high zero `3` and *open* when it is the
high one `4`.

A command comes out of the register as `B`, the append, or `C`, the delete,
and the first cell of the gap turns the `C` into `D`. Both raise the gap to
its high form on the way right, and `A` lowers it again on the way back
(`Trip.gap`), as it does every cell that the sweep has crossed. So a sweep is
a `Trip`: it starts on the first cell of the gap and ends in `A` on the cell
left of it, and only what happens at the gate differs.

- `closed_push`: `B` lowers the closed gate, crosses the data and writes a
  low one on the first blank; `A` raises the gate again.
- `open_push`: `B` lowers the open gate and goes on as `C`, which the first
  digit of the data turns into `D`; `D` crosses the rest and writes a low
  zero on the first blank. There has to be a first digit: on a blank, `C`
  would halt.
- `close`: `D` turns the open gate into a closed one and turns round.
- `pop`: `D` leaves the closed gate as it is and goes on as `A`, which
  raises the first digit of the data and turns round on it; on the way back
  it lowers the old gate. So the old gate is one more cell of the gap, and
  the first digit of the data is the new gate.
- `empty_pop`: with no data behind the closed gate, that `A` is on a blank,
  goes right as `C`, and `C` reads a blank: the halt.

`Trip.execute` is a whole command: the visit to the register that reads it,
the sweep, and the way back to the blank left of the register.
-/

namespace Utmost

namespace M4N5

open Sym
open List (replicate)
open M2N14 (enc)

/-- Right of the register: a gap of `g + 1` low zeros, the gate, closed for
    `b = false` and open for `b = true`, and the data `w` in low digits. -/
def line (g : Nat) (b : Bool) (w : List Bool) : List Sym :=
  replicate (g + 1) (low false) ++ high b :: w.map low

/-- A sweep from the first cell of `u` in state `q` that comes back in `A`
    to the cell left of it, with `v` where `u` was. -/
def Trip (q : Fin 4) (u v : List Sym) : Prop :=
  ∀ l, Reaches machine (fwd q l u) (back l v)

/-- The state that crosses the gap for the command `c`, and the data after
    the gate `c` on an append: `B` or `D`. Both raise a low digit and go
    on. -/
def cross : Bool → Fin 4
  | false => qB
  | true => qD

/-- A low digit in front of a trip is raised on the way right and lowered
    on the way back. -/
theorem Trip.wrap {c : Bool} {u v : List Sym} (h : Trip (cross c) u v) (x : Bool) :
    Trip (cross c) (low x :: u) (low x :: v) := by
  intro l
  cases c <;> (tm_step; refine (h _).trans ?_; tm_step; exact Reaches.refl _ _)

/-- The gap in front of a trip: the command `c` comes in as `carry c` and
    crosses as `cross c`. -/
theorem Trip.gap {c : Bool} {u v : List Sym} (h : Trip (cross c) u v) (g : Nat) :
    Trip (carry c) (replicate (g + 1) (low false) ++ u) (replicate (g + 1) (low false) ++ v) := by
  have hh : ∀ n, Trip (cross c) (replicate n (low false) ++ u) (replicate n (low false) ++ v) := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih => exact ih.wrap false
  intro l
  show Reaches machine (fwd (carry c) l (low false :: (replicate g (low false) ++ u)))
    (back l (low false :: (replicate g (low false) ++ v)))
  cases c <;> (tm_step; refine (hh g _).trans ?_; tm_step; exact Reaches.refl _ _)

/-- Across the data to the first blank, where `B` writes a low one and `D`
    a low zero, and back. -/
theorem append_end (b : Bool) (w : List Bool) :
    Trip (cross b) (w.map low) ((w ++ [!b]).map low) := by
  induction w with
  | nil =>
    intro l
    cases b <;> (tm_step; exact Reaches.refl _ _)
  | cons x w ih => exact ih.wrap x

/-- The append at a closed gate: a low one is added to the data. -/
theorem closed_push (g : Nat) (w : List Bool) :
    Trip qB (line g false w) (line g false (w ++ [true])) := by
  refine Trip.gap (c := false) ?_ g
  intro l
  tm_step
  refine (append_end false w _).trans ?_
  tm_step
  exact Reaches.refl _ _

/-- The append at an open gate with a digit behind it: a low zero is added
    to the data. -/
theorem open_push (g : Nat) (x : Bool) (w : List Bool) :
    Trip qB (line g true (x :: w)) (line g true (x :: w ++ [false])) := by
  refine Trip.gap (c := false) ?_ g
  intro l
  show Reaches machine (fwd qB l (high true :: low x :: w.map low))
    (back l (high true :: low x :: (w ++ [false]).map low))
  tm_step
  tm_step
  refine (append_end true w _).trans ?_
  tm_step
  tm_step
  exact Reaches.refl _ _

/-- The append: the gate `b` stays and the digit `!b` is added to the data,
    which is not empty if the gate is open. -/
theorem push (g : Nat) (b : Bool) (w : List Bool) (h : b = true → w ≠ []) :
    Trip qB (line g b w) (line g b (w ++ [!b])) := by
  cases b with
  | false => exact closed_push g w
  | true =>
    cases w with
    | nil => exact absurd rfl (h rfl)
    | cons x w => exact open_push g x w

/-- The delete at an open gate: the gate closes. -/
theorem close (g : Nat) (w : List Bool) : Trip qC (line g true w) (line g false w) := by
  refine Trip.gap (c := true) ?_ g
  intro l
  tm_step
  exact Reaches.refl _ _

/-- The delete at a closed gate: the gate becomes a cell of the gap and the
    first digit of the data becomes the gate. -/
theorem pop (g : Nat) (x : Bool) (w : List Bool) :
    Trip qC (line g false (x :: w)) (line (g + 1) x w) := by
  have e : line (g + 1) x w =
      replicate (g + 1) (low false) ++ low false :: high x :: w.map low := by
    rw [replicate_append_cons, line, List.replicate_succ]
    rfl
  rw [e]
  refine Trip.gap (c := true) ?_ g
  intro l
  show Reaches machine (fwd qD l (high false :: low x :: w.map low))
    (back l (low false :: high x :: w.map low))
  tm_step
  tm_step
  tm_step
  exact Reaches.refl _ _

/-- `D` across what is left of the gap to a closed gate with no data: `A`
    turns round on the blank after the gate and `C` halts on the next. -/
theorem sweep_end : ∀ (n : Nat) (l : List Sym),
    Halts machine (fwd qD l (replicate n (low false) ++ [high false]))
  | 0, l => by
    have s : Reaches machine (fwd qD l [high false]) (fwd qC (.blank :: high false :: l) []) := by
      tm_step
      tm_step
      exact Reaches.refl _ _
    exact s.halts_of (halts_C_nil _)
  | n + 1, l => (fwdR (by rfl) (Reaches.refl _ _)).halts_of (sweep_end n (high false :: l))

/-- The delete at a closed gate with no data: the machine halts. -/
theorem empty_pop (g : Nat) (l : List Sym) : Halts machine (fwd qC l (line g false [])) :=
  (fwdR (by rfl) (Reaches.refl _ _)).halts_of (sweep_end g (high false :: l))

/-- The machine between two commands: in `A` on the blank left of the
    register for the command string `p`, with a gap of `g + 1`, the gate
    `b` and the data `w`. -/
def rest (d : Nat) (p : List Bool) (g : Nat) (b : Bool) (w : List Bool) : Config 4 5 :=
  home d p (line g b w)

/-- A whole command: the visit to the register that reads `b` and moves it
    to the back of the string, the sweep, and the way back. -/
theorem Trip.execute {b : Bool} {bs : List Bool} {u v : List Sym} (h : Trip (carry b) u v)
    {d : Nat} (hl : (b :: bs).length = 2 ^ d) (ok : cut (enc d (b :: bs)) ≠ none) :
    cut (enc d (bs ++ [b])) ≠ none ∧ ReachesP (home d (b :: bs) u) (home d (bs ++ [b]) v) :=
  ⟨(register_step hl ok).1, (next_command hl ok u).trans_reaches ((h _).trans (restore d _ _))⟩

end M4N5

end Utmost
