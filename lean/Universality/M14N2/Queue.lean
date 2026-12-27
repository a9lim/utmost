import Universality.M14N2.Reader

/-!
# The queue sweeps of the (14, 2) machine

`UTMs/Binary14/Queue.lean` of `haskallcurry/UTMs`, without the count of
`D`-reads-`0` events.

Right of the delimiter the tape is a gap of ones, a `0` (the marker), the
queue of bits, and blanks: `queue g xs`, with one blank written out. A queue
is `Valid` when it is made of the words `1` and `0 1`: it ends in a `1` and
has no two zeros in a row, so the first double zero is its end.

- `pop`: `D` crosses the gap and writes a `1` on the marker; the first bit
  of the queue becomes the marker (`F` erases a `1`, keeps a `0`), so the gap
  is one longer and the queue one shorter.
- `empty_pop`: with nothing after the marker, `C` reads a `0`: the halt.
- `push`: `A` crosses the gap and the marker and reads the first bit, which
  stays. On a `1`, `A` and `B` cross the queue and its end is found one cell
  later than on a `0`, where `I` and `J` cross it (`scan_tail`); the `1` that
  `J` and `D` write lands so that a `1` appends `0 1` and a `0` appends `1`.

Every sweep ends in `L` on the cell left of the gap, which is the delimiter.
-/

namespace Utmost

namespace M14N2

open List (replicate)

/-- A queue made of the words `1` and `0 1`. -/
inductive Valid : List Bool → Prop
  | nil : Valid []
  | one {xs : List Bool} : Valid xs → Valid (true :: xs)
  | pair {xs : List Bool} : Valid xs → Valid (false :: true :: xs)

theorem Valid.tail {b : Bool} {xs : List Bool} (h : Valid (b :: xs)) : Valid xs := by
  cases h with
  | one h => exact h
  | pair h => exact .one h

theorem Valid.append {xs ys : List Bool} (h : Valid xs) (g : Valid ys) : Valid (xs ++ ys) := by
  induction h with
  | nil => exact g
  | one _ ih => exact .one ih
  | pair _ ih => exact .pair ih

/-- What an append adds when the first bit of the queue is `b`. -/
def unit : Bool → List Bool
  | false => [true]
  | true => [false, true]

theorem valid_unit (b : Bool) : Valid (unit b) := by
  cases b
  · exact .one .nil
  · exact .pair .nil

/-- The state that crosses the queue when its first bit is `b`. -/
def scanner : Bool → Fin 14
  | false => qI
  | true => qA

/-- Across the rest of the queue to its end, the append, and back to the
    cell the scan started from. -/
theorem scan_tail {xs : List Bool} (h : Valid xs) (b : Bool) (l : List Bool) :
    Reaches machine (fwd (scanner b) (true :: l) (xs ++ [false]))
      (back qL l (true :: (xs ++ (unit b ++ [false])))) := by
  induction h generalizing l with
  | nil =>
    simp only [List.nil_append]
    cases b
    · iterate 6 tm_step
      exact Reaches.refl _ _
    · iterate 8 tm_step
      exact Reaches.refl _ _
  | one _ ih =>
    have t := ih (true :: l)
    simp only [List.cons_append]
    cases b <;> (tm_step; refine t.trans ?_; tm_step; exact Reaches.refl _ _)
  | pair _ ih =>
    have t := ih (false :: true :: l)
    simp only [List.cons_append]
    cases b <;>
      (tm_step; tm_step; refine t.trans ?_; tm_step; tm_step; exact Reaches.refl _ _)

/-- Right of the delimiter: a gap of `g` ones, the marker, the queue, and one
    blank written out. -/
def queue (g : Nat) (xs : List Bool) : List Bool :=
  replicate g true ++ false :: (xs ++ [false])

theorem queue_succ (g : Nat) (xs : List Bool) : queue (g + 1) xs = true :: queue g xs := by
  rw [queue, List.replicate_succ]
  rfl

/-- The append: the first bit `b` stays and `unit b` is added at the end. -/
theorem push {b : Bool} {xs : List Bool} (h : Valid (b :: xs)) (g : Nat) (l : List Bool) :
    Reaches machine (fwd qA l (queue (g + 1) (b :: xs)))
      (back qL l (queue (g + 1) (b :: (xs ++ unit b)))) := by
  induction g generalizing l with
  | succ g ih =>
    rw [queue_succ, queue_succ (g + 1)]
    tm_step
    refine (ih (true :: l)).trans ?_
    tm_step
    exact Reaches.refl _ _
  | zero =>
    cases h with
    | one h =>
      simp only [queue, List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append, List.append_assoc]
      iterate 3 tm_step
      refine (scan_tail h true (false :: true :: l)).trans ?_
      tm_step; tm_step
      exact Reaches.refl _ _
    | pair h =>
      simp only [queue, List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append, List.append_assoc]
      iterate 4 tm_step
      refine (scan_tail h false (false :: false :: true :: l)).trans ?_
      iterate 5 tm_step
      exact Reaches.refl _ _

/-- The delete: the first bit goes and the gap is one longer. -/
theorem pop {b : Bool} {xs : List Bool} (h : Valid (b :: xs)) (g : Nat) (l : List Bool) :
    Reaches machine (fwd qD l (queue g (b :: xs))) (back qL l (queue (g + 1) xs)) := by
  induction g generalizing l with
  | succ g ih =>
    rw [queue_succ, queue_succ (g + 1)]
    tm_step
    refine (ih (true :: l)).trans ?_
    tm_step
    exact Reaches.refl _ _
  | zero =>
    cases h with
    | one h =>
      simp only [queue, List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append]
      iterate 3 tm_step
      exact Reaches.refl _ _
    | pair h =>
      simp only [queue, List.replicate_succ, List.replicate_zero, List.cons_append,
        List.nil_append]
      iterate 5 tm_step
      exact Reaches.refl _ _

/-- The delete on an empty queue: the machine halts. -/
theorem empty_pop (g : Nat) (l : List Bool) : Halts machine (fwd qD l (queue g [])) := by
  induction g generalizing l with
  | succ g ih =>
    rw [queue_succ]
    exact (fwdR (by rfl) (Reaches.refl _ _)).halts_of (ih (true :: l))
  | zero =>
    have s : Reaches machine (fwd qD l [false, false]) (fwd qC (false :: true :: l) []) := by
      tm_step; tm_step
      exact Reaches.refl _ _
    exact s.halts_of (halts_C_nil _)

end M14N2

end Utmost
