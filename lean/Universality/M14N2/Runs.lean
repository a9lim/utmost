import Universality.M14N2.Queue
import Utmost.WordQueue

/-!
# From sweeps to runs

`UTMs/Binary14/Runs.lean` of `haskallcurry/UTMs`, without the count of
`D`-reads-`0` events.

The command string is a cyclic list of *runs*, `cmds k`: `k` appends and one
delete. One run reads and removes the first bit `b` of the queue and adds `k`
copies of `unit b` (`one_run`); on an empty queue its delete halts
(`end_run`).

`Chunk p u v` (`Utmost/BitQueue.lean`) says that the runs `p`, one for each
bit of `u`, add `v` in all: it is how a block of the layer above is spelled
out in runs. `chunk_run` is the machine's run through such a block, with any
commands after it and any queue behind it.
-/

namespace Utmost

namespace M14N2

open List (replicate)
open BitQueue (Valid unit valid_unit cmds cmds_zero cmds_succ Chunk)

/-- The machine between two commands: in `L` on the delimiter, after `t`
    visits to the program and with a gap of `g + 2` ones. -/
def running (d t g : Nat) (program data : List Bool) : Config 14 2 :=
  back qL (store d t program) (queue (g + 2) data)

/-- One run on a queue with a first bit `b`: the bit goes and `k` copies of
    `unit b` are added. -/
theorem one_run {d k : Nat} {b : Bool} {xs rest : List Bool}
    (hw : (cmds k ++ rest).length = 2 ^ d) (hx : Valid (b :: xs)) (t g : Nat) :
    ReachesP (running d t g (cmds k ++ rest) (b :: xs))
      (running d (t + (cmds k).length) (g + 1) (rest ++ cmds k) (xs ++ copies k (unit b))) := by
  induction k generalizing t xs rest with
  | zero =>
    simp only [cmds_zero, List.cons_append, List.nil_append, copies_zero, List.append_nil,
      List.length_cons, List.length_nil] at hw ⊢
    exact (next_command d t true rest _ hw).trans_reaches (pop hx (g + 2) _)
  | succ k ih =>
    rw [cmds_succ, List.cons_append] at hw ⊢
    have hp := (next_command d t false (cmds k ++ rest) (queue (g + 2) (b :: xs)) hw).trans_reaches
      (push hx (g + 1) _)
    have h' := ih (rest := rest ++ [false]) (xs := xs ++ unit b) (by
      simp only [List.length_append, List.length_cons, List.length_nil] at hw ⊢
      omega) (hx.append (valid_unit b)) (t + 1)
    rw [List.length_cons, copies_succ,
      show t + ((cmds k).length + 1) = t + 1 + (cmds k).length by omega]
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hp h' ⊢
    exact hp.trans h'

/-- A run on the empty queue: its delete halts the machine. -/
theorem end_run {d : Nat} {rest : List Bool} (hw : (true :: rest).length = 2 ^ d) (t g : Nat) :
    Halts machine (running d t g (true :: rest) []) :=
  (next_command d t true rest _ hw).reaches.halts_of (empty_pop (g + 2) _)

/-- The machine's run through a chunk: the commands `p` go to the back of
    the string, the bits `u` leave the queue, and `v` is added behind what
    was there. -/
theorem chunk_run {d : Nat} {p u v : List Bool} (h : Chunk p u v) (rest xs : List Bool)
    (hw : (p ++ rest).length = 2 ^ d) (hx : Valid (u ++ xs)) (t g : Nat) (hne : u ≠ []) :
    ReachesP (running d t g (p ++ rest) (u ++ xs))
      (running d (t + p.length) (g + u.length) (rest ++ p) (xs ++ v)) := by
  induction h generalizing rest xs t g with
  | nil => exact absurd rfl hne
  | @cons p u v k b h ih =>
    rw [List.append_assoc] at hw ⊢
    rw [List.cons_append] at hx ⊢
    have hs := one_run hw hx t g
    cases u with
    | nil =>
      cases h
      simpa only [List.nil_append, List.append_nil, List.length_nil, List.length_cons] using hs
    | cons a u =>
      have hr := ih (rest ++ cmds k) (xs ++ copies k (unit b))
        (by simp only [List.length_append] at hw ⊢; omega)
        (by rw [← List.append_assoc]; exact hx.tail.append ((valid_unit b).copies k))
        (t + (cmds k).length) (g + 1) (by simp)
      rw [List.length_append, List.length_cons, ← Nat.add_assoc,
        show g + ((a :: u).length + 1) = g + 1 + (a :: u).length by omega]
      simp only [List.append_assoc] at hs hr ⊢
      exact hs.trans hr

end M14N2

end Utmost
