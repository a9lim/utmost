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

`Chunk p u v` says that the runs `p`, one for each bit of `u`, add `v` in all:
it is how a block of the layer above is spelled out in runs. `Chunk.run` is
the machine's run through such a block, with any commands after it and any
queue behind it.
-/

namespace Utmost

namespace M14N2

open List (replicate)

theorem Valid.copies {u : List Bool} (h : Valid u) (n : Nat) : Valid (copies n u) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [copies_succ]
    exact h.append ih

/-- A run: `k` appends and a delete. -/
def cmds (k : Nat) : List Bool := replicate k false ++ [true]

theorem cmds_zero : cmds 0 = [true] := rfl

theorem cmds_succ (k : Nat) : cmds (k + 1) = false :: cmds k := by
  rw [cmds, List.replicate_succ]
  rfl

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

/-- `Chunk p u v`: the runs `p` read the bits `u`, one run a bit, and add
    `v`. -/
inductive Chunk : List Bool → List Bool → List Bool → Prop
  | nil : Chunk [] [] []
  | cons {p u v : List Bool} (k : Nat) (b : Bool) : Chunk p u v →
      Chunk (cmds k ++ p) (b :: u) (copies k (unit b) ++ v)

namespace Chunk

variable {p u v p' u' v' : List Bool}

theorem single (k : Nat) (b : Bool) : Chunk (cmds k) [b] (copies k (unit b)) := by
  simpa only [List.append_nil] using cons k b nil

theorem append (h : Chunk p u v) (h' : Chunk p' u' v') :
    Chunk (p ++ p') (u ++ u') (v ++ v') := by
  induction h with
  | nil => exact h'
  | cons k b _ ih =>
    rw [List.append_assoc, List.cons_append, List.append_assoc]
    exact cons k b ih

/-- The machine's run through a chunk: the commands `p` go to the back of
    the string, the bits `u` leave the queue, and `v` is added behind what
    was there. -/
theorem run {d : Nat} (h : Chunk p u v) (rest xs : List Bool)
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

end Chunk

end M14N2

end Utmost
