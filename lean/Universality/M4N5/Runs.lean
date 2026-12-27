import Universality.M4N5.Queue
import Utmost.BitQueue

/-!
# From sweeps to runs

`UTMs/FourFive/Bit.lean` and `Chunk.lean` of `haskallcurry/UTMs`, without
the count of cells that its numerical readout needs.

The gate and the data stand for a queue of bits, the queue of
`Utmost/BitQueue.lean` (`stream`): a low zero is the word `1`, a low one the
word `0 1`, and an open gate is one more `1` in front. A delete removes
exactly one bit `b` of that queue and leaves the gate open exactly when `b`
is a `0` (`delete`): the `1` of a word `0 1` is still to come. An append
then adds the digit `b`, which is the word `unit b` (`push_many`). So where
the machine with 14 states appends `k` times and then deletes, this one
deletes and then appends `k` times, and the gate is what remembers the bit.

The command string on the tape is therefore the string of runs with its last
delete moved to the front: `Ready d program queue c` says that `c` is the
machine between two runs, holding the string of runs `program` and the queue
`queue`. One run is `single_run`.

An append at an open gate needs a digit behind the gate. The open gate is one
bit of the queue, so two more bits behind the one that the run has deleted
are enough, and a run that appends finds them if two more runs follow it in
its chunk, since each of those is there to read a bit. `Safe m p` says that
every append of `p` has at least `m` deletes after it in `p`, and `process`
is the machine's run through a chunk with `Safe 3`. `finish` is the empty
queue: the delete at the front halts the machine.
-/

namespace Utmost

namespace M4N5

open Sym
open List (replicate)
open M2N14 (enc)
open BitQueue (unit cmds cmds_zero cmds_succ Chunk)

/-! ## The queue of bits -/

/-- The bits that the gate `b` and the data `w` stand for. -/
def stream : Bool → List Bool → List Bool
  | false, w => w.flatMap unit
  | true, w => true :: w.flatMap unit

theorem stream_append (b : Bool) (w u : List Bool) :
    stream b (w ++ u) = stream b w ++ u.flatMap unit := by
  cases b
  · exact List.flatMap_append
  · exact congrArg (true :: ·) List.flatMap_append

theorem stream_nil {b : Bool} {w : List Bool} (h : stream b w = []) : b = false ∧ w = [] := by
  cases b with
  | true => cases h
  | false =>
    cases w with
    | nil => exact ⟨rfl, rfl⟩
    | cons x w => cases x <;> cases h

theorem flatMap_unit_replicate (k : Nat) (b : Bool) :
    (replicate k b).flatMap unit = copies k (unit b) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.flatMap_cons, copies_succ, ih]

/-- The delete removes the first bit `b` of the queue; the gate is then
    open exactly when `b` is a `0`. -/
theorem delete {g : Nat} {a b : Bool} {xs w : List Bool} (h : stream a w = b :: xs) :
    ∃ n v, Trip qC (line g a w) (line n (!b) v) ∧ stream (!b) v = xs := by
  cases a with
  | true =>
    have h' : true :: w.flatMap unit = b :: xs := h
    cases h'
    exact ⟨g, w, close g w, rfl⟩
  | false =>
    cases w with
    | nil => cases h
    | cons x w =>
      cases x
      · have h' : true :: w.flatMap unit = b :: xs := h
        cases h'
        exact ⟨g + 1, w, pop g false w, rfl⟩
      · have h' : false :: true :: w.flatMap unit = b :: xs := h
        cases h'
        exact ⟨g + 1, w, pop g true w, rfl⟩

/-- `k` appends at the gate `a`: `k` digits `!a` are added to the data. The
    data is not empty if the gate is open. -/
theorem push_many {d k g : Nat} {p w : List Bool} {a : Bool}
    (h : (replicate k false ++ p).length = 2 ^ d)
    (ok : cut (enc d (replicate k false ++ p)) ≠ none) (hs : 0 < k → a = true → w ≠ []) :
    Reaches machine (rest d (replicate k false ++ p) g a w)
      (rest d (p ++ replicate k false) g a (w ++ replicate k (!a))) := by
  induction k generalizing w p with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, List.append_nil]
    exact Reaches.refl _ _
  | succ k ih =>
    have e0 : replicate (k + 1) false ++ p = false :: (replicate k false ++ p) := rfl
    rw [e0] at h ok ⊢
    obtain ⟨hc, hr⟩ := Trip.execute (b := false) (push g a w (hs (by omega))) h ok
    rw [List.append_assoc] at hc hr
    have hh := ih (p := p ++ [false]) (w := w ++ [!a]) (by
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.length_replicate] at h ⊢
      omega) hc (by simp)
    have e1 : p ++ [false] ++ replicate k false = p ++ replicate (k + 1) false := by
      rw [List.append_assoc]
      rfl
    have e2 : w ++ [!a] ++ replicate k (!a) = w ++ replicate (k + 1) (!a) := by
      rw [List.append_assoc]
      rfl
    rw [e1, e2] at hh
    exact hr.reaches.trans hh

/-! ## One run -/

/-- The machine between two runs, holding the string of runs `program` and
    the queue `queue`. The string ends with a delete, and on the tape that
    delete is at the front. -/
def Ready (d : Nat) (program queue : List Bool) (c : Config 4 5) : Prop :=
  ∃ p g a w, program = p ++ [true] ∧ stream a w = queue ∧ c = rest d (true :: p) g a w

/-- One run on a queue with a first bit `b`: the bit goes and `k` copies of
    `unit b` are added. If the run appends, two more bits have to be in the
    queue. -/
theorem single_run {d k : Nat} {b : Bool} {xs u : List Bool} {c : Config 4 5}
    (hp : (cmds k ++ u).length = 2 ^ d) (hq : Ready d (cmds k ++ u) (b :: xs) c)
    (hs : 0 < k → 2 ≤ xs.length) :
    ∃ c', Ready d (u ++ cmds k) (xs ++ copies k (unit b)) c' ∧ ReachesP c c' := by
  obtain ⟨p, g, a, w, he, hw, rfl⟩ := hq
  obtain ⟨j, v, ht, hv⟩ := delete (g := g) hw
  have hl : (true :: p).length = 2 ^ d := by
    rw [he] at hp
    simpa using hp
  obtain ⟨hcut, hr⟩ := Trip.execute (b := true) ht hl (can_read hl)
  have he' : p ++ [true] = replicate k false ++ true :: u := by
    rw [← he, cmds, List.append_assoc]
    rfl
  rw [he'] at hcut hr
  have hk : 0 < k → (!b) = true → v ≠ [] := by
    intro h _ hv0
    have hh := hs h
    rw [← hv, hv0] at hh
    cases b <;> simp [stream] at hh
  have ha := push_many (g := j) (by rw [← he', ← he]; exact hp) hcut hk
  refine ⟨_, ⟨u ++ replicate k false, j, !b, v ++ replicate k (!(!b)), ?_, ?_, rfl⟩,
    hr.trans_reaches ha⟩
  · rw [cmds, List.append_assoc]
  · rw [stream_append, hv, Bool.not_not, flatMap_unit_replicate]

/-! ## Appends with deletes after them -/

/-- The number of deletes in a command string. -/
def deletes : List Bool → Nat
  | [] => 0
  | true :: p => deletes p + 1
  | false :: p => deletes p

theorem deletes_append (p q : List Bool) : deletes (p ++ q) = deletes p + deletes q := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons b p ih =>
    cases b
    · exact ih
    · show deletes (p ++ q) + 1 = deletes p + 1 + deletes q
      omega

theorem deletes_cmds (k : Nat) (p : List Bool) : deletes (cmds k ++ p) = deletes p + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cmds_succ]
    exact ih

/-- A chunk has a delete for each bit it reads. -/
theorem deletes_chunk {p u v : List Bool} (h : Chunk p u v) : deletes p = u.length := by
  induction h with
  | nil => rfl
  | cons k b _ ih => rw [deletes_cmds, ih, List.length_cons]

theorem deletes_replicate (j : Nat) : deletes (replicate j true) = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ]
    exact congrArg (· + 1) ih

/-- Every append of `p` has at least `m` deletes after it in `p`. -/
def Safe (m : Nat) : List Bool → Prop
  | [] => True
  | true :: p => Safe m p
  | false :: p => m ≤ deletes p ∧ Safe m p

namespace Safe

variable {m m' : Nat} {p : List Bool}

theorem mono (h : Safe m p) (hm : m' ≤ m) : Safe m' p := by
  induction p with
  | nil => trivial
  | cons b p ih =>
    cases b
    · exact ⟨Nat.le_trans hm h.1, ih h.2⟩
    · exact ih h

/-- A run in front: its appends have its own delete after them. -/
theorem run (k : Nat) (h : Safe m p) (hk : m ≤ deletes p + 1) : Safe m (cmds k ++ p) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [cmds_succ]
    have e := deletes_cmds k p
    exact ⟨show m ≤ deletes (cmds k ++ p) by omega, ih⟩

/-- Without the first run. -/
theorem of_run {k : Nat} (h : Safe m (cmds k ++ p)) : Safe m p := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [cmds_succ] at h
    exact ih h.2

/-- A first run that appends has `m` deletes from its own on. -/
theorem room {k : Nat} (h : Safe m (cmds k ++ p)) (hk : 0 < k) : m ≤ deletes p + 1 := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [cmds_succ] at h
  have h1 : m ≤ deletes (cmds k ++ p) := h.1
  rw [deletes_cmds] at h1
  exact h1

/-- A string of deletes has no append. -/
theorem deletes_only (m j : Nat) : Safe m (replicate j true) := by
  induction j with
  | zero => trivial
  | succ j ih => exact ih

/-- Deletes behind a string count for every append in it. -/
theorem deletes_right (h : Safe m p) (j : Nat) : Safe (m + j) (p ++ replicate j true) := by
  induction p with
  | nil => exact deletes_only (m + j) j
  | cons b p ih =>
    cases b
    · have h1 : m ≤ deletes p := h.1
      have e : deletes (p ++ replicate j true) = deletes p + j := by
        rw [deletes_append, deletes_replicate]
      exact ⟨show m + j ≤ deletes (p ++ replicate j true) by omega, ih h.2⟩
    · exact ih h

end Safe

/-- A run that appends, in front of a chunk, with three deletes after each
    append: the chunk reads at least two bits. -/
theorem safe_suffix {p u v : List Bool} {k : Nat} (h : Chunk p u v) (hs : Safe 3 (cmds k ++ p))
    (hk : 0 < k) : 2 ≤ u.length := by
  have := hs.room hk
  rw [deletes_chunk h] at this
  omega

/-! ## Chunks -/

/-- The machine's run through a chunk in which every append has three
    deletes after it: the commands `p` go to the back of the string, the bits
    `u` leave the queue, and `v` is added behind what was there. -/
theorem process {p u v : List Bool} {d : Nat} {c : Config 4 5} (h : Chunk p u v)
    (hs : Safe 3 p) (r xs : List Bool) (hp : (p ++ r).length = 2 ^ d)
    (ht : Ready d (p ++ r) (u ++ xs) c) :
    ∃ c', Ready d (r ++ p) (xs ++ v) c' ∧ Reaches machine c c' ∧ (u ≠ [] → ReachesP c c') := by
  induction h generalizing r xs c with
  | nil =>
    simp only [List.append_nil]
    exact ⟨c, ht, Reaches.refl _ _, fun hn => absurd rfl hn⟩
  | @cons p u v k b h ih =>
    rw [List.append_assoc, List.cons_append] at ht
    rw [List.append_assoc] at hp
    obtain ⟨y, hy, hr⟩ := single_run hp ht (fun hk => by
      have := safe_suffix h hs hk
      rw [List.length_append]
      omega)
    rw [List.append_assoc, List.append_assoc] at hy
    have hl : (p ++ (r ++ cmds k)).length = 2 ^ d := by
      simp only [List.length_append] at hp ⊢
      omega
    obtain ⟨z, hz, he, _⟩ := ih hs.of_run _ _ hl hy
    rw [List.append_assoc, List.append_assoc] at hz
    have hh := hr.trans_reaches he
    exact ⟨z, hz, hh.reaches, fun _ => hh⟩

/-- The empty queue: the delete at the front of the string halts the
    machine. -/
theorem finish {d : Nat} {p : List Bool} {c : Config 4 5} (hp : p.length = 2 ^ d)
    (h : Ready d p [] c) : Halts machine c := by
  obtain ⟨u, g, a, w, rfl, hw, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := stream_nil hw
  have hl : (true :: u).length = 2 ^ d := by simpa using hp
  exact (next_command hl (can_read hl) (line g false [])).reaches.halts_of (empty_pop g _)

end M4N5

end Utmost
