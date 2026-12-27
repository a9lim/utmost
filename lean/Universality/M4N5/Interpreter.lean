import Universality.M4N5.Blocks

/-!
# The (4, 5) machine simulates the word queue

The witness `Utmost/WordQueue.lean` asks for. The source goes on from its
blocks to a numerical readout of the halted tape, by a newer compiler than
the one this repository has carried over; here the blocks are joined to the
word queue as they are for the machine with 14 states and 2 symbols
(`Universality/M14N2/Interpreter.lean`).

A program of price `2 ^ z` is written with blocks of `half z = 2 ^ (z + 1)`
pairs (`Utmost/BitQueue.lean`), more than any site has letters, so every
site has an idle pair behind its letters, and the program is `2 ^ (2 z + 2)`
commands: the register is that of a string of `2 ^ depth z` commands
(`program_size`).

`Layout z p xs s` says that `s` is the machine between two steps of the word
queue, in `A` on the blank left of the register. One step of the word queue
is one site's worth of runs (`layout_step`), and on the empty queue the
delete at the front of the string halts the machine (`layout_stop`).
`simulate` is the two as an `Opt.Simulates`, and `halts_iff` is the halting
equivalence on the start tape `encodeTape p w`, where the exponent is read
off the price. The file ends with runs of the machine checked in the kernel
(`Example`).
-/

namespace Utmost

namespace M4N5

open Sym
open WordQueue (Word Program emit price price_cons price_nil price_append price_ne_nil)
open BitQueue (block data data_append pair half depth half_gt site_fits log2_two_pow)

theorem program_size {z : Nat} {p : Program} (hp : price p = 2 ^ z) :
    (commands (half z) p).length = 2 ^ depth z := by
  have h1 : (2 : Nat) ^ (z + 2) = 2 ^ (z + 1) * 2 := Nat.pow_succ 2 (z + 1)
  have h2 : half z + half z = 2 ^ (z + 2) := by
    rw [half]
    omega
  rw [commands_length p (hp ▸ half_gt z), hp, h2, depth, Nat.pow_add 2 z (z + 2)]

/-- The machine between two steps of the word queue: between two runs, with
    the runs of the program `p` and the blocks of the data `xs`. -/
def Layout (z : Nat) (p : Program) (xs : Word) (s : Config 4 5) : Prop :=
  Ready (depth z) (commands (half z) p) (data (half z) xs) s

/-- The command string on the tape at the start: the runs of the program
    with the last delete moved to the front. -/
def rotated (z : Nat) (p : Program) : List Bool := true :: (commands (half z) p).dropLast

/-- The start: a gap of one cell, a closed gate, and the data in digits. -/
def init (z : Nat) (p : Program) (xs : Word) : Config 4 5 :=
  rest (depth z) (rotated z p) 0 false (cells (half z) xs)

theorem layout_init {z : Nat} {p : Program} (hp : price p = 2 ^ z) (xs : Word) :
    Layout z p xs (init z p xs) := by
  obtain ⟨q, hq⟩ := commands_last (n := half z) (price_ne_nil hp) (hp ▸ half_gt z)
  refine ⟨q, 0, false, cells (half z) xs, hq, stream_cells _ xs, ?_⟩
  rw [init, rotated, hq, List.dropLast_concat]

/-- A configuration of the word queue and one of the machine that holds
    it. -/
def Represents (z : Nat) (c : WordQueue.Cfg) (s : Config 4 5) : Prop :=
  price c.program = 2 ^ z ∧ Layout z c.program c.data s

/-- One step of the word queue: the runs of the site `w` read the block of
    `b` and add the blocks of `emit b w`. -/
theorem layout_step {z : Nat} {w : Word} {ps : Program} (hp : price (w :: ps) = 2 ^ z)
    (b : Bool) (xs : Word) {s : Config 4 5} (h : Layout z (w :: ps) (b :: xs) s) :
    ∃ s', Layout z (ps ++ [w]) (xs ++ emit b w) s' ∧ ReachesP s s' := by
  have hb : block (half z) b ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp only [block, pair, length_copies, List.length_cons, List.length_nil, half] at hl
    have := Nat.two_pow_pos (z + 1)
    omega
  have hw := site_fits hp
  obtain ⟨s', hs', _, hr⟩ := process (site_chunk b w (Nat.le_of_lt hw)) (safe_site hw)
    (commands (half z) ps) (data (half z) xs) (program_size hp) h
  have e : commands (half z) (ps ++ [w]) = commands (half z) ps ++ site (half z) w := by
    rw [commands_append, commands_cons]
    exact congrArg _ (List.append_nil _)
  refine ⟨s', ?_, hr hb⟩
  rw [Layout, e, data_append]
  exact hs'

/-- The empty queue: the delete at the front of the string halts the
    machine. -/
theorem layout_stop {z : Nat} {p : Program} (hp : price p = 2 ^ z) {s : Config 4 5}
    (h : Layout z p [] s) : Halts machine s :=
  finish (program_size hp) h

/-- The machine simulates the word queue on programs of price `2 ^ z`. -/
theorem simulate (z : Nat) : Opt.Simulates WordQueue.tick machine.ostep (Represents z) where
  step := by
    rintro ⟨p, xs⟩ _ s ⟨hp, hl⟩ hs
    change price p = 2 ^ z at hp
    obtain ⟨w, ps, rfl⟩ := List.exists_cons_of_ne_nil (price_ne_nil hp)
    cases xs with
    | nil => cases hs
    | cons b xs =>
      cases hs
      obtain ⟨s', hl', hr⟩ := layout_step hp b xs hl
      refine ⟨s', ⟨?_, hl'⟩, ?_⟩
      · show price (ps ++ [w]) = 2 ^ z
        rw [price_cons] at hp
        rw [price_append, price_cons, price_nil]
        omega
      · obtain ⟨_, _, _, _, _, _, rfl⟩ := hl'
        exact hr.ostep rfl
  stop := by
    rintro ⟨p, xs⟩ _ ⟨hp, hl⟩ hs
    change price p = 2 ^ z at hp
    obtain ⟨w, ps, rfl⟩ := List.exists_cons_of_ne_nil (price_ne_nil hp)
    cases xs with
    | cons b xs => cases hs
    | nil => exact (halts_ostep_iff machine _).mpr (layout_stop hp hl)

/-- For a program of price `2 ^ z`, the machine halts from the start exactly
    when the word queue does. -/
theorem interpreter_correct {z : Nat} {p : Program} (hp : price p = 2 ^ z) (xs : Word) :
    Halts machine (init z p xs) ↔ WordQueue.Halts p xs :=
  (halts_ostep_iff machine _).symm.trans ((simulate z).halts_iff ⟨hp, layout_init hp xs⟩)

/-! ## The tape -/

/-- The tape of the start for a program of price `2 ^ z`: under the head a
    blank; right of it the register of the command string in high digits, a
    gap of one low zero, the closed gate, and the data in low digits. -/
def startTape (z : Nat) (p : Program) (w : Word) : Tape 5 :=
  Tape.atL []
    (((register (depth z) (rotated z p)).map high ++ line 0 false (cells (half z) w)).map cs)

theorem init_eq (z : Nat) (p : Program) (w : Word) :
    init z p w = .running qA (startTape z p w) :=
  rfl

/-- The tape for a program and data, with the exponent recovered from the
    price. -/
def encodeTape (p : Program) (w : Word) : Tape 5 := startTape (price p).log2 p w

/-- **The (4, 5) machine simulates the word queue.** From state `A`, on the
    tape of a program whose price is a power of two and of the data, it halts
    exactly when the program empties the data. -/
theorem halts_iff (p : Program) (w : Word) (hz : ∃ z, price p = 2 ^ z) :
    HaltsFrom machine qA (encodeTape p w) ↔ WordQueue.Halts p w := by
  obtain ⟨z, hz⟩ := hz
  have hlog : (price p).log2 = z := by rw [hz, log2_two_pow]
  have h := interpreter_correct hz w
  rw [init_eq] at h
  rw [encodeTape, hlog]
  exact h

/-- The machine with 4 states and 5 symbols simulates the word queue on
    programs whose price is a power of two, from state `A`. -/
def wordWitness : WordQueueWitness machine where
  startState := qA
  encodeTape := encodeTape
  correct := halts_iff

/-! ## Runs

Kernel-checked. A step count includes the halting step, so it is one more
than the count of defined transitions that the source gives (426 for the
first).

The first is a tape of the bit queue, the layer `Runs.lean` is about. The
rest go through `encodeTape`, the tape of the word queue. -/

namespace Example

open M2N14 (enc)
open BitQueue (cmds)

/-! ### The bit queue -/

/-- The source's example, `[0] 434 1 3 2222`, the head on the blank left of
    the word. -/
def tapeA : Tape 5 := Tape.atL [] [4, 3, 4, 1, 3, 2, 2, 2, 2]

/-- The runs `1 0 0` are the four commands append, delete, delete, delete,
    and with the last delete at the front they are the string `1 0 1 1`. Its
    register is `1 1 0 1`, of which the tape has `1 0 1`. -/
example : enc 2 [true, false, true, true] = [true, true, false, true] ∧
    register 2 [true, false, true, true] = [true, false, true] := by
  decide

/-- Its cells: that register in high digits, a gap of one, the closed gate,
    and four low ones, the queue `0 1 0 1 0 1 0 1`. -/
example : Ready 2 ([1, 0, 0].flatMap cmds) [false, true, false, true, false, true, false, true]
    (.running qA tapeA) :=
  ⟨[false, true, true], 0, false, [true, true, true, true], by decide, by decide, by decide⟩

/-- From `A` on the blank the machine halts after exactly 427 steps. -/
example : (run machine 426 (.running qA tapeA)).isHalted = false ∧
    (run machine 427 (.running qA tapeA)).isHalted = true := by
  decide +kernel

/-- The tape it halts on, `0 112 33333333333 0 [0]`: the register in low
    digits, eleven cells of gap and gate, a blank, and the head on the next
    blank. -/
example : run machine 427 (.running qA tapeA) =
    .halted ⟨[0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 0], 0, []⟩ := by
  decide +kernel

/-! ### The word queue -/

/-- The tape of the smallest program, one empty site, with no data: price
    `1`, so blocks of two pairs and four commands, all deletes. Their
    register is `0 0 0 1`, and nothing of it is on the tape, which is the gap
    and the gate: `[0] 1 3`. The delete finds no data, and the machine halts
    after exactly 5 steps. -/
example : ((encodeTape [[]] []).left.map (·.val), (encodeTape [[]] []).head.val,
    (encodeTape [[]] []).right.map (·.val)) = ([], 0, [1, 3]) ∧
    (run machine 4 (.running qA (encodeTape [[]] []))).isHalted = false ∧
    (run machine 5 (.running qA (encodeTape [[]] []))).isHalted = true := by
  decide +kernel

/-- The data `1`: its block `0 1 0 1` is two low ones, `[0] 1 3 2 2`. The
    word queue empties it in one step, and the machine halts after exactly 35
    steps. -/
example : ((encodeTape [[]] [true]).left.map (·.val), (encodeTape [[]] [true]).head.val,
    (encodeTape [[]] [true]).right.map (·.val)) = ([], 0, [1, 3, 2, 2]) ∧
    Opt.runFor WordQueue.tick 1 ⟨[[]], [true]⟩ = some ⟨[[]], []⟩ ∧
    (run machine 34 (.running qA (encodeTape [[]] [true]))).isHalted = false ∧
    (run machine 35 (.running qA (encodeTape [[]] [true]))).isHalted = true := by
  decide +kernel

/-- Two empty sites, price two, on the data `10`: two steps of the word
    queue, and 257 of the machine. -/
example : Opt.runFor WordQueue.tick 2 ⟨[[], []], [true, false]⟩ = some ⟨[[], []], []⟩ ∧
    (run machine 256 (.running qA (encodeTape [[], []] [true, false]))).isHalted = false ∧
    (run machine 257 (.running qA (encodeTape [[], []] [true, false]))).isHalted = true := by
  decide +kernel

/-- Through the witness, a site that appends at an open gate: the program
    `[0], [], []`, of price four, on the data `1`. The site `0` reads the `1`
    and appends a `0`, the next site removes it, and the third finds the
    queue empty. The machine halts after exactly 6077 steps. -/
example : WordQueue.price [[false], [], []] = 2 ^ 2 ∧
    Opt.runFor WordQueue.tick 1 ⟨[[false], [], []], [true]⟩ =
      some ⟨[[], [], [false]], [false]⟩ ∧
    Opt.runFor WordQueue.tick 2 ⟨[[false], [], []], [true]⟩ = some ⟨[[], [false], []], []⟩ ∧
    (run machine 6076 (.running wordWitness.startState
      (wordWitness.encodeTape [[false], [], []] [true]))).isHalted = false ∧
    (run machine 6077 (.running wordWitness.startState
      (wordWitness.encodeTape [[false], [], []] [true]))).isHalted = true := by
  decide +kernel

/-- And one that appends at a closed gate: the program `[1], [], []` on the
    data `1`. The site `1` reads the `1` and appends `1 1`, which the other
    two sites remove, and the first finds the queue empty. The machine halts
    after exactly 8205 steps. -/
example : Opt.runFor WordQueue.tick 1 ⟨[[true], [], []], [true]⟩ =
      some ⟨[[], [], [true]], [true, true]⟩ ∧
    Opt.runFor WordQueue.tick 3 ⟨[[true], [], []], [true]⟩ = some ⟨[[true], [], []], []⟩ ∧
    (run machine 8204 (.running wordWitness.startState
      (wordWitness.encodeTape [[true], [], []] [true]))).isHalted = false ∧
    (run machine 8205 (.running wordWitness.startState
      (wordWitness.encodeTape [[true], [], []] [true]))).isHalted = true := by
  decide +kernel

end Example

end M4N5

end Utmost
