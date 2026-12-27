import Universality.M14N2.Blocks

/-!
# The (14, 2) machine simulates the word queue

`UTMs/Binary14/Interpreter.lean` of `haskallcurry/UTMs`, and the witness
`Utmost/WordQueue.lean` asks for.

A program of price `2 ^ z` is written with blocks of `half z = 2 ^ (z + 1)`
pairs, so every site fits in a block with room for the delete that tests for
an empty queue, and the program is `2 ^ (2 z + 2)` commands: the register has
`2 ^ depth z` cells (`program_size`).

`layout z t g p xs` is the machine between two steps of the word queue, in
`L` on the delimiter: `t` counts the visits to the program so far and `g` the
cells the gap has grown by, and neither matters. One step of the word queue
is one site's worth of runs (`layout_step`), and an empty queue meets the
delete a site begins with (`layout_stop`). `simulate` is the two as an
`Opt.Simulates`, and `halts_iff` is the halting equivalence on the start tape
`encodeTape p w`, where the exponent is read off the price. The file ends
with runs of the machine checked in the kernel (`Example`).
-/

namespace Utmost

namespace M14N2

open WordQueue (Word Program emit price price_cons price_nil price_append price_ne_nil)

/-- The number of pairs in a block, for a program of price `2 ^ z`. -/
def half (z : Nat) : Nat := 2 ^ (z + 1)

/-- The register for a program of price `2 ^ z` has `2 ^ depth z` cells. -/
def depth (z : Nat) : Nat := z + (z + 2)

theorem half_gt (z : Nat) : 2 ^ z < half z := by
  rw [half, Nat.pow_succ]
  have := Nat.two_pow_pos z
  omega

theorem program_size {z : Nat} {p : Program} (hp : price p = 2 ^ z) :
    (commands (half z) p).length = 2 ^ depth z := by
  have h1 : (2 : Nat) ^ (z + 2) = 2 ^ (z + 1) * 2 := Nat.pow_succ 2 (z + 1)
  have h2 : half z + half z = 2 ^ (z + 2) := by
    rw [half]
    omega
  rw [commands_length p (hp ▸ half_gt z), hp, h2, depth, Nat.pow_add 2 z (z + 2)]

/-- The machine between two steps of the word queue: in `L` on the
    delimiter, after `t` visits to the program and with a gap of `g + 2`
    ones. -/
def layout (z t g : Nat) (p : Program) (xs : Word) : Config 14 2 :=
  running (depth z) t g (commands (half z) p) (data (half z) xs)

/-- The start: no visit yet, a gap of two ones. -/
def init (z : Nat) (p : Program) (xs : Word) : Config 14 2 := layout z 0 0 p xs

/-- A configuration of the word queue and one of the machine that holds
    it. -/
def Represents (z : Nat) (c : WordQueue.Cfg) (s : Config 14 2) : Prop :=
  price c.program = 2 ^ z ∧ ∃ t g, s = layout z t g c.program c.data

theorem site_fits {z : Nat} {w : Word} {ps : Program} (hp : price (w :: ps) = 2 ^ z) :
    w.length < half z := by
  rw [price_cons] at hp
  have := half_gt z
  omega

/-- One step of the word queue: the runs of the site `w` read the block of
    `b` and add the blocks of `emit b w`. -/
theorem layout_step {z : Nat} {w : Word} {ps : Program} (hp : price (w :: ps) = 2 ^ z)
    (b : Bool) (xs : Word) (t g : Nat) :
    ReachesP (layout z t g (w :: ps) (b :: xs))
      (layout z (t + (site (half z) w).length) (g + (block (half z) b).length) (ps ++ [w])
        (xs ++ emit b w)) := by
  have hb : block (half z) b ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp only [block, pair, length_copies, List.length_cons, List.length_nil, half] at hl
    have := Nat.two_pow_pos (z + 1)
    omega
  have h := (site_chunk b w (Nat.le_of_lt (site_fits hp))).run (commands (half z) ps)
    (data (half z) xs) (program_size hp) (valid_data _ (b :: xs)) t g hb
  have e : commands (half z) (ps ++ [w]) = commands (half z) ps ++ site (half z) w := by
    rw [commands_append, commands_cons]
    exact congrArg _ (List.append_nil _)
  rw [layout, layout, e, data_append]
  exact h

/-- The empty queue: the delete the site begins with halts the machine. -/
theorem layout_stop {z : Nat} {w : Word} {ps : Program} (hp : price (w :: ps) = 2 ^ z)
    (t g : Nat) : Halts machine (layout z t g (w :: ps) []) := by
  obtain ⟨u, hu⟩ := first_pop (site_fits hp)
  have h := program_size hp
  rw [commands_cons, hu, List.cons_append] at h
  show Halts machine (running (depth z) t g (commands (half z) (w :: ps)) [])
  rw [commands_cons, hu, List.cons_append]
  exact end_run h t g

/-- The machine simulates the word queue on programs of price `2 ^ z`. -/
theorem simulate (z : Nat) : Opt.Simulates WordQueue.tick machine.ostep (Represents z) where
  step := by
    rintro ⟨p, xs⟩ _ s ⟨hp, t, g, rfl⟩ hs
    change price p = 2 ^ z at hp
    obtain ⟨w, ps, rfl⟩ := List.exists_cons_of_ne_nil (price_ne_nil hp)
    cases xs with
    | nil => cases hs
    | cons b xs =>
      cases hs
      refine ⟨_, ⟨?_, t + (site (half z) w).length, g + (block (half z) b).length, rfl⟩, ?_⟩
      · show price (ps ++ [w]) = 2 ^ z
        rw [price_cons] at hp
        rw [price_append, price_cons, price_nil]
        omega
      · exact (layout_step hp b xs t g).ostep rfl
  stop := by
    rintro ⟨p, xs⟩ _ ⟨hp, t, g, rfl⟩ hs
    change price p = 2 ^ z at hp
    obtain ⟨w, ps, rfl⟩ := List.exists_cons_of_ne_nil (price_ne_nil hp)
    cases xs with
    | cons b xs => cases hs
    | nil => exact (halts_ostep_iff machine _).mpr (layout_stop hp t g)

/-- For a program of price `2 ^ z`, the machine halts from the start exactly
    when the word queue does. -/
theorem interpreter_correct {z : Nat} {p : Program} (hp : price p = 2 ^ z) (xs : Word) :
    Halts machine (init z p xs) ↔ WordQueue.Halts p xs :=
  (halts_ostep_iff machine _).symm.trans ((simulate z).halts_iff ⟨hp, 0, 0, rfl⟩)

/-! ## The tape -/

/-- The tape of the start for a program of price `2 ^ z`: the register of
    its commands as pairs, with one blank written out to its left; the
    delimiter, under the head; two ones, the marker, the blocks of the data,
    and one blank written out. -/
def startTape (z : Nat) (p : Program) (w : Word) : Tape 2 :=
  Tape.atL ((store (depth z) 0 (commands (half z) p)).map cb)
    ((queue 2 (data (half z) w)).map cb)

theorem init_eq (z : Nat) (p : Program) (w : Word) :
    init z p w = .running qL (startTape z p w) :=
  rfl

/-- The tape for a program and data, with the exponent recovered from the
    price. -/
def encodeTape (p : Program) (w : Word) : Tape 2 := startTape (price p).log2 p w

/-- `Nat.log2_two_pow` of core, without `Classical.choice`. -/
theorem log2_two_pow (z : Nat) : (2 ^ z).log2 = z := by
  refine (Nat.log2_eq_iff (Nat.ne_of_gt (Nat.two_pow_pos z))).mpr ⟨Nat.le_refl _, ?_⟩
  have := Nat.two_pow_pos z
  rw [Nat.pow_succ]
  omega

/-- **The (14, 2) machine simulates the word queue.** From state `L`, on the
    tape of a program whose price is a power of two and of the data, it halts
    exactly when the program empties the data. -/
theorem halts_iff (p : Program) (w : Word) (hz : ∃ z, price p = 2 ^ z) :
    HaltsFrom machine qL (encodeTape p w) ↔ WordQueue.Halts p w := by
  obtain ⟨z, hz⟩ := hz
  have hlog : (price p).log2 = z := by rw [hz, log2_two_pow]
  have h := interpreter_correct hz w
  rw [init_eq] at h
  rw [encodeTape, hlog]
  exact h

/-- The machine with 14 states and 2 symbols simulates the word queue on
    programs whose price is a power of two, from state `L`. -/
def wordWitness : WordQueueWitness machine where
  startState := qL
  encodeTape := encodeTape
  correct := halts_iff

/-! ## Runs

Kernel-checked. A step count includes the halting step, so it is one more
than the count of defined transitions that the source's README gives (429
and 640 for the first two).

The first two are tapes of the bit queue, the layer `Runs.lean` is about, and
start on the leftmost cell as the source's do; the proof starts on the
delimiter, sixteen steps and eight steps earlier. The rest go through
`encodeTape`, the tape of the word queue. -/

namespace Example

open M2N14 (enc)

/-! ### The bit queue -/

/-- The source's small example, `1010111010101011 0 11 0 1 0`. -/
def tapeA : Tape 2 :=
  Tape.ofList [1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0]

/-- Its cells: the register of the runs `1 1 0 0 0 0`, the eight commands
    `ADADDDDD`, as pairs; the delimiter; a gap of two ones, the marker, the
    queue `1` and a blank. -/
example : (pairs (enc 3 ([1, 1, 0, 0, 0, 0].flatMap cmds)) ++ false :: queue 2 [true]).map cb =
    [1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0] := by
  decide

/-- From `L` on the leftmost cell the machine halts after exactly 430
    steps. -/
example : (run machine 429 (.running qL tapeA)).isHalted = false ∧
    (run machine 430 (.running qL tapeA)).isHalted = true := by
  decide +kernel

/-- The same tape from the delimiter, as `running` has it: 446 steps. -/
example :
    (run machine 445 (running 3 0 0 ([1, 1, 0, 0, 0, 0].flatMap cmds) [true])).isHalted = false ∧
    (run machine 446 (running 3 0 0 ([1, 1, 0, 0, 0, 0].flatMap cmds) [true])).isHalted = true := by
  decide +kernel

/-- `11101011 0 11 0 011`. -/
def tapeB : Tape 2 := Tape.ofList [1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1]

/-- Its cells: the register of the runs `1 0 0`, the four commands `ADDD`,
    as pairs; the delimiter; a gap of two ones, the marker and the queue
    `011`, here with the blank after it written out. -/
example : (pairs (enc 2 ([1, 0, 0].flatMap cmds)) ++ false :: queue 2 [false, true, true]).map cb =
    [1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1] ++ [0] := by
  decide

/-- From `L` on the leftmost cell the machine halts after exactly 641
    steps. -/
example : (run machine 640 (.running qL tapeB)).isHalted = false ∧
    (run machine 641 (.running qL tapeB)).isHalted = true := by
  decide +kernel

/-- The same tape from the delimiter: 649 steps. -/
example :
    (run machine 648 (running 2 0 0 ([1, 0, 0].flatMap cmds) [false, true, true])).isHalted
      = false ∧
    (run machine 649 (running 2 0 0 ([1, 0, 0].flatMap cmds) [false, true, true])).isHalted
      = true := by
  decide +kernel

/-! ### The word queue -/

/-- The tape of the smallest program, one empty site, on the data `1`: price
    `1`, so blocks of two pairs and four commands, all deletes. Left of the
    head, nearest cell first, the register `0 0 0 1` as pairs and a blank;
    under the head the delimiter; right of it the gap, the marker, the block
    `0 1 0 1` of the `1`, and a blank. -/
example : ((encodeTape [[]] [true]).left.map (·.val), (encodeTape [[]] [true]).head.val,
    (encodeTape [[]] [true]).right.map (·.val)) =
    ([1, 1, 0, 1, 0, 1, 0, 1, 0], 0, [1, 1, 0, 0, 1, 0, 1, 0]) := by
  decide +kernel

/-- No data: the first delete finds nothing, and the machine halts after
    exactly 28 steps. -/
example : (run machine 27 (.running qL (encodeTape [[]] []))).isHalted = false ∧
    (run machine 28 (.running qL (encodeTape [[]] []))).isHalted = true := by
  decide +kernel

/-- The data `1`: the word queue empties it in one step, and the machine
    halts after exactly 208 steps. -/
example : Opt.runFor WordQueue.tick 1 ⟨[[]], [true]⟩ = some ⟨[[]], []⟩ ∧
    (run machine 207 (.running qL (encodeTape [[]] [true]))).isHalted = false ∧
    (run machine 208 (.running qL (encodeTape [[]] [true]))).isHalted = true := by
  decide +kernel

/-- Two empty sites, price two, on the data `10`: two steps of the word
    queue, and 2132 of the machine. -/
example : Opt.runFor WordQueue.tick 2 ⟨[[], []], [true, false]⟩ = some ⟨[[], []], []⟩ ∧
    (run machine 2131 (.running qL (encodeTape [[], []] [true, false]))).isHalted = false ∧
    (run machine 2132 (.running qL (encodeTape [[], []] [true, false]))).isHalted = true := by
  decide +kernel

/-- Through the witness, a site that appends: the program `[0], [], []`, of
    price four, on the data `1`. The site `0` reads the `1` and appends a `0`,
    the next site removes it, and the third finds the queue empty. The
    machine halts after exactly 19852 steps. -/
example : WordQueue.price [[false], [], []] = 2 ^ 2 ∧
    Opt.runFor WordQueue.tick 1 ⟨[[false], [], []], [true]⟩ =
      some ⟨[[], [], [false]], [false]⟩ ∧
    Opt.runFor WordQueue.tick 2 ⟨[[false], [], []], [true]⟩ = some ⟨[[], [false], []], []⟩ ∧
    (run machine 19851 (.running wordWitness.startState
      (wordWitness.encodeTape [[false], [], []] [true]))).isHalted = false ∧
    (run machine 19852 (.running wordWitness.startState
      (wordWitness.encodeTape [[false], [], []] [true]))).isHalted = true := by
  decide +kernel

end Example

end M14N2

end Utmost
