# Lean proof of the (8, 3) Grill Tag machine: working notes

Started 2026-12-25. Target: `Utmost.M8N3.spacedWitness : SpacedGrillWitness machine`
in `lean/Universality/M8N3.lean` and `lean/Universality/M8N3/*.lean`, on the template of `M3N8`.

## Log

- Started; reading the `M3N8` template and the register lemmas.

Spec: `0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_---1RD2LH_2LH0RG0RH_2LH1RG2RG_0LA1LH2LH`

Build: `cd lean && lake build Universality.M8N3` (own target only).

## 1. Design of the proof (by hand, before any Lean)

Symbols `BL = 0`, `T0 = 1` (tape zero), `T1 = 2` (tape one). States
`qL0 qL1 qR0 qR1 qE0 qE1 qA qW` = `0..7`. `cB` codes a register bit
(`false -> T0`, `true -> T1`), `cq` a queue bit inverted (`true -> T0`,
`false -> T1`).

**Start: the direct one**, head on the last register cell, state `A`. Then
the start tape is a rest tape with `g = 0` and `sim_init` is `rfl`.

**Rest tape** as a zipper, head on the first cell of the left list:

    restTape n str g u = Tape.atL (T0^g ++ (enc n str).map cB ++ [BL]) (BL :: u.map cq)

The left list is nearest cell first, so the register lies on it in exactly
the order `M2N14.enc` has it, and a leftward sweep is `pxorAux` on that
list: `M2N14.enc_step` applies as it stands (no mirrored lemma needed, only
a mirrored `reg_pass` on the machine side). Garbage zeros come first on the
left list and `L0` passes them unchanged.

**Command string**: run `n` is `false^n ++ [true]` (`blk`), `cmds` their
concatenation; length = `weight`. `size`, `weight_eq_two_pow_size`,
`ne_nil_of_weight` are reused from `M3N8/Skip.lean`.

**No second form of the relation is needed at the level of blocks.** With
`T = Q ++ [false]` at rest before a run's commands:

- `Q = false :: Q'`: `n` commands `false` do nothing, `true` moves on:
  `g + 1`, `T' = Q' ++ [false]`.
- `Q = true :: Q'`: `n` commands `false` append `pairs n = (1 0)^n`, `true`
  moves on and appends `false`: `T' = Q' ++ [false] ++ pairs n ++ [false]
  = (Q' ++ grill n) ++ [false]`.
- `Q = []`: `T = [false]`; the zeros do nothing and the `true` finds no next
  cell: halt after six more steps (`trip_1_halt`).

So `Sim runs a c := ∃ g, c = Rest (size runs) (cmds (rot^p runs)) g (a.word ++ [false])`.
The mid-run state (`j` pairs written) lives inside `zeros_open` only.

**Trips are generic in the left list `L`** (they never look left of the
separator): from `R_a` on the separator, `atR L (BL :: T)`, to `L0` at
`atL L (BL :: T')` or `atL (T0 :: L) (BL :: T')`.

## 2. Progress log

- `lean/Universality/M8N3/Program.lean` builds: `blk`, `cmds`, `cmds_rot`,
  `length_cmds`, `length_cmds_iter_rot`, `rot_split`, `string_split`,
  `pairs`, `grill_eq`, `append_singleton_eq_cons`.
- Step counts from `universality/scripts/grill/lean-8x3/examples.py` (own
  simulator; register by the `enc` recursion on the left list, checked
  against XOR sweeps): `[0]`/`[]` 9, `[0]`/`0` 18, `[0]`/`1` 31, `[0]`/`10`
  46, `[0,2]`/`100` 157, `[1,0,0]`/`1000` 273, `[1,0,0]`/`110` 281 (halting
  step included). To be reproduced by `decide +kernel`.
- `lean/Universality/M8N3/Machine.lean` builds, no warning: emitted
  `machine`, symbols and states, `reg_pass` (leftward), `ask` (rest ->
  `R_a` on the separator, register rotated, `ReachesP`), the trips
  `trip_0_closed`, `trip_0_open`, `trip_1_closed`, `trip_1_open`,
  `trip_1_halt` (`⟨6, rfl⟩`), `restTape`/`Rest`, the commands `cmd_0_closed`,
  `cmd_0_open`, `cmd_1_closed`, `cmd_1_open`, `cmd_1_halt`, `zeros_closed`,
  `zeros_open` (appends `pairs k`), and `block_closed`, `block_open`,
  `block_halt`. One error on the way (`ReachesP.of_reaches_step`, a `rw`
  direction). A step right off the right end of the tape is
  `Reaches.atR_right` at `atR L []`, which is `atR L [BL]` by `rfl`
  (`nil_right`).
- Next: `lean/Universality/M8N3.lean`: `encodeTape`, `Sim`, `sim_init`,
  `sim_step`, `sim_halt`, `halts_iff`, witnesses, `decide +kernel` examples.
- `lean/Universality/M8N3.lean` builds, first try: `encodeTape`, `Sim`,
  `sim_init`, `sim_step`, `sim_halt`, `halts_iff`, `spacedWitness`,
  `uniformWitness`, `witness`, six examples.
- No dead end and no lemma that resisted. What made it short: the left list
  of the zipper is nearest cell first, so the mirrored register needs no
  mirrored `enc_step`; the trips are stated for any left list; and one
  Grill Tag step is one block, so the relation has a single form.

## 3. State at the end — 2026-12-25

Everything is proved; no `sorry`, `admit`, `native_decide`, `noncomputable`
or axiom. Not committed; `lean/Universality.lean` does not import the
module (the coordinator's step), `README.md` and `docs/STATUS.md` untouched.

    cd lean && lake build Universality.M8N3
    ✔ [9/9] Built Universality.M8N3.Program
    ✔ [11/11] Built Universality.M8N3.Machine
    ✔ [27/27] Built Universality.M8N3
    Build completed successfully (27 jobs).

Each of the three files also compiles alone with `lake env lean <file>` and
prints nothing (no warning).

    #print axioms Utmost.M8N3.witness          -- [propext, Quot.sound]
    #print axioms Utmost.M8N3.uniformWitness   -- [propext, Quot.sound]
    #print axioms Utmost.M8N3.spacedWitness    -- [propext, Quot.sound]
    #print axioms Utmost.M8N3.halts_iff        -- [propext, Quot.sound]
    #print axioms Utmost.M8N3.machine          -- [propext, Quot.sound]
    #print axioms Utmost.M8N3.encodeTape       -- [propext]

`encodeTape` is computable (`#eval` of the tape of `[1, 0, 0]` on `1000`
gives left `[1, 1, 2, 0]`, head `2`, right `[0, 1, 2, 2, 2, 2]`). A wrong
step count is refused by `decide +kernel` (checked with 8 for 9).

### The statement

    theorem halts_iff (runs : List Nat) (w : List Bool)
        (he : ∃ e, GrillTag.weight runs = 2 ^ e) :
        HaltsFrom machine qL0 (encodeTape runs w) ↔ GrillTag.Halts runs w

    def spacedWitness : SpacedGrillWitness machine
      startState := qL0                                  -- state A, index 0
      encodeTape runs w :=
        Tape.atL ((enc (size runs) (cmds runs)).map cB ++ [BL])
                 (BL :: (w ++ [false]).map cq)
      correct runs w he _ := halts_iff runs w he         -- `spaced w` unused

    def uniformWitness : UniformUTMWitness machine := spacedWitness.toUniform
    def witness : StandardUTMWitness machine := uniformWitness.toStandard

`size runs = M2N14.lgUp (weight runs)` (from `M3N8/Skip.lean`), `cmds runs`
= `false^n ++ [true]` for each run `n`, `cB`: `false -> 1`, `true -> 2`,
`cq`: `true -> 1`, `false -> 2`. The head is on the last register cell.

### Examples the kernel evaluates (`decide +kernel`; halting step included)

- `[0]` on the empty word: 9 steps (not halted at 8).
- `[0]` on `10`: Grill Tag empties it at step 3; 46 steps.
- `[0]` on `1` (not spaced): empties at step 2; 31 steps.
- `[0, 2]` on `100`: empties at step 4; 157 steps.
- `[1, 0, 0]` on `1000`, through `spacedWitness`: empties at step 8; 273.
- Two tape literals by `decide`.

Numbers from `universality/scripts/grill/lean-8x3/examples.py`; its encoder
gives the same tape as `recut-few/test.py`'s `encode` on 205 systems, with
the same step counts from the two interpreters.

### Files

- `lean/Universality/M8N3/Program.lean` (132 lines): pure part.
- `lean/Universality/M8N3/Machine.lean` (488 lines): machine, register,
  trips, commands, blocks.
- `lean/Universality/M8N3.lean` (253 lines): tape, `Sim`, `halts_iff`,
  witnesses, examples.
- `universality/scripts/grill/lean-8x3/examples.py`: numbers for the examples.

### Reused, left out

- Reused as they stand: from `Universality/M2N14/Register.lean`, `enc`,
  `pxorAux`, `outAux`, `enc_step`, `rot`, `iter_rot_succ`,
  `length_iter_rot`, `headD_iter_rot`; from `Universality/M3N8/Skip.lean`,
  `size`, `weight_eq_two_pow_size`, `ne_nil_of_weight`. So the module
  imports `Universality.M3N8.Skip` (not the three-state machine).
  `rot_split` and `string_split` are proved again in `Program.lean`, since
  the ones of `M3N8.lean` are for its own `cmds` and sit above its machine.
- The start is the direct one (head on the last register cell). The other
  start (head on the far-left blank, one more Grill Tag 0 in front, string
  rotated by one) was not needed.
- The entry `(E0, _)` is the only halt and the only one taken
  (`trip_1_halt`); the catch-all `| _, _ => .halt` of the emitted literal
  is unreachable (all 24 entries are listed).
- `encodeTape` on a program whose weight is not a power of two is a
  well-formed tape about which nothing is claimed.
