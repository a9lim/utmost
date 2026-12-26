# Lean proof of the `(3, 8)` machine `G38`: the machine's half

Started 2026-12-25. Target:

    Utmost.M3N8.machine : TM 3 8
    Utmost.M3N8.spacedWitness : SpacedGrillWitness machine      -- startState = 0

in `lean/Universality/M3N8.lean` (+ `lean/Universality/M3N8/`). The bridge
side (compiled programs have weight `2 ^ e`, compiled words are spaced) is
another lane's. Machine and tests: `recut-3-states.md` sections 4 to 6.

Spec: `0RB1LA2LA5LA6LA3LA4LA---_7LA1RB2RC5RB6RB5LA4RB6RB_---2RC1RB5RC6RC5RA3RC5RB`

Build: `cd lean && lake build Universality.M3N8` (own target only).

## Log

- (start) Read `GrillTagSpaced.lean`, `GrillTag.lean`, `recut-3-states.md`,
  `g38.py`, `indep.py`, and the whole of `M2N14*.lean`. Nothing written yet.

## Plan (first cut, before any Lean)

1. `M3N8/Machine.lean`: emitted `machine`, symbols, `encodeTape`, pinned
   step counts by `decide +kernel`.
2. Register: reuse `M2N14.enc`, `pxorAux`, `outAux`, `enc_step` (stated with
   no machine in them). Tape left of the word: blank, then the register
   cells. One round trip from state `L` on the blank: register becomes its
   prefix XOR, head leaves right in state `R_c`, `c` = last cell = the
   command.
3. Four macro steps (c, gate), as `Reaches`.
4. Abstract layer: "skip tag" on (gate, queue, command string), then against
   `GrillTag.step` on spaced words via `mu`.
5. `halts_iff_of_simulation` as in `M2N14.lean`.

## 1. Encoder pinned

Files: `lean/Universality/M3N8/Skip.lean` (pure: `blk`, `cmds`, `size`,
`mu`), `M3N8/Machine.lean` (emitted `machine`, symbol names, `restTape`),
`M3N8.lean` (`encodeTape`, examples). Builds.

- `blk n = true :: replicate n false`, `cmds runs = flatten (map blk runs)`.
  This is `commands` of `g38.py` (the run strings `0^n 1` rotated right by
  one), so `|cmds runs| = weight runs`, and after a block the string is the
  one for `rot runs` with no boundary bookkeeping.
- `size runs = M2N14.lgUp (weight runs)`; register `M2N14.enc (size runs)
  (cmds runs)`. Total on every program (junk when the weight is not `2^e`).
- `encodeTape runs w = restTape (size runs) (cmds runs) 0 false (mu w ++ [false])`,
  `restTape n str g G u = atR [] (_ :: enc n str ++ s^g ++ gate G :: u ++ [W])`.
  Direct encoding as in `indep.py`; no Grill Tag steps in the encoder (the
  `prepare` of `g38.py` is not needed: the hypothesis is `spaced w`).
- Step counts from `universality/scripts/grill/lean-3x8/examples.py`
  (self-contained simulator, register by the `enc` recursion and checked
  against prefix-XOR sweeps), reproduced by `decide +kernel`:
  `[0]`/`[]` 11, `[0]`/`10` 43, `[0,2]`/`100` 147, `[1,0,0]`/`1000` 248
  (halting step included). Tape literals of two cases also match.

## 2. Design of the proof (by hand)

Rest configuration `Rest n str g G u` = state `L` on `restTape …`.

**Register.** `reg_pass`: `R_c` at `atR L (r.map cB ++ R)` reaches
`R_(outAux c r)` at `atR ((pxorAux c r).map cB).reverse ++ L) R` (induction
on `r`; one table entry per `(c, b)`). With `enc_step` at carry `false`:
from rest with string `a :: s`, the head leaves the register in `R_a` and
the register holds `s ++ [a]`. The way home is one `sweepL` in state `L`
over everything (all six of `0 1 s t S T` loop left in `L`), which leaves
register bits alone, lowers upper case and raises lower case.

**Four commands** (each `Rest → Rest`, positive number of steps since the
first step off the blank is explicit):

- `cmd_0S`: `(false :: s, g, S, u) → (s ++ [false], g, S, u)`
- `cmd_0T`: `(false :: s, g, T, u) → (s ++ [false], g, T, u ++ [true])`
- `cmd_1T`: `(true :: s, g, T, u) → (s ++ [true], g, S, u ++ [false])`
- `cmd_1S`: `(true :: s, g, S, b :: u) → (s ++ [true], g + 1, b, u)`;
  `(true :: s, g, S, [])` halts.

**Blocks** (`blk m = true :: false^m` read off the front of the string and
put at its back):

- gate `S`, queue `false :: u` → gate `S`, queue `u`, `g + 1`
- gate `S`, queue `true :: u` → gate `T`, queue `u ++ true^m`, `g + 1`
- gate `T`, queue `u` → gate `S`, queue `u ++ [false]`

**Against Grill Tag.** One relation for both kinds of moment, so that every
Grill Tag step is one block and `halts_iff_of_simulation` applies as is:

    Rel Q S u  :=  u = mu Q ++ [false]
    Rel Q T u  :=  ∃ Q1, Q = false :: Q1 ∧ u = mu Q1
    Sim a c    :=  spaced a.word ∧ Rel a.word G u ∧ c = Rest e (cmds (rot^p runs)) g G u

- `S`, `Q = false :: Q'`: block → `S`, `mu Q' ++ [false]`. ✓
- `S`, `Q = true :: false :: Q'` (spaced): block of run `m = runAt runs p` →
  `T`, `mu Q' ++ [false] ++ true^m = mu (Q' ++ grill m)`; Grill Tag's word is
  `false :: (Q' ++ grill m)`. ✓ (needs `mu (grill m) = false :: true^m` and
  `mu (a ++ b) = mu a ++ mu b` for spaced `a`)
- `T`, `Q = false :: Q1`: block (any run) → `S`, `mu Q1 ++ [false]`. ✓ This
  is the step the machine "skips": it costs it a whole idle block.
- `Q = []`: gate is `S`, `u = [false]`: block dequeues it, the next string
  starts with `true` again and `cmd_1S` on the empty queue halts.

## 3. Progress log

- **`Skip.lean` done** (pure half; builds, no warnings). `cmds_append`,
  `cmds_rot` (`cmds (rot (n :: runs)) = cmds runs ++ blk n`), `length_cmds`
  (`= weight`), `length_cmds_iter_rot`, `cmds_eq_cons` (a non-empty program's
  string starts with `true`); `lgAux_le` (minimality of `M2N14.lgUp`, which
  that file did not need) and `weight_eq_two_pow_size`
  (`(∃ e, weight = 2^e) → weight = 2 ^ size`), `ne_nil_of_weight`;
  `spaced_append`, `mu_append` (both for a spaced left factor),
  `spaced_true_cons`, `mu_grill` (`= false :: true^m`), `spaced_grill`.
- **`Machine.lean`, first half done** (builds, no warnings, first try):
  `reg_pass`, `ask` (register visit from rest, as `ReachesP` = reached in at
  least one step: the step off the blank is explicit, so no `idle_ne`-style
  inequality of configurations is needed), `home`, the trips `trip_0S`,
  `trip_0T`, `trip_1T`, `trip_1S`, `trip_1S_halt`, and the commands `cmd_0S`,
  `cmd_0T`, `cmd_1T`, `cmd_1S`, `cmd_1S_halt` between `Rest` configurations.
  The garbage is `replicate g Sl` (consumed cells are always `s`: a gate is
  `S` when it is dequeued past). Next: runs of `false`, blocks, assembly.
- **`Machine.lean`, second half done**: `zeros_S`, `zeros_T` (a run of `false`
  at a closed / open gate), `block_S0`, `block_S1`, `block_T`. First try.
- **Assembly done** (`M3N8.lean`): `encodeTape`, `Rel`, `Sim`, `sim_init`,
  `rot_split`, `string_split`, `sim_step`, `sim_halt`, `halts_iff`,
  `spacedWitness`, examples. One error on the way: `List.noConfusion hQ` on
  `{ word := [], ptr := p }.word = false :: Q1` (universe of the motive not
  inferred); restated as `([] : List Bool) = false :: Q1` and closed by
  `cases`. Added `cmds_append_blk_eq_cons` to `Skip.lean` for the halt (the
  string after the last block starts with `true` again).
- No dead end and no lemma that resisted. The two-relation form of section 2
  (`Rel`, closed or open gate) is what made `halts_iff_of_simulation` apply
  unchanged: the step the machine "skips" is an ordinary step of the
  relation, from the open form to the closed one.

## 4. State at the end — 2026-12-25

Everything is proved; no `sorry`, `admit`, `native_decide` or axiom.

    cd lean && lake build Universality.M3N8
    ✔ [9/11] Built Universality.M3N8.Skip
    ✔ [10/11] Built Universality.M3N8.Machine
    ✔ [11/11] Built Universality.M3N8
    Build completed successfully (11 jobs).

Each of the three files also compiles alone with `lake env lean <file>` and
prints nothing (no warning).

    #print axioms Utmost.M3N8.spacedWitness   -- [propext, Quot.sound]
    #print axioms Utmost.M3N8.machine         -- [propext, Quot.sound]
    #print axioms Utmost.M3N8.encodeTape      -- [propext]

No `Classical.choice` anywhere. `encodeTape` is computable (`#eval` of the
tape of `[1, 0, 0]` on `1000` gives `[0, 2, 2, 1, 2, 5, 4, 3, 3, 3, 7]`).

### The statement

    def spacedWitness : SpacedGrillWitness machine
      startState := qL                                   -- state A, index 0
      encodeTape runs w :=
        Tape.atR [] (BL :: ((enc (size runs) (cmds runs)).map cB ++
          (Su :: ((mu w ++ [false]).map cl ++ [W]))))
      correct : ∀ runs w, (∃ e, GrillTag.weight runs = 2 ^ e) →
        GrillTag.spaced w = true →
        (HaltsFrom machine qL (encodeTape runs w) ↔ GrillTag.Halts runs w)

`size runs = M2N14.lgUp (weight runs)`, `cmds runs` = `true :: false^n` for
each run `n`, `mu w` = `w` with the `false` after each `true` dropped.

### Files

- `lean/Universality/M3N8/Skip.lean` (191 lines): pure part.
- `lean/Universality/M3N8/Machine.lean` (482 lines): machine, register,
  trips, commands, blocks.
- `lean/Universality/M3N8.lean` (287 lines): tape, `Sim`, `halts_iff`,
  `spacedWitness`, examples.
- `universality/scripts/grill/lean-3x8/examples.py`: numbers for the examples.

### Assumed, reused, left out

- Reused from `Universality/M2N14/Register.lean` as it stands: `enc`,
  `pxorAux`, `outAux`, `enc_step`, `rot`, `iter_rot_succ`,
  `length_iter_rot`, `headD_iter_rot`, `lgUp`, `lgAux`, `le_two_pow_lgUp`.
  So `Universality.M3N8` imports `Universality.M2N14.Register` (not the
  two-state machine). If that file is ever moved under `Utmost/`, only the
  import and the `open M2N14 (…)` lines change.
- Not done, on purpose: `lean/Universality.lean` does not import the module,
  no `UniformUTMWitness`/`StandardUTMWitness` is derived (that needs the
  bridge lane's facts about compiled programs and words), and `README.md`,
  `docs/STATUS.md` are untouched. Nothing is committed.
- The entry `(C, _)`, which the emitted table fills with `halt`, is never
  read: every step from a related configuration is explicit in the trips,
  and the only halt taken is `(A, W)` in `trip_1S_halt`.
- `encodeTape` on a program whose weight is not a power of two, or on a word
  that is not spaced, is a well-formed tape about which nothing is claimed.
