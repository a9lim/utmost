# Lean port, bottom layer: the (14, 2) machine simulates the word queue

Notes of the lane that ports `UTMs/Binary14/{Machine,Program,Queue,Runs,Words,Interpreter}.lean`
of `haskallcurry/UTMs` (Lean 4.37 + Mathlib) into `lean/Universality/M14N2/`
(Lean 4.32.2, no Mathlib). Written as the work goes.

## Plan (2026-12-27)

Target: `Utmost.M14N2.wordWitness : WordQueueWitness machine`, start state `qL`.

Files, following their split:

| here | theirs | holds |
|---|---|---|
| `Machine.lean` | `Machine.lean` | the table, state names, `fwd`/`back`, one-step lemmas, `tm_step` |
| `Reader.lean` | `Program.lean` | `pairs`, the return sweep, the prefix-XOR sweep, `next_command` |
| `Queue.lean` | `Queue.lean` | `Valid`, `unit`, `scan_tail`, `push`, `pop`, `empty_pop` |
| `Runs.lean` | `Runs.lean` | `cmds`, `running`, `one_run`, `end_run`, `Chunk`, `Chunk.run` |
| `Blocks.lean` | `Words.lean` from `pair` on | `pair`, `block`, `data`, `site`, `commands`, their chunks and lengths |
| `Interpreter.lean` | `Interpreter.lean` | `Represents`, `simulate`, `encodeTape`, `halts_iff`, `wordWitness`, runs |

Later the same day the list-only definitions (`Valid`, `unit`, `cmds`,
`Chunk`, `pair`, `block`, `data`, `idle`, `sample` and their lemmas) moved to
`lean/Utmost/BitQueue.lean` for the `(4, 5)` machine to share, and
`Chunk.run` became `chunk_run`; the names in this file are those of the
first version.

Dropped: `Watch.lean` (the count of "D reads 0" events, only for their
output-reading results) and `Grill13/Encoder.lean` (its `encode` is
`M2N14.enc`, its `scan_encode` is `M2N14.enc_step` with carry `false`).

## Differences from their proof, and why

- **Tape cells.** Their tape is `List Bool`; ours is `List (Fin 2)`. `fwd q l r`
  and `back q l r` take `Bool` lists and map them with `cb` inside, so every
  statement above `Machine.lean` reads as theirs does.
- **Single steps.** Their `Tape.move` is `headD`/`tail`, so a step on an open
  list is `rfl`. utmost's `moveLeft`/`moveRight` match on the list, so a step
  goes through `Reaches.atR_right` and friends. `Machine.lean` wraps these as
  "one step, then the rest" lemmas (`fwdR`, `fwdL`, `backR`, `backL`, and the
  four for a head past the end of a list), each asking for
  `act q a = some (w, d, q')`, where `act` is the table on bits. The tactic
  `tm_step` tries them with `rfl`; it stands where they write `.head rfl`.
- **The halt.** Their `step` is `none` on `C` reading `0`; utmost takes one
  step into `.halted`. The machine lemmas are stated with utmost's `Reaches`,
  `ReachesP` (at least one step) and `Halts`, and only `simulate` goes to
  `Opt.Reaches₁ machine.ostep` / `Opt.Halts machine.ostep`.
- **The scan relation.** Their `Scan u v b` is `v = pxorAux false u` and
  `b = outAux false u`; the reader is stated with the carry as a parameter
  (`read_pairs`), by induction on the list from the front.

## Log

- **`Machine.lean` builds** (no warnings). `act_spec`, the agreement of the
  bit table `act` with `machine.trans`, is one `decide` over the 28 entries.
  `tm_step` is `first | refine fwdR (by rfl) ?_ | …` over the eight lemmas;
  the `rfl` assigns what is written and the next state by unification, so
  the goal after a step shows `qV`, `true`, … as written in `act`.
- **`Reader.lean` builds** (no warnings; `next_command` on `propext`,
  `Quot.sound`). Statements: `read_pairs u c l r` (carry `c` in,
  `outAux c u` out, `pxorAux c u` written), `return_pairs`, `enter_program`
  for a register given as `v ++ [b]` (theirs takes `u ≠ []` and splits it
  inside), `read_command`, `next_command d t b bs r (hw : (b :: bs).length = 2 ^ d)`.
  `pairs` is a recursive definition here, not a `flatMap`, so that it unfolds
  by `rfl` under `tm_step`.
- **`Queue.lean` builds** (no warnings): `Valid`, `unit`, `scanner`,
  `scan_tail`, `queue`, `push`, `pop`, `empty_pop`, as theirs with `Reaches`
  for `Span 1 … []`. The step counts of their `.head rfl` chains carried over
  unchanged (6 and 8 in `scan_tail`, 3 + 2 and 4 + 5 in `push`, 3 and 5 in
  `pop`). `unit` and `scanner` are by cases on the bit rather than `if`.
- **`Runs.lean` builds** (no warnings; `Chunk.run`, `end_run` on `propext`,
  `Quot.sound`): `cmds`, `running`, `one_run`, `end_run`, `Chunk`,
  `Chunk.run`, with `ReachesP` for `Span n …`. `copies` is `Utmost.copies` of
  `Utmost/WordQueue.lean`.
- **`Blocks.lean` builds** (no warnings): `pair`, `block`, `data`, `output`,
  `idle`, `sample`, `site`, `site_chunk`, `first_pop`, `site_length`,
  `commands`, `commands_length`. `sample` is by cases on the letter; added
  `sample_length`, `commands_cons`, `commands_append`.
- **`Interpreter.lean` builds**: `half`, `depth`, `program_size`, `layout`,
  `init`, `Represents`, `simulate`, `interpreter_correct`, then `startTape`,
  `encodeTape`, `halts_iff`, `wordWitness`. Their `simulate` is split into
  `layout_step` (a `ReachesP`) and `layout_stop` (a `Halts`), and `simulate`
  only moves the two to `machine.ostep`. `encodeTape p w` is
  `startTape (price p).log2 p w`; `Nat.log2_two_pow` is in core.
  Still to do: axioms check, the kernel-checked runs.
- **Axioms.** With `Nat.log2_two_pow` of core, `halts_iff` and `wordWitness`
  showed `Classical.choice` (the core lemma has it; `interpreter_correct`
  did not). `Interpreter.lean` now proves `log2_two_pow` locally from
  `Nat.log2_eq_iff`, which is on `propext` alone, and the witness is on
  `propext`, `Quot.sound` like `M8N3.spacedWitness`.
- **Runs.** At the end of `Interpreter.lean`, namespace `Example`, all
  `decide +kernel` (the file builds in about 5 s, nearly all of it the last
  run):
  - `1010111010101011011010` from `L` on the first cell: halted at 430, not
    at 429. Its cells are `pairs (enc 3 ([1,1,0,0,0,0].flatMap cmds)) ++ false :: queue 2 [true]`,
    and from the delimiter (`running 3 0 0 … [true]`) it is 446.
  - `111010110110011`: 641, not 640. Its cells are the runs `[1, 0, 0]`
    (`ADDD`) with the queue `011`; from the delimiter 649.
  - through `encodeTape`: `[[]]` on `[]` 28 steps, `[[]]` on `[true]` 208,
    `[[], []]` on `[true, false]` 2132, and `[[false], [], []]` on `[true]`
    (a site that appends, two steps of the word queue) 19852.
  A separate `Example.lean` was tried first and folded back in, so that the
  runs are built with `Universality/M14N2.lean` as it stands.
- **How deep the kernel goes on a long run.** `run machine k c` leaves `k`
  nested unevaluated steps, so the kernel recurses `k` deep. The 19852-step
  run passes with the default 8 MB thread stack and fails with
  `--tstack=1024` (1 MB); an 81708-step run (`[[false], [], []]` on
  `[true, true, true]`, 6 steps of the word queue) also passes at 8 MB, in
  about 20 s, and was left out for its time. So the run that is in has
  about a factor of four of stack to spare.

## State at the end (2026-12-27)

All six files build with no warnings, no `sorry`, no `native_decide`:
`lake build Universality.M14N2.Interpreter` from `lean/`.

    def encodeTape (p : WordQueue.Program) (w : WordQueue.Word) : Tape 2
    theorem halts_iff (p : WordQueue.Program) (w : WordQueue.Word)
        (hz : ∃ z, WordQueue.price p = 2 ^ z) :
        HaltsFrom machine qL (encodeTape p w) ↔ WordQueue.Halts p w
    def wordWitness : WordQueueWitness machine        -- startState := qL
    theorem simulate (z : Nat) :
        Opt.Simulates WordQueue.tick machine.ostep (Represents z)

`#print axioms`: `halts_iff`, `wordWitness`, `simulate`,
`interpreter_correct` on `[propext, Quot.sound]`; `encodeTape` on `[propext]`.

No dead ends worth the name: every file went through on the first or second
build. What made that so is that the lists in every statement keep the exact
shape of the source's (one blank written out at each end, `fwd`/`back` as
their two views), so their step counts and their `simp only` sets carried
over.
