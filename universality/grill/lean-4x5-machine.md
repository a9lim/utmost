# Lean port of haskallcurry's (4, 5) machine: working notes

Started 2026-12-27. Target: `Utmost.M4N5.uniformWitness`, `Utmost.M4N5.witness`
in `lean/Universality/M4N5.lean`, through a `WordQueueWitness`, as `M14N2` does.
Source read (not built): `haskallcurry/UTMs`, `UTMs/FourFive/`, `docs/FourFive.md`.

Marks: **[ran]** built or evaluated here; **[hand]** argued only.

## Log

- Read `M14N2/{Machine,Reader,Queue,Runs,Blocks,Interpreter}.lean` and
  `M14N2.lean`. The list-only definitions are `Valid`, `unit`, `cmds`,
  `Chunk`, `pair`, `block`, `data`, `idle`, `sample`, `samples`,
  `idle_chunk`, `output`, `commands`, the length lemmas, `half`, `depth`,
  `program_size`, `site_fits`, `log2_two_pow`. [hand]
- **Shared module made**: `lean/Utmost/BitQueue.lean`, namespace
  `Utmost.BitQueue`, imported from `lean/Utmost.lean`. Moved there, text
  unchanged: `Valid` (+ `tail`, `append`, `copies`), `unit`, `valid_unit`,
  `cmds`, `cmds_zero`, `cmds_succ`, `Chunk` (+ `single`, `append`), `pair`,
  `block`, `data`, `data_cons`, `data_append`, `valid_block`, `valid_data`,
  `output`, `idle`, `sample`, `idle_chunk`, `sample_chunk`, `samples`,
  `sample_length`, `samples_length`, `half`, `depth`, `half_gt`, `site_fits`,
  `log2_two_pow`. `M14N2/{Queue,Runs,Blocks,Interpreter}.lean` now `open
  BitQueue (...)`. One rename in `M14N2`: `Chunk.run` is now `chunk_run`
  (a machine lemma cannot sit in `BitQueue.Chunk`'s namespace without
  clashing with the other machine's). `M14N2.site`, `site_chunk`,
  `first_pop`, `site_length`, `commands*`, `program_size` stay in `M14N2`
  (its layout, idle pairs first). Took about ten minutes.
  `lake build Universality.M14N2`: 44 jobs, no warnings; `#print axioms` of
  `M14N2.uniformWitness` and `M14N2.witness` still `[propext, Quot.sound]`
  **[ran]**.
- Note for whoever edits notes: `universality/binary14/lean-machine.md`
  mentions `Chunk.run` and the old locations; not touched here.
- `M4N5/Machine.lean` builds **[ran]**. Table emitted by `utmost lean`.
  Symbols are an inductive `Sym` (`blank`, `low b`, `high b`) mapped to
  `Fin 5` by `cs`; `fwd q l r` as in `M14N2`, `back l r` is always state `A`
  (the only state that moves left). `act_spec` by `decide` after `cases` on
  the symbol. Trap: inside `namespace Utmost` a bare `blank` is
  `Utmost.blank`, not `Sym.blank`, so the constructor is written `.blank`.
  `back [.blank] r = back [] r` is `rfl` (`back_blank`), which is what lets
  the left turn write its blank without the tape growing a written blank.
- `M4N5/Reader.lean` builds **[ran]** (his `Program.lean`). Instead of his
  `feed`/`cut` fold and the `Scan` relation: `cut` is a three-line recursion
  (drop zeros, drop the first `1`), `cut_sweep` says a carry-0 sweep of `u`
  is a carry-1 sweep of `cut u` (`pxorAux true`, `outAux true` of
  `M2N14/Register.lean`), `out_of_cut_none` says an all-zero register puts
  out `0`, and `enc_step` does the rest: `can_read`, `register_step`,
  `next_command`. `read_digits` is the sweep for any carry, by induction,
  one `tm_step` a digit.
- `M4N5/Queue.lean` builds **[ran]** (his `Queue.lean` + `reach_end` of
  `Halt.lean`): `line`, `Trip`, `Trip.wrap`, `Trip.gap`, `append_end`,
  `closed_push`, `open_push`, `push`, `close`, `pop`, `sweep_end`,
  `empty_pop`, `rest`, `Trip.execute`. His `q = B ∨ q = D` side conditions
  became a function `cross : Bool → Fin 4` (B for append, D for delete).
  `measure`/`span`/`endState` not ported (readout only).
- `M4N5/Runs.lean` builds **[ran]** (his `Bit.lean` + `Chunk.lean`):
  `stream`, `delete`, `push_many`, `Ready`, `single_run`, `Safe`,
  `safe_suffix`, `process`, `finish`. Differences from his text:
  - `Ready` has no `span` field, and `finish` proves `Halts machine c`
    directly (through `empty_pop`), no `measure`.
  - `Safe m p` is a recursion on the list ("every `false` of `p` has at
    least `m` deletes after it", with my own `deletes` counter) instead of
    `∀ a b, p = a ++ false :: b → 3 ≤ b.count true`. Same content; the
    recursion makes `Safe.run`, `Safe.of_run`, `Safe.room`,
    `Safe.deletes_right` three-line inductions and avoids
    `List.append_eq_append_iff` and `List.count` (unknown axioms in core).
    The parameter `m` is there because the site is proved `Safe 1` on its
    letters and gains 2 from the idle pairs behind them.
- `M4N5/Blocks.lean` builds **[ran]**: `site` (letters first, idle pairs
  last), `site_chunk`, `copies_idle`, `safe_samples` (`Safe 1`),
  `safe_site` (`Safe 3`, from `w.length < n`), `site_length`, `site_last`,
  `commands*`, `commands_last` (the program ends with a delete), `digits`,
  `cells`, `stream_cells` (`stream false (cells n xs) = data n xs`).
- `M4N5/Interpreter.lean` builds **[ran]**: `program_size`, `Layout`,
  `rotated` (`true :: (commands (half z) p).dropLast`), `init`,
  `layout_init`, `Represents`, `layout_step`, `layout_stop`, `simulate`,
  `interpreter_correct`, `startTape`, `init_eq` (`rfl`), `encodeTape`,
  `halts_iff`, `wordWitness`. Unlike `M14N2`, the layout is a `Prop`
  (`Ready` is an existential over the gap, the gate and the digits), and
  `layout_stop` needs no `first_pop`: the delete at the front of the
  rotated string is always there.
- `#print axioms` of `wordWitness`, `wordWitness.toUniform`,
  `.toUniform.toStandard`, `halts_iff`, and of every intermediate lemma
  tried (`act_spec`, `next_command`, `can_read`, `register_step`,
  `empty_pop`, `pop`, `push`, `delete`, `push_many`, `single_run`,
  `Safe.deletes_right`, `safe_suffix`, `process`, `finish`, `layout_init`,
  `safe_site`, `commands_last`): `[propext, Quot.sound]` **[ran]**.
- Source example by `#eval` **[ran]**: tape `[0] 434 1 3 2222`, state `A`:
  not halted after 426 steps, halted after 427. `rest 2 [1,0,1,1] 0 false
  [1,1,1,1]` is that configuration; `enc 2 [1,0,1,1] = 1101`, `register` =
  `101`.
- Word queue tapes by `#eval` **[ran]** (digits left to right, head in
  brackets, and steps to the halt):
  `encodeTape [[]] []` = `[0]13`, 5 steps (the register is empty: four
  deletes have the register `0001`, and the cut leaves nothing);
  `encodeTape [[]] [1]` = `[0]1322`, 35; `[[]]` on `[0]`: `[0]131111`, 45;
  `[[],[]]` on `[1,0]`: `[0]13222211111111`, 257; `[[0],[],[]]` on `[1]`:
  6077; `[[1],[],[]]` on `[1]`: 8205; `[[1],[],[]]` on `[0]`: 9109.
- `T45a'` (`system-4x5.md` line 21) against this table, entry by entry, by
  script **[ran]**: exactly `(A,0)` `0RB`→`0RC`, `(B,0)` `1LA`→`2LA`,
  `(D,0)` `2LA`→`1LA`.

## Result (2026-12-27)

- `lean/Universality/M4N5.lean`: `Utmost.M4N5.uniformWitness :
  UniformUTMWitness M4N5.machine` (`wordWitness.toUniform`) and
  `Utmost.M4N5.witness : StandardUTMWitness M4N5.machine`. `#print axioms`
  of both, as printed: `[propext, Quot.sound]` **[ran]**.
- `import Universality.M4N5` added to `lean/Universality.lean`.
- `cd lean && lake build`: `Build completed successfully (184 jobs)`;
  `lake build --wfail` the same, and no line with "warning" **[ran]**. The
  build was incremental on this Mac (not from scratch).
- No `sorry`, `native_decide`, `noncomputable` or `axiom` in the new files
  (grep) **[ran]**.
- Kernel-checked examples at the end of `M4N5/Interpreter.lean` **[ran]**
  (`decide +kernel`, about 3 s in all):
  - the source's tape `[0] 434 1 3 2222`: `Ready 2 ([1,0,0].flatMap cmds)
    [0,1,0,1,0,1,0,1] (.running qA tapeA)`; not halted after 426 steps,
    halted after 427; the halted tape is `0 112 33333333333 0 [0]`, his
    `finalState`;
  - `encodeTape [[]] []` is `[0] 1 3` and halts after exactly 5 steps;
    `[[]]` on `1`: `[0] 1 3 2 2`, 35 steps; `[[],[]]` on `10`: 257;
    through `wordWitness`, `[[0],[],[]]` on `1` (appends at an open gate):
    6077; `[[1],[],[]]` on `1` (appends at a closed gate): 8205.

### What did not carry over from the source, and what replaced it

- `Grill13.Scan`/`scan_encode` (his register relation) → `M2N14.enc_step`
  with `cut_sweep` and `out_of_cut_none` (see above).
- `span`, `measure`, `endState`, `measure_end`, `empty` (readout) → not
  ported; `empty_pop`/`finish` conclude `Halts machine _`.
- `Safe` by `count` and list splitting → `Safe m` by recursion (see above).
- `Packet`, `Input`, `Universal`, `Read`, `Effective`, `Complete`,
  `Example` → not ported. Replaced by `M4N5/Blocks.lean` and
  `M4N5/Interpreter.lean`: the word queue's site as runs with the letters
  first and the idle pairs last (`site`, `safe_site`), data as digits
  (`cells`, `stream_cells`), the start tape with the command string rotated
  (`rotated`, `layout_init`, via `commands_last` and `List.dropLast_concat`),
  and the `Opt.Simulates` of `M14N2` with a `Prop`-valued `Layout`.
- So what is proved here is halting equivalence on the word queue's tape
  (and from it `StandardUTMWitness`), not his `functional_universality`
  with the numerical answer on the halted tape.

### Not checked / to know

- The "Sizes" paragraph of the `M4N5.lean` header (price `2 ^ 52` for the
  one-state machine, so `2 ^ 106` commands, blocks of `2 ^ 54` or `2 ^ 53`
  cells) is taken from the `M14N2.lean` header, same program and data;
  not re-evaluated here **[hand]**.
- `universality/binary14/lean-machine.md` still names `Chunk.run` and the
  old homes of `Valid`, `cmds`, `Chunk`, `pair`, `block`, `data`, `half`,
  `depth`; `AGENTS.md` and `lean/README.md` say about 176 jobs, now 184.
  Left for whoever holds those files.
