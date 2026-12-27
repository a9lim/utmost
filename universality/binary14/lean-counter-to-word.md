# Counter queue → word queue: the Lean port (lane notes)

Port of section 3 of `docs/Binary14.md` in `haskallcurry/UTMs` ("An
eighteen-position counter") into utmost's Lean 4.32.2, no Mathlib. Source
files there: `UTMs/Binary14/{Sites,Counter,Schedule,Lookup,Tiles,Controls,
Output,Packet,CounterCompiler}.lean`, about 980 lines. Target here:
`lean/Utmost/CounterToWord/*.lean` and `lean/Utmost/CounterToWord.lean`.

Running log, newest at the bottom.

## 2026-12-27, start

Read all nine source files and `Utmost/{OptStep,WordQueue,CounterQueue}.lean`.

Plan of files (their file → ours):

| theirs | ours | holds |
|---|---|---|
| `Sites.lean` | `CounterToWord/Sites.lean` | `WordQueue.Reads` (one non-cyclic pass over a list of sites), `pad`, `sparse`, `Reads.sparse_run` |
| `Counter.lean`, from "Sizes" on | `CounterToWord/Sizes.lean` | `rank r samples logJ spacing g h period unitSize costExp`, `number`, their inequalities |
| `Schedule.lean` | `CounterToWord/Schedule.lean` | `base width start control controlLen weight grid stripPrice`, the finite checks |
| `Lookup.lean` | `CounterToWord/Lookup.lean` | `signals middleCode`, `T.address T.code T.decode T.lookup`, `lookup_eq` |
| `Tiles.lean` | `CounterToWord/Tiles.lean` | `tile`, `T.waveInst T.wave`, `wave_at` |
| `Controls.lean` | `CounterToWord/Controls.lean` | `T.addrProg T.strip T.middle T.sites T.raw`, `read_sites`, `sites_cost`, `raw_length` |
| `Output.lean` | `CounterToWord/Output.lean` | `raw_at`, `output_length`, `output_at` |
| `Packet.lean` | `CounterToWord/Packet.lean` | `T.program`, `program_cost`, `T.Packet`, `read_packet`, `T.packet`, `packet_ok`, `drain_pad` |
| `CounterCompiler.lean` | `CounterToWord.lean` | `T.Packed`, `T.Represents`, `simulate`, `represents_init`, `halts_iff` |

Known deviations going in:

- `Nat.clog` (Mathlib) → `Nat.log2 + 1`. `rank := T.letters.length.log2 + 1`,
  `logJ := T.samples.log2 + 1`, with `Nat.lt_log2_self`. Downstream only
  needs `letters.length ≤ r` and `samples < spacing`.
- `StateTransition`/`Relation.TransGen` → `Opt.Reaches`, `Opt.Reaches₁`.
- No machine: their `input`/`input_correct` become `represents_init` and
  `halts_iff` about `WordQueue.Halts`.

## Progress

- `CounterToWord/Sites.lean` builds. Verbatim port; only change is
  `Reaches₁`/`Halts` → `Opt.Reaches₁`/`Opt.Halts`, and `TransGen.head` takes a
  `Reaches` tail here (`t.to_reaches`).
- `CounterToWord/Sizes.lean` builds. `rank`/`logJ` are `Nat.log2 _ + 1`;
  `bound_letters := Nat.le_of_lt Nat.lt_log2_self`,
  `spacing_gt := Nat.lt_log2_self`. `number` stays `T.letters.idxOf x`:
  core 4.32.2 has `List.idxOf` and `List.idxOf_lt_length_iff` (needs
  `LawfulBEq`, which `DecidableEq` gives) but not `getElem?_idxOf`, so
  `CounterQueue.getElem?_idxOf_of_mem` is proved locally (10 lines, by
  induction with `List.idxOf_cons`). `ite_eq_left` is Mathlib; use `if_pos`.
- `CounterToWord/Schedule.lean` builds. The `decide` checks over
  `Fin 17/18/19` carry over unchanged, well under a second.
- `CounterToWord/Lookup.lean`, `Tiles.lean`, `Controls.lean`, `Output.lean`
  build, each on the first try: the source proofs use only `rw`, `simp only`,
  `omega`, `decide` and term mode, and the core list/Nat lemma names they use
  are the same in 4.32.2. Renames applied: `lt_trans` → `Nat.lt_trans`,
  `lt_of_lt_of_le` → `Nat.lt_of_lt_of_le`, `h.le` → `Nat.le_of_lt h`,
  `ite_eq_left hj` → `if_pos hj`, `∃ k < n, P` kept as `∃ k, k < n ∧ P`.
- `CounterToWord/Packet.lean` builds. One change: in `packet_ok` a `rw` side
  goal `16 * i ≤ 16 * i` is closed by `rfl` in 4.37's `rw` but not in
  4.32.2's; added `exact Nat.le_refl _`. `conv_lhs` → `conv => lhs; …`.
- `CounterToWord.lean` builds. Two changes: `simpa only […] using!` in
  `packed_of_samples` (the `!` closes up to defeq, `(x :: xs)[0]` vs `x`) →
  `have h0 := hs 0 …; rw [Nat.zero_mul, Nat.zero_add] at h0; exact h0`; and
  `by change 0 < 18; decide` → `Nat.zero_lt_succ 17` (plain `by decide`
  fails there: the expected type `{pos := 0, data := xs}.pos < 18` has a free
  variable).

## Done (2026-12-27)

`lake build Utmost.CounterToWord` → "Build completed successfully (16
jobs)", no warnings. 1,196 lines in nine files against about 980 in the
source (the difference is module and definition docstrings).

Final statements (`namespace Utmost.CounterQueue.Table`,
`{α : Type} [DecidableEq α] (T : Table α)`):

```lean
theorem program_cost : price T.program = 2 ^ T.costExp          -- Packet.lean
theorem simulate : Opt.Simulates T.tick WordQueue.tick T.Represents
theorem represents_init (xs : List α) :
    T.Represents ⟨0, xs⟩ ⟨T.program, xs.flatMap T.packet⟩
theorem halts_iff (xs : List α) :
    WordQueue.Halts T.program (xs.flatMap T.packet) ↔ CounterQueue.Halts T ⟨0, xs⟩
```

`#print axioms`:

- `simulate`, `halts_iff`, `represents_init`: `propext, Classical.choice, Quot.sound`
- `program_cost`: `propext, Quot.sound`
- `Table.program`: `propext` (from `start`, i.e. `min` on `Nat`, in the
  definition's dependencies; `Table.lookup` and `Table.sites` show the same);
  `Table.packet`, `Table.costExp`: none.

No `noncomputable`, no `Classical` in a definition. Checked by running it: on
a two-letter table (`letters := [false, true]`) `#eval` gives `rank = 2`,
`r = 4`, `samples = 41`, `spacing = 64`, `h = 4096`, `period = 589824`,
`costExp = 20`, `(T.program).length = 589824`,
`WordQueue.price T.program = 1048576 = 2 ^ 20`,
`(T.packet true).length = 589824`. (With `Nat.clog` the source would have
`rank = 1`, `r = 2`.)

How far the `log2 + 1` exponents are from the source's `clog`:
`Nat.clog 2 n` is the least `k` with `n ≤ 2 ^ k`, and `n.log2 + 1` the least
`k` with `n < 2 ^ k`. So `logJ = samples.log2 + 1` is the same number as the
source's `Nat.clog 2 (samples + 1)`, and `rank` is one more than the source's
exactly when `letters.length` is 0 or a power of two; `r` is then twice the
source's (and `samples`, `spacing` follow from the larger `r`). No statement
depends on it.

Not done, on purpose: no end-to-end run of the two queues side by side. One
step of the counter queue is a pass of `period` ticks over a queue of at
least `period` bits, and `WordQueue.tick` appends to a list, so even the toy
table is about 3·10¹¹ list operations per step. The kernel-checked
`simulate` is the evidence.

Dead ends: none. One false start in the local index lemma: after
`rw [List.idxOf_cons]` the goal has `bif y == x then 0 else …`, and
`simp [hy, ih hx]` reported no progress; `have hb : (y == x) = false := by
simp [hy]; rw [hb]; exact ih hx` works.

`Utmost.lean` is not edited by this lane; `Utmost.CounterToWord` is imported
by `Utmost/WordQueueUniversality.lean` (the composition lane).
