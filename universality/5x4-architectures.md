# `(5, 4)` and `(4, 4)`: other architectures

Started 2026-12-28. A lane looking for a `(5, 4)` table (20 entries, one
the halt) by changing the architecture rather than recutting the tables of
`5x4-parity.md`, `grill/system-5x4.md` and `after-14x2.md` section 4, and
for an account of what `(4, 4)` would take.

Scripts: `scripts/lab54arch/`.
Marks: **[ran]**, **[hand]**, **[open]**, **[dead]** (with the point where).

## 0. Where the earlier lanes stopped [read]

- Grill Tag: two crossers (one per kind of append) missing, 24 entries on
  seven states (`G74`).
- Bit queue: the `(4, 5)` toggle needs two digits in two phases, four
  non-blank symbols.
- Parity queue: six jobs that read queue cells (sweep 2, token carry 2,
  return 1, delete 1); `M64` at `(6, 4)` with 22 instructions and the halt.

Everything below is new unless marked.

## 1. Integrate one way, differentiate the other [hand, to be run]

First idea of the lane, 2026-12-28. In `M64` the sweep `A B` (inclusive
prefix XOR, leftward) and the return `R` are separate jobs, and the count
`P Q` is a second pair that crosses the queue the way `A B` cross the
register. Make the return a pair as well: `R E`, the *difference* map
going rightward (`R` = previous old cell 0, `E` = previous old cell 1:
`R0 -> 0 R R`, `R1 -> 1 R E`, `E0 -> 1 R R`, `E1 -> 0 R E`, `x` resets to
`R`, the right blank turns into `A`).

- **The register.** Integration from the right end, then differentiation
  from the left end, is a shift: if `y_j` is the prefix XOR from the right,
  `y_j xor y_(j+1) = r_(j+1)`, and the leftmost cell gets `y_(N-1)`, the
  parity, which is the command. So the register is a plain cyclic shift
  register: `r' = (r_1, ..., r_(N-1), parity(r))`, commands
  `s_t = parity(r^(t))`, and the command string is periodic with period
  `N + 1`, any string of even weight: write `r_j = s_(j+1)`. No power of two,
  no prefix-XOR encoding.
- **The queue.** On a push `A` goes on through the gap and integrates the
  queue from the front (no count states: `A B` are the counter), arrives at
  the far end in `A` (parity of ones 0) or `B` (1), and the return
  differentiates the queue on its way back. The same identity makes that a
  shift by one toward the front: **a push also pops**, and appends a token
  chosen by the parity of the whole queue before the pop. The appended cells
  are what the chain `A_`, `B_` writes, differentiated with the start state
  of the return as the boundary bit.
- **Count.** `A B` (sweep, integrate, chain), `R E` (return, differentiate,
  turn), `Z` (cross the gap, delete, halt): 20 entries, one the halt,
  **19 instructions and the halt at `(5, 4)`**, no entry spare.

With the chain `A_ -> 0 L B`, `B_ -> 0 R E` and tape bit = complement of the
upstream bit, a push `P` with parity `p` (of upstream zeros, before its pop)
pops the front and appends upstream `1 0 1` if `p` is even and `1 1` if odd.
After a `P` the parity is `c_0 xor const`, so a `P` sees the XOR of the bits
read since the last one: the parity queue's own structure, with `P = A D`.
Upstream's program `... A D^k A D^k' ...` is `... P D^(k-1) P D^(k'-1) ...`.
So the system differs from upstream's in one token: `1 1` where upstream has
`0 1 0 1`. Whether that variant is universal is the question.

### 1.1 The table runs [ran]

`scripts/lab54arch/idq.py` (8 s): the table built from the parts above,
with three chains, against a reference that is the system as stated
(`P`: `p = parity(c)`, `c <- (c + token(p))[1:]`; `D`: pop, halt on empty),
compared at every turn on the queue *and* on the register (it must be the
program rotated by `k`). 2,000 random even-weight programs of 2 to 24
commands on random queues of 0 to 12 bits, 120 commands each:

    IDQ1 = 1LB1LA2LB3LA_1RD2LB1LA3LE_0LA1RC2RD3RC_0LA2RC1RD3RC_---3RC3RC3LE

| chain | tokens (tape bits) `p = 0`, `p = 1` | result |
|---|---|---|
| `A_ -> 0 L B`, `B_ -> 0 R E` (`IDQ1`) | `0 1 0`, `0 0` | 485 halt where the reference does, 1,515 agree to 120 commands |
| `A_ -> 0 L B`, `B_ -> 1 R R` (`M64`'s) | `0 0 1`, `1 1` | 500 / 1,500 |
| `B_ -> 1 L A`, `A_ -> 0 R E` | `1 0`, `0 0 0` | 618 / 1,382 |

All 20 entries read in each. Passed on the first run. So `(5, 4)` has a
19-instruction table that runs a parity queue exactly; what is open is
whether the system is universal (next section).

## 2. An `x` after the register frees `E_`; upstream's tokens exactly [ran]

All twenty entries of `IDQ1` are used, and its chains (`A_`, `B_` only)
write at most two cells, so its tokens are 2 and 3 cells where upstream's are
3 and 4 (`chains.py`, every choice of `A_` and `B_`: no 4-cell token).

The turn costs two entries, `R_` and `E_`, because the return reaches the
right blank in `R` or `E` according to the last register cell. With one more
`x` after the register's right end, `Rx = Ex = x R R` reset it, so the return
always reaches the blank as `R`, `R_` is the only turn, and `E_` is free. The
sweep starts on that `x` in `A`, which passes it (`Ax = x L A`, already the
push's entry). Nothing else changes.

`idq2.py search` (31 s): every choice of `A_`, `B_`, `E_` (64,000), one `P`
on 41 queues, tokens read off when they depend on the parity alone. Token
length pairs `(3, 4)`: 19 tables; one of them gives, in tape bits,
`0 1 0` for parity 0 and `1 0 1 0` for parity 1, which with the tape bit the
complement of the queue bit is **upstream's `S = 1 0 1` and `T = 0 1 0 1`**:

    PQ54 = 1LD1LA2LB3LA_1LA2LB1LA3LE_0LA1RC2RD3RC_1RD2RC1RD3RC_---3RC3RC3LE

| | `_` | `0` | `1` | `x` |
|---|---|---|---|---|
| `A` | `0 L E` | `0 L A` | `1 L B` | `x L A` |
| `B` | `0 L A` | `1 L B` | `0 L A` | `x L Z` |
| `R` | `_ L A` | `0 R R` | `1 R E` | `x R R` |
| `E` | `0 R E` | `1 R R` | `0 R E` | `x R R` |
| `Z` | halt | `x R R` | `x R R` | `x L Z` |

(states `A B R E Z` are `A B C D E` in the string; `utmost parse`: 5 states,
4 symbols, 19 instructions and a halt.)

The chains, from the far end (cell `n` is the first blank, `n - 1` the old
back, which holds the parity `p` after integration):

- `p = 0`, `A` arrives: `A_` writes `0` at `n`, `E_` writes `0` at `n + 1`
  and turns; `E` at `n` writes `1`, `R` at `n - 1` keeps `0`. Cells
  `n - 1 .. n + 1` = `0 1 0`.
- `p = 1`, `B` arrives: `B_` writes `0` at `n`, `A_` at `n + 1`, `E_` at
  `n + 2` and turns; the return leaves `1 0 1 0`.
- empty queue: `0 1` read back as `1 0`, upstream `0 1` = `1 0 1` with its
  first bit popped, as `P = A D` says.

Bench (`idq2.py`, full run, queue and register compared at every turn):
2,000 programs on each of seeds 54, 1, 2, 150 commands: 302 + 307 + 318 halt
where the reference does, the rest agree; all 20 entries read.

## 3. The join to upstream's parity queue [ran; Lean in §4]

**What `PQ54` runs.** One command `P` is upstream's `A` followed by a `D`:
it measures the zero parity of the whole queue, appends `token(!zeros w)`,
and pops the front of `w ++ token` (which on an empty queue pops the
token's first bit). Upstream's programs are `code(groups) = D^k1 A D^k2 A
...` with every `k > 0` (`Binary13/Period.lean`), so after rotating by one
command every `A` is followed by a `D`, and the fused string
`D^(k1-1) P D^(k2-1) P ... D^(km-1) P` has `L` commands where upstream has
`L + m = 2^d`. The first `D` of upstream's run pops the first bit of `w`;
the compile applies it (the queue on the tape is `w` without its first bit,
each bit complemented, so the sweep's toggles count upstream's zeros). A
fused `D` halts exactly where upstream's `D` does; a `P` never halts, nor
does upstream's `A D`. The register needs even weight (`D` = 1), which
upstream's `L - m` is (`L = 2rU`, `m = 4(2ru + 64w)`); otherwise the string
is written twice. No power of two is needed: the register period is
`N + 1` for `N` cells.

**End to end** (`scripts/lab54arch/e2e.py`, about 70 s for 200 cases):
random `groups` with `|code| = 2^d`, `d` from 2 to 6, random Good queues of
1 to 8 words; upstream's `(13, 2)` table on its own tape
(`pairs(program d 0 cmds) ++ 0 :: queue 2 w`, head in `L`, the encoder
`Grill13.encode` reimplemented), the abstract system, and `PQ54` on the
fused tape. Seeds 13 and 7, 200 cases each: 53 and 47 halt in all three, and
`PQ54` halts on exactly the fused command that covers the abstract halt; the
other 147 and 153 run past every budget in all three (400 abstract commands,
3 million steps).

So if the compile is formalized, `(5, 4)` is standard universal by
upstream's theorem, the way `(13, 2)` is: what is left is a Lean proof that
`PQ54` simulates the abstract queue, and the join.

## 4. Lean: `(5, 4)` is standard universal [kernel-checked]

Two files, one per package.

- `lean/Universality/M5N4.lean` (no Mathlib; `propext` and `Quot.sound`
  only): the table, one step at a time on lists of symbols (the `M4N5`
  pattern: `act`, `act_spec` by `decide`, `stepR`/`stepL`), the sweeps
  (`sweep_left` writes prefix parities, `sweep_right` writes differences),
  the list identity that makes the round trip a shift (`diff_integ`:
  integrating from parity `a` and differentiating back from `p` gives
  `(p ^^ a ^^ parity xs) :: xs.tail.reverse`), and the three commands
  (`delete`, `delete_empty`, `push`). `simulates : Opt.Simulates next
  machine.ostep Rel` and `halts_iff`: from `tape cs.tail q j` in `C`, with
  `parity cs = false`, `cs ≠ []`, `j ≥ 1`, the machine halts exactly when the
  cyclic program `cs` (`true` = delete, `false` = push-and-delete, tokens
  `0 1 0` and `1 0 1 0` by the parity of ones) deletes from an empty queue.
  Two runs are evaluated by the kernel (25 and 56 steps). Builds in under a
  second.
- `lean-upstream/Upstream/M5N4.lean` (Mathlib; `propext`,
  `Classical.choice`, `Quot.sound`, as `M13N2`): `uniformWitness :
  Utmost.UniformUTMWitness Utmost.M5N4.machine`, noncomputable for the same
  reason as `(13, 2)` (the layout is chosen). The chain:
  `upstream_groups` (upstream's machine a group at a time, from upstream's
  `group` and `shortage`), `groups_fused` (the fused program
  `code (groups.map (· - 1))` a group at a time on the complemented queue
  less its first bit), `halts_opt` (the two halting notions),
  `parity_fused` (`L - m` deletes for `L + m = 2^d`, `d ≥ 1`, so even), and
  `halts_input`: for every period with positive groups and every Good queue
  `w`, `PQ54` halts on `encode P w` iff upstream's `(13, 2)` halts on its own
  input `P.input w`. `encode` is a plain function.
- The one gap upstream leaves: `UTMs.Binary13.hardware` is
  `Classical.choice` of a `Nonempty`, so nothing is known about its groups,
  and a group with no delete would put two appends together, where the
  fusing fails. The groups of every layout upstream *builds* are positive
  (they are differences of probes with positive cuts, `Probes.pos`), so
  `hw` builds the layout the way `realizable` does (`Address.build` on a
  chosen scale and address) and `hw_pos` reads off its groups
  (`groups_pos`). `Stack.halts` holds for any layout.
- `lean-upstream/lakefile.toml` now also compiles `Utmost.Simulation`,
  `Utmost.Sweep`, `Utmost.OptStep` and `Universality.M5N4` from `../lean`
  under `v4.37.0`; they compile unchanged. `lake build` there: 2,697 jobs,
  only the new ones rebuilt.

Table consequences (for the lead): `(5, 4)` goes from `C!` to `U★`, and
`(6, 4)` and `(7, 4)` from `U` to `U·`; 28 open cells.

### 4.1 What the machine computes: RE-completeness [kernel-checked]

`uniformWitness` has a `noncomputable` encoder, and an encoder alone does not
rule out a cheat (one writing a halting tape exactly when the source halts
would make any machine "universal"). `(13, 2)` closes that with
`REComplete`; `(5, 4)` now has the same statement, and both halves are proved.

- **Hardness (the half that carries the meaning).** Upstream's
  `fixed_program_complete` is `∃ P, REComplete …` with `P` from `hardware`,
  chosen by `Classical.choice`, so nothing about its groups can be read off it,
  and it can't be reused as is. But every piece of its proof is generic in the
  layout: `Binary.Realizable.of_partrec universalEval_partrec` gives a binary
  machine `M`, a start `q` and a primitive recursive `iw` with `Halts M.step
  (Binary.input q (iw n)) ↔ (universalEval n).Dom`; `Stack.halts D` and
  `Stack.payload_primrec D q` hold for any `D : Stack.Hardware M`. With `D :=
  hw M`, the groups are positive (`hw_pos`) and the payloads Good
  (`Device.good`), which is exactly what `halts_input` asks, so the chain
  `(universalEval n).Dom ↔ Halts M.step … ↔ Halts step (start (word D …)) ↔
  HaltsFrom PQ54 qR (encode D.period (payload …))` goes through for every
  `n`. The map `n ↦ (payload D (Binary.input q (iw n))).tail.map not` is
  primitive recursive (`list_map`, `list_tail`, upstream's
  `payload_primrec`), and the fixed register is `(fused D.period.groups).tail`.
- **Membership.** No Mathlib computability of `Utmost.TM` existed; it now does,
  for every machine, in `lean-upstream/Upstream/Halting.lean`. `machineOf M`
  is the same table in upstream's model (`UTMs.Machine (Fin n) (Fin m)`, a
  halt is an instruction with no next state), `step_cfg` says one step here is
  one step there, `simulates` (upstream's run simulated by `M.ostep`, which
  takes its halt as one extra step) and `halts_cfg : HaltsFrom M q t ↔
  Halts (machineOf M).step (cfg q t)`. `Utmost.Tape n` is `Primcodable`
  through `(left, head, right)`, and upstream's `Machine.halting_re` gives
  `halting_re M : REPred fun (q, t) => HaltsFrom M q t`; `halts_re M q hf`
  for a primitive recursive family of tapes. `reaches_opt`/`halts_opt` moved
  there from `M5N4.lean`, since they are generic.
- **Statements** (`Upstream.M5N4`):
  `fixed_program_complete : ∃ reg, REComplete fun w : List Bool =>
  HaltsFrom machine qR (tape reg w 1)` (one register, queues vary);
  `words_complete : REComplete fun w : List (Fin 4) => HaltsFrom machine qR
  (input w)`, with `input w := ⟨w.reverse, 0, []⟩` (the word read left to
  right, head on the blank to its right, state `C`); `halting_complete` over
  `Fin 5 × Utmost.Tape 4`; `words_undecidable`, `halting_undecidable`. The
  word form comes from the fixed-program form by `transfer` along `written
  reg`, the tape's word read left to right (`tape_written`), and the kernel
  runs one word (`input [2, 1, 3, 2, 3]` halts in 25 steps).
- `#print axioms`: `propext`, `Classical.choice`, `Quot.sound` for all of
  them, as for `Upstream.M13N2.words_complete`. `lake build` in
  `lean-upstream`: 2,699 jobs, passing.

## 5. `(4, 4)`: what it would take [account]

`PQ54` uses all 20 slots: five jobs, each a state. `A`/`B` carry the
parity of the sweep, `C`/`D` carry the previous cell on the way back (the
difference map), and `E` crosses the gap to delete. A `(4, 4)` machine
loses four slots and a state, so one of the jobs has to go or be merged.
What each choice gives:

- **Merge the delete into a return state.** `E` moves left and writes `x`
  over a bit; `C` and `D` move right and write differences. Their entries
  on `_`, `x` and bits all conflict, so this doesn't work.
- **Let `B` go on through the gap** (no `E`). Then a delete enters the queue
  in `B` and integrates it from parity `1`, and the way back still shifts
  it. Both commands become pop-and-append (`q ← q.tail ++ [c ^ par q] ++
  extra`), the queue never shrinks, and every command reaches the left
  blank the same way, so no event is left for a halt to mark. Ruled out.
- **Drop the difference map** (no `D`): the return is a plain `C` sweep.
  This is the 15-instruction table
  `1LB1LA2LB3LA_2RC2LB1LA3LD_0LA1RC2RC3RC_---3RC3RC3LD` (IPQ44: `M64` with
  its push crossers removed and `A` going on through the gap), which uses
  all 16 slots. Its register is ais523's prefix-XOR register, so its
  programs are again power-of-two cycles, written by upstream's `encode`.
  But a push now integrates the queue too and nothing undoes it:

      command  = parity r;  r ← T r                (T = prefix XOR, front first)
      push     q ← T q ++ tok (parity q),  tok 0 = [0, 1],  tok 1 = [1]
      delete   q ← q.tail, halting on []

  `scripts/lab54arch/ipq44.py` checks this against the table: 1,000 random
  registers and queues, 60 commands each, every turn compared, all agree
  (263 halts). Whether this system is universal is open, and I don't have
  a compiler for it. Over `GF(2)[x]`, with `P` the number of pushes so far
  and `u = (1 + x)^P q`, a push leaves `u` alone except for the token,
  added smeared as `x^(n+1) (1 + x)^(P + [par q = 0])`, and a delete is
  `u ← (u + u_0 (1 + x)^P) / x` (checked numerically on 300 random runs of
  30 commands). By Lucas, `(1 + x)^P` is sparse when `P` has
  few binary ones, and `T^(2^K)` is the identity on the first `2^K` cells.
  So a compile would want the pushes between a cell's write and its read
  to be a multiple of a large power of two, which is hard to arrange when
  the queue has to grow without bound. That's the specific obstacle, and
  the place to look for a trick.
- **The register without a parity pair.** The command is the parity of a
  sweep, and reading a parity takes two states, so `A`/`B` stay. A
  different program source, such as a counter or a marker that walks,
  would need its own states and is further from this design.

Two facts bound the search for any `(4, 4)` queue machine of this shape. If
both append kinds have the same length, the queue length doesn't depend on
the data and halting is decidable. If there is only one append kind, it is
a one-counter system. So the data dependence has to be in the length of
what is appended, as it is in `PQ54` (3 or 4 cells) and IPQ44 (2 or 1).
