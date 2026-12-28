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

## 3. The join to upstream's parity queue [ran; Lean open]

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
