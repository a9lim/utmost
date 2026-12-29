# The binary counter `---0LB_1RC1LC_1RD1LA_1LB0RD` (N group)

Lane notes, 2026-12-29. `A`: 0 halts, 1 → 0LB. `B`: 0 → 1RC, 1 → 1LC.
`C`: 0 → 1RD, 1 → 1LA. `D`: 0 → 1LB, 1 → 0RD. Probe scripts in
`../docket4x2/bincounter/`. The machine ranks over its evtc closed set (a left glider on
the left blank) once the right frontier `ABCD:.*[0]` is exempt (`4x2-nt-exempt.tsv`), so
the open part is `hE`: from `D` on the right blank, whatever is to its left, the run halts
or enters the closed set.

## 1. The machine as a macro machine on arbitrary tapes [hand, ran]

Every step is one of two phases, and the phases change only on a 0.

- **D-sweep**, moving right, carrying the two cells `(a, b)` to its left. On 1: erase,
  `(a, b) ← (b, 0)`. On a 0 at `p`, by `(a, b)` (cells `p-2, p-1, p`):
  - `(0, 0)`: they become `1 1 0`, D goes on at `p+1` with memory `(1, 0)` (7 steps).
  - `(0, 1)`: they become `1 0 0`, D goes on at `p+1` with memory `(0, 0)` (5 steps).
  - `(1, 0)`: they become `1 0 1`, and a left-walk starts in `C` at `p-3` (5 steps).
  - `(1, 1)`: they become `1 1 1`, and a left-walk starts in `A` at `p-3` (3 steps).
- **Left-walk**, moving left, in `C`, `A` or `B0` (B with a 0 to its right). On 1: `C → A`,
  `A` writes 0 `→ B0`, `B0 → C`. On a 0 at `p`: `C` writes 1 and the D-sweep starts at `p+2`
  with memory `(1, 0)` (it erases the 1 at `p+1`); `A` halts; `B0` writes `1 1` at `p, p+1`
  and the D-sweep starts at `p+2` with memory `(1, 1)`.

The glider of the closed set is `(1, 0)` followed by `C` on a 0, repeated:
`C: x [0] 1 0 Y → C: [x] 1 0 1 Y` in 7 steps, for every `x` and `Y`. It is the counter's
carry. A frontier visit is the D-sweep reaching the right blank.

**Lexicographic increase** [hand, ran]. Between two frontier visits, let `p` be the leftmost
cell the head visits. It is reached moving left and left moving right, and the only
right-turns write 1 on a 0 (`B0 → 1RC`, `C0 → 1RD`; `D` is never at a local minimum since
it only enters a cell from the left). No later visit in the excursion can turn there (the
cell is 1, and `A1`, `B1`, `C1` all go left), so `p` is visited once. Cells left of `p` are
untouched. So the tape at the next frontier visit is lexicographically larger, first
difference at `p` (0 → 1). Checked on every excursion from every `D:L[0]`, `|L| ≤ 13`
(41,809 excursions). This alone does not terminate (the window grows at the right).

## 2. The carry on runs [hand]

Write a deep frontier visit (memory `(1, 0)`) as `R_1 0^{s_1} R_2 0^{s_2} … R_n 0^{s_n} 1111 0 [0]`,
`R_k = 1^{r_k}`, every `s_k ≥ 1`. The `(1, 0)` turn puts the head on the third cell of the
accumulator in `C` with `1 0` to its right: the **glider configuration** "C at `y`,
cells `y+1, y+2 = 1, 0`". From it:

- `y` blank: `C: x [0] 1 0 Y → C: [x] 1 0 1 Y` (7 steps), the glider moves one cell left.
- `y` the last cell of a run of length `r` (with a 0 before it): the left-walk enters it in
  `C` and cycles `C, A, B0` over its cells, `A` zeroing every third.
  - `r = 3m` **passes**: the run and the glider's `1 0` become `1 0 1 1 (1 0 1)^{m-1} 1 0`,
    and the glider configuration sits at the cell before the run's left 0.
  - `r ≡ 1` **halts** (`A` on the 0 before the run).
  - `r = 3j + 2` **bounces**: the left 0 `p`, the run and the glider's `1 0` become
    `1 1 (1 1 0)^j 1 1 0`, and a D-sweep with memory `(1, 0)` starts on the cell after.
- Running off the left end of the tape is the closed set's glider.

**The trail and the sweep back.** What the glider leaves right of itself is a word of two
pieces: `1` for each blank cell it crossed (`x+2` in the step above) and
`1 1 (1 0 1)^{m-1} 1 0` for each passed run of `3m` (its cells but the first, and the two
cells after it). The trail has no `0 0`, so the D-sweep after a bounce never turns: it
erases every 1 and writes `1 1` before every 0 (memory `(0, 0)` at each 0), piece by piece:
`1 → 0`, and a passed `3m` → `0 (1 1 0)^m`. It reaches the right blank with memory `(0, 0)`
(tail `1 1 0 0 [0]`), the next visit makes it `1 1 1 1 0 [0]`, and the next carry starts.

**The map on runs.** Let `i` be the last run with `r_i ≢ 0 (mod 3)`.
- No such run: the glider leaves the tape (closed set). `r_i ≡ 1`: halt.
- `r_i = 3j + 2`: with `s_{i-1} = 1`, `r_{i-1} → r_{i-1} + 4`; with `s_{i-1} ≥ 2` (or no
  run before), a run `4` appears at the gap's last cell and `s_{i-1} → s_{i-1} - 1` (the
  tape grows one cell left if there was no run). In both cases `r_i` becomes `j` runs of 2
  with single gaps, every passed `r_k = 3m_k` (`k > i`) becomes `m_k` runs of 2 with single
  gaps, and every gap `s_k` with `k ≥ i` becomes `s_k + 1`.

So every run right of the bounce becomes a 2. In the clean counter a digit is `11 0 11` (two
2s, unset) or `111111` (a 6, set), the header cycles `(5) → (4, 2) → (8) → (5, 2, 2)` by the
same map, and fuel is a 1-run, which halts when the carry reaches it.

`docket4x2/bincounter/emap.py` implements the map on runs and checks it against the machine
on 3,000 random run lists (1,332 next, 1,378 halt, 290 closed): no mismatch [ran].

## 3. The abstract machine and its measure [hand, ran]

**What a run list becomes.** After the first carry, read from the left, the tape is
`P · T · R`: a prefix `P` the carry has not reached yet, the top `T` (the leftmost run ever
changed) and a region `R` of short runs. Tracking the region over 20,000 random starts, its
runs are only `2` (either gap), `4` and `6` (gap ≥ 2 after each) [ran]. Read as tokens, each
with the gap before it:

- `Z` = `11011` (a 0 digit), `O` = `111111` (a 1 digit),
- `W` = `11` with a gap ≥ 2 before it (a lone 2 that will turn into a 4),
- `B` = `1111` (a blocker: the carry halts on it).

There is also an optional `L`, a lone `2` one cell after `T`. So the state is
`S = (P, T, L, R, a)`, where `a` is the gap before the accumulator.

**The transitions** (every gap right of the bounce gains a cell, and so does `a`):
1. **Region step.** The rightmost non-`O` token is `Z` → `O`, `W(g)` → `B(g−1)`, or `B` →
   halt; the `O`s right of it become `Z` (gap + 1). This is a binary increment with
   `Z, W = 0` and `O, B = 1`.
2. **`L` absorbed.** With `R` all `O`: `T += 4`, `L` cleared, `O` → `Z`.
3. **Carry into `T`, then `P`.** With `R` all `O` and no `L`, the runs `T, P` from the
   right: `≡0` pass, `≡1` halts, and none left means closed. A `3j + 2` bounces:
   - case A, gap 1 before it: the run before gets `+4` and becomes the new top;
   - case B, gap ≥ 2: the gap loses a cell and a new top `4` is inserted;
   - ext: it was the first run.
   The new region is the `j` 2s next to the new top (`L` if `j` is odd, then `Z`s), then each
   passed run `3m` as a block of `m` 2s (`W` first if `m` is odd), then the old region as `Z`s.

**The measure** is lexicographic: `(|P| + 1, κ, 2^|R| − 1 − value(R))`.
- `κ = 2 · gap before T + [L]`.
- When `P` is empty, `κ = φ(T, L)`, with `φ(T≡2, 0) = 1 + 2[j odd]`,
  `φ(T≡1, 1) = 2 + 2[(T+2)/3 odd]`, `φ(·, 1) = 1` otherwise and `0` otherwise.

Each transition lowers it:
- region steps lower the counter;
- absorbing `L` lowers `κ`;
- case B at `T` lowers the gap;
- every other carry into `T`/`P` shortens `P · T`;
- the three first-run cases are handled by `φ`.

`absm.py` checks `E(real(S)) = real(step(S))` and the fall of the measure at every step, from
every run list with up to 3 runs (`r ≤ 12`, `s ≤ 3`, 47,988 starts) and from 25,000 random
ones up to 9 runs: no mismatch, no step without a fall [ran]. One random start ran past
10^6 steps (it is exponential: `k` fuel runs `7` with gap 2 give `4^k`-ish steps).

## 4. Frontier configurations to the standard form [hand]

`G(w, Y)` is the glider configuration: `C` on the head of `w` (`w` read leftward), with `1 0 Y`
to its right. The trail `Y` is a word over `a = 1` and `b = 110`. One step of the glider:
- crossing a blank adds `a`;
- passing `3m` (and consuming the next blank) adds `a b^m`;
- `3m+1` halts;
- `3j+2` bounces into a D-sweep.

The sweep keeps every `b` (`110 → 110`) and erases every `a`.

At the right blank (memory `(0, 0)`) one more rewrite and a turn give `G(1 · l, [a])`.
- If the trail's second-to-last piece is `b`, the new glider is on a `3`-run: the **standard
  form** `G(1^3 0 …, [a])`.
- If it is `a`, the glider is on a `1`-run and halts at once.
- If the trail is just `[a]` and `j ≥ 1` it is standard; `j = 0` gives a `5`-run, which is
  standard or halts after one more step.

From the frontier:
- `A` halts;
- `B` and `C` (with `1` to the left) and `D` with memory `(1, 1)` start a walk in `A`, which
  halts or becomes `G(v, b^m a a a)`, which halts after its bounce;
- `D` with memory `(0,0)`, `(0,1)`, `(1,0)` and `C` with `0` to the left reach
  `G(w, [a])` for some `w`.

`initphase.py 12`: every frontier configuration with `|L| ≤ 12` reaches the standard form,
halts or closes within 7 frontier visits [ran].

## 5. The Lean proof [lean]

`lean/Decidability/M4N2/Counters/BinCounter.lean` (about 1,600 lines; `lake build
BinCounterBatch`, 17 jobs, 1.8 s wall, 0.76 GB peak on an M5 Max once `Utmost.Cell` is built).
`decided : MachineDecidedBy (TM.ofCode 4 2 70573111) decider`, axioms `[propext, Quot.sound]`.
It follows §1–§4 closely; what the Lean adds or changes:

- **Certificate.** The emitted rank (§0) with the exempt `ABCD:.*[0]`, so `hE` is: every
  configuration on a blank with only blanks to its right settles (`frontier`). The right
  half-tape is turned into `zeros k` by `blank_of_classR`, as in Kind2.
- **Moves.** Every short move is `rch_run k (by cases … <;> rfl)` and is stated with `hd0` and
  `tail`, so the far ends of both half-tapes need no padding. The two places that need explicit
  cells use `Config.Same` (`reaches_settled_congr`): the frontier's left half-tape padded with two
  blanks, and blanks after a glider's trail (`settles_G_zeros`).
- **Abstract state.** `St = (a, R, L, TP, z)`: `a` blanks after the accumulator, the region `R`
  as `(token, gap)` pairs, the lone `2` as a flag, the top and the prefix `TP` as `(run, gap)`
  pairs with the last gap 0 (`Canon`), `z` trailing blanks. `realW` spells it out. Three
  theorems take one step each (`regionStep`, `lStep`, `carryStep`) from `stdCycle`, `stdHalt`
  and `stdClosed`; the word algebra is `swoShift` (what the sweep leaves of passed runs is a
  blank and then tokens: `blockTok`) and `jblock'` (the bounce's `j` 2s are `z` tokens and `L`
  if `j` is odd).
- **Measure.** `mu S = (|TP|, κ, comp R)` with `comp` the complement of the counter read as
  binary, least significant digit first, `z`/`w` = 1. `lexInd` is a three-deep
  `Nat.strongRecOn`. The case analysis in `carryStep` matches §3: the top's length falls
  in case A and whenever runs were passed; otherwise κ falls (case B: the gap; the last run
  growing to `1111`: `phi`).
- **Entry.** `decomp` splits any tape into blanks, canonical runs and blanks; `stdSettles` is
  `main` on `⟨a, [], false, TP, z⟩`, or `cycleClosed` if the tape is blank.
- **Frontier.** `trailSettles x` (strong induction on the glider's tape length) covers a
  glider whose trail ends in `x a`; `freshSettles` a glider with trail `a`, including the
  bounce on a lone `2` that makes a run of `5 + r'`; `aWalk` the walk in `A`; `frontier2` the
  four states by the two cells to the left.

Dead ends in the Lean, for the record: `rw` through the `zeros`/`ones` abbreviations needs
`show` to the `List.replicate` form first (hence `ones_snoc`, `zeros_snoc`); left-nested
appends from `wrd3 ps ++ v` fought every lemma until `wrd3`, `tr`, `swo` were made
right-nested with `wrd3_cons_append`; `nomatch h, x` inside an anonymous constructor parses
as a two-discriminant `nomatch`, so it needs parentheses.

## 6. The family `1LA0LB_?LC0RD_?LA---_0RB1RD`: a first look [ran, open]

The three holes (codes 3,746,295,269 / 3,757,614,821 / 3,757,654,125; AT, AT, A in
`4x2-aside-exempt.tsv`, each with a right-exempt rank). Their evtc closed set is the single
pattern `A:[0].*` (`A` walking left on blanks, writing `1`s). Scripts:
`decidability/docket4x2/nested/frontier.py` (right-frontier visits from one start) and
`nested/worst.py` (the worst starts over all left words up to length `L`).

- Over all left words of length ≤ 10 and all four states (8,188 starts), all three members halt
  on 4,279 and close on 3,909, the same split for each member. The longest runs:
  - `0LC…1LA` (AT): 45 frontier visits, 315 steps (`C`, left `1111111100`);
  - `1LC…0LA` (AT): 58 visits, 1,659 steps;
  - `1LC…1LA` (A): 683 visits, 187,795 steps (`C`, left `1^10`).
- In the A member, from `C` on `1^n` the frontier is visited alternately in `D` and `B`. Each
  `D` visit leaves the far right a tail `1001001…001` that gains a `001` per visit. To its left,
  the original block of `1`s is worn down in a binary-looking pattern (`1111000110001…`).
  `1^10` gives 341 `D` visits before it closes, about `2^10/3`. So this looks like a counter
  running down, with a unary log of its steps on the right: that is the "nested counter".
- In the first AT member, the visits come in triples `D, B, C`, and the left blocks shrink
  toward the right.

Nothing here is checked by hand yet. A next step would be the macro rule of one `D`-to-`D`
visit in the A member, written small and checked against `frontier.py`, as §1–§2 were for the
counter above.
