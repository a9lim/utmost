# (4, 2): the last two "no evtc closed set" bouncers (bouncers4 lane, 2026-12-29)

The sibling `0LA1LB_1RC0LA_0LA0RD_1RB---` (`4x2-bouncers3.md` §3) and S3
`---1LB_1RC1LC_0LA1RD_1RB0RB` (`4x2-seas3.md` §4-6). Both have an exempt rank and a
termination measure checked by simulation; what is open is the nested rescan inside one bounce.
Targets: `lean/Decidability/M4N2/Bouncers/B2.lean` (the sibling) and
`lean/Decidability/M4N2/Seas/S3.lean`.

Marks: [ran], [hand], [read], [lean], [open], [dead].
Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/b4/`.

## Collatz watch

Nothing yet.

## 1. The sibling: sweeps as tokens [hand]

`A`: 0 → 0LA, 1 → 1LB. `B`: 0 → 1RC, 1 → 0LA. `C`: 0 → 0LA, 1 → 0RD. `D`: 0 → 1RB, 1 halts.

- **Right sweep.** `B` moving right always has the buffer `0 1` behind it (tape order). It reads
  tokens: `1` (a slip, `01·1 → 1·01`), `010` (`01·010 → 011·01`), `011` (halt), `00` (turn:
  `01·00 → 0010`, and `A` starts left of the buffer). So in tape order the sweep's output is a
  word over `1` and `011`, then the buffer.
- **Left sweep.** `A` reads leftward: `0` passes, `11` becomes `01` (tape order), and `0 1`
  (nearest first `1 0`) launches: `010 → 1·01` with `B` two cells right of the kept 1, in the
  right-sweep form again (`D` reads the next cell, always a 0 here, since the left sweep's
  output is over `0` and `01`).
- **The frontier.** `A` reaching the blank end is marked; `B` reaching it (an unpaired 1 as the
  last cell) is the next frontier visit.

## 2. The sibling: one bounce is a recursion with two outcomes [hand, ran]

**Events.** Call `▲` the machine in `B` on a 0 cell. Every step of a bounce is one of seven
rewrites of the tape word (cells in tape order, `x◄` meaning `A` on the cell `x`):

    ▲100 → 101▲     ▲101 → 1▲10     ▲11 → halt     1▲0 → ◄010
    0◄ → ◄0         11◄ → ◄01       01◄ → ▲1

(the eighth, `0▲0 → ▲10`, only at the frontier). `scratchpad/b4/g1.py` against the machine
on every tape to 15 cells: identical.

**A `▲` is a virtual frontier.** `B` on a 0 at cell `v` never reads left of `v` until the left
sweep comes back to `v`, and it comes back in one of two ways: `A` on `v` (which holds the 1 that
`B` wrote), or `A` on `v - 1` with `v` erased (`B` paired it with a 1 above). So a `▲` returns a
word `W`, the cells from `v` on, with `W` starting with 1 in the first case and 0 in the second,
or halts. Writing `VB r` for the return of `▲` with the cells `r` to its right:

    VB (0 :: r)      = 1 :: 0 :: r
    VB (1 :: 1 :: r) = halt
    VB (1 0 1 r)     = flip (VB (1 0 r))
    VB (1 0 0 r)     = let W = VB r; if W starts with 1 then 1 0 0 W else flip (VB (1 :: W))

with `flip W = (1 - head W) :: W`. (`▲100 → 101▲` makes a `▲` three cells right, `▲101 → 1▲10`
one cell right; what each does after its return is the left sweep through the cells the rewrite
wrote.) At the frontier the next visit is `B` on `VB r` if it starts with 1, `A` (marked) if
it starts with 0. `scratchpad/b4/vbrec.py` against the machine on every tape to 18 cells
(262,144): identical.

**In gaps.** Both kinds of return are tow words: `W = tow g'` (kind i) or `0 :: tow g'`
(kind ii). With `inc (b :: g) = (b + 1) :: g`, `inc [] = []`:

    B []            = (i, [2])
    B (0 :: g)      = halt
    B ((a+3) :: g)  = (i, 2 :: (a+1) :: g)
    B (2 :: g)      = match B g: (i, g*) → (i, 2 :: g*);  (ii, g*) → 1 ⊕ B (inc g*)
    B (1 :: g)      = flip (B (inc g))

where `flip (i, g) = (ii, g)`, `flip (ii, g) = (i, 1 :: g)`, `1 ⊕ (k, g) = (k, 1 :: g)`
(`scratchpad/b4/brec.py`, against `vbrec.py` on every gap list to 8 gaps of 0-5: 2,015,539,
identical). So a bounce is `B` from `B` at the frontier on `tow g`: kind i is the next frontier
visit on `tow g'`, kind ii is `A` at the frontier. The "nested sweeps" are the two calls in
`B (2 :: g)`; the third level of `4x2-bouncers3.md` §3.4 is just the recursion going on.

## 3. The sibling: the measure from the recursion [hand]

Two facts about `B`, each by induction along the recursion, give everything:

- **(N)** the output never has more zero gaps than the input (`inc` only turns a 0 into a 1);
- **(A2)** if the first gap is at least 2 and the return is of kind ii, a zero gap was lost.
  (`B (2 :: g)` of kind ii is `1 ⊕ B (inc g*)` of kind ii: `inc g*` starts with 1 when `g*`
  started with 0, which loses that zero, and otherwise starts with at least 2, the induction.)

From these, with `g = 2^p h`, `h` not starting with 2:

- `h = 0 :: _`: halts (`B (2 :: g)` halts when `B g` does).
- `h = (a+3) :: T` (gap regime): `B g = (i, 2^(p+1) (a+1) T)`, exactly.
- `h = 1 :: T` (wall regime): `B (1 :: T) = flip (B (inc T))` is of kind i only if
  `B (inc T)` is of kind ii, and `inc T` starts with at least 2 or lost a zero: so by (A2) kind i
  at `p = 0` always loses a zero. For `p ≥ 1`, by induction on `p` with the two branches of
  `B (2 :: _)`: the return is a halt, kind ii (`A` at the frontier, marked), a lost zero, or
  kind i on `2^j 1 X` with `j < p` (the branch through `1 ⊕` gives `j = 0`).

So `(number of 11s, [h starts with ≥ 3], Σh or p)` falls, as `4x2-bouncers3.md` §3.3 measured.
The recursion's own termination is by the length of the gap list: kind i returns at most one
gap more than its input, kind ii none more, so `inc g*` in `B (2 :: g)` is shorter than `2 :: g`.
That is the bound the Lean induction needs, and it holds on tapes with no `11` too, where the
tape can grow at the blank end.

## 4. The sibling closed in Lean [lean]

`lean/Decidability/M4N2/Bouncers/B2.lean` (about 870 lines, 50 of them the emitted rank, which
is the plain exempt rank of `4x2-bouncers3.md` §3.1, reproduced byte for byte), in its own root
`Bouncers2Batch` (`lean/Bouncers2Batch.lean`, a `lean_lib` in `lean/lakefile.toml`), row in
`decidability/data/4x2-bouncers-proved.tsv`. `decided : MachineDecidedBy (TM.ofCode 4 2 673103202)
decider` on `[propext, Quot.sound]`; `code_eq : machine.code = 673103202` by `decide +kernel`.
`lockf -k .git/heavy-build.lock lake build Bouncers2Batch`: 17 jobs, B2 in 18 s, 19 s wall, peak
RSS 4.4 GB.

- `vb`: the machine follows `BR`, by induction on the length of the gap list, each case a chain
  of backward moves (`mA0` … `mD0`); `br_len` bounds the second call of `BR.twoII`.
- `br_N`, `br_A2`, `br_one_lost`, `br_wall`, `br_gap`, `br_halt`: the measure facts of §3, by
  induction on `BR` (with inversion lemmas `br_*_inv`, since a constructor's output is `oneO o`
  or `flipO o`).
- `bf_all`: strong induction on the zero gaps, then the wall regime by induction on `p`, then the
  gap regime on `mu` (B1's skip-the-2s cells).
- `df`: `D` at the frontier is `B` on a 0 one cell in (left `[1]`), whose two returns are `A` and
  `B` at the frontier, or one step from them.

It compiled on the third try; the errors were a missing `twoN` case and two `decide`s whose
expected type had a free variable.

## 5. S3 `---1LB_1RC1LC_0LA1RD_1RB0RB`: the left pass is a recursion too [ran]

The sibling's frame carries over, mirrored. `A` on a cell `v` starts a left pass that stays at or
left of `v` until it first crosses to `v + 1`; it crosses in state `B` or `D`. In the cells
`L` at and left of `v`, nearest first, the return `F L` is (`docket4x2/bouncers4/s3/frec.py`):

    F (0 :: _)        = halt
    F (1 :: 0 :: r)   = (D, 1 1 r)                       -- T3, the turn
    F (1 1 0 r)       = match F r: (B, M) → (B, 0 1 1 M)  -- T1 passed in B
                                   (D, M) → t2 (F (1 :: M))   -- T1 in D: the rescan
    F (1 1 1 r)       = t2 (F (1 :: r))                   -- T2
    t2 (D, M) = (B, 0 1 M),  t2 (B, M) = (D, 1 1 M)

It matches the machine on all 524,287 lists to 18 cells. It terminates by length: a return
is at most one cell longer than its input (the turn can write a 1 on the blank), so the
rescan `F (1 :: M)` in the T1 case is on `|r| + 2 < |L|` cells. A `B` return always leaves
`0` on `v` and a `D` return `1 1` on `v, v - 1`.

**The frontier.** From the exempt visit `B⟨1110 :: X, 0, []⟩` the right turn (11 steps) puts
`A` on `X`'s first cell with `R0 = 0 1 1 0 1 0` to its right. The visit is then one of:

- `F X = (B, out)`: the next visit is exempt, `X' = 1 1 ++ out`;
- `F X = (D, 1 1 M)`, `F (1 :: 1 1 M) = (D, N)`: exempt, `X' = 1 :: N`;
- `F X = (D, 1 1 M)`, `F (1 :: 1 1 M) = (B, N)`: the TC-shaped visit `B⟨0 1 1 1 0 …, 0, []⟩`
  (`N` starts with `0`), which enters the hand closed set at the next step;
- a halt.

Checked against the machine on every `X` to 15 cells (32,767: all agree, `top.py`/`orbit.py`).
`F`'s output lines up with its input cell for cell, and the frontier moves right by 2 cells per
bounce.

**The body drops out.** A `B` return passes each body block `110` unchanged (`F (110 r)` with
`F r = (B, M)` is `(B, 011 M)`), so with `X = (110)^k V` the next junk word depends on `V` alone:
`V' = M.tail` if `F V = (B, M)`, and `V' = 1110 N.tail` (the next bounce takes it to `111 N.tail`)
if `F V = (D, 11 M)` and `F (1 :: M) = (B, N)`; otherwise closed or a halt. The body gains a block
per bounce in the first case. After at most two bounces `X` starts with `110`, and on wall
words (`V = 111 …`) the second case never occurs (it closes).

**Runs.** `F (1^m 0 r)`: odd `m` never reads `r`, and gives `(D, 11 (0111)^i r)` for `m = 4i + 1`
and `(B, 0111 (0111)^i r)` for `m = 4i + 3`. Even `m` reads on through `F (110 r)`, and an even
run followed by `00` halts. So a left pass runs through even runs and turns at the first odd
one, and a rescan `F (1 :: M)` reads past the region it rescans only when `M` starts with `1`,
which happens when the run it starts on is a single `1` (`m = 1`).

**What falls.** `V'[j]` sits on the same cell as `V[j + 1]`: the near end loses one cell per
bounce, and the length grows only when a pass reaches the blank past the far end and turns there
(`ext`, `|V'| = |V| − 1 + ext`). Along any orbit of a wall word to 17 cells the extensions total
at most 3, and the orbit is at most `|V| − 4` bounces long (`ext.py`). An LP over run features
(`lp.py`, `lp2.py`) gives the lexicographic measure

    ( |V| + [V ends in 0 1],  length of V's first run )

which falls at every bounce on all wall words to 18 cells and 120,000 random words of 10-60
cells, 138,163 bounces, 0 failures (`lexval.py`). The `[ends in 01]` credit is what pays for
an extension: a pass turns on the blank only after a single `1` at the far end.

## 6. S3 closed in Lean [lean]

`lean/Decidability/M4N2/Seas/S3.lean`, in `SeasBatch` (row in `4x2-seas-proved.tsv`).

**Certificate.** The hand closed set alone (`--sweep`, or without it) has no rank. With the
stretch sides it does. By variant: `b1.1.2.f` is 41 × 21, 253 KB; `b1.1.3.f` 41 × 23, 267 KB;
`1.2.f` 40 × 26, 490 KB; `1.3.f` 43 × 28, 426 KB; `b011.1.2.f` 53 × 33, 1.1 MB; and
`b011.1.3.f` has no rank. `b1.1.2.f` is the one used (`emit.py` HOLES `S3`). On its own, its
two `decide +kernel` checks take 56 s and peak at 12.7 GB RSS. The only exempt left classes
are `1 1 1 0 1 …` (nearest first; `ex5` by `decide +kernel` over 41 × 2^5), with `B`, a blank
head and a blank right.

**The recursion as a relation.** `FR L s out` has six constructors: `t3`, `t2B`/`t2D`, `t1B`,
and `t1DB`/`t1DD`, the last two carrying the inner return and the rescan. `lp` is the cell
lemma, `A` on `L` in continuation form `(∀ out, FR L true out → KB out R) → (∀ out, FR L false
out → KD out R) → G 0 …`, by induction on a fuel bound on `|L|`. The one subtle case is the
`T1` met in `D`. When the inner call turned at once (`r = 1 0 r1`), the rescan reads
`1 1 1 r1` and the induction covers it. When the inner call met a `T2` or `T1` first, its
return starts `1 1 0` (`fr_D11`), and the rescan is a `T2` followed by the turn, which no
induction is needed for (it lies outside the bound, since `1 :: M` can be longer than `L`).
`cases` on `FR` with literal list indices works directly. The remaining impossible case
(`t3` against a `1` head) needs `absurd (show (1 : Sym) = 0 from h)`.

**The measure.** Here `e01` is 1 when a list ends `0 1`. `fr_Q`, by induction on `FR`, is
`|out| + e01 out ≤ |L| + e01 L + 1`. In the rescan cases it splits as in `lp`: turned at once
uses ih2 and `e01` bookkeeping; a `T2` first goes to `no_D_after` (`t1DB`) or to
`fr_1110B` plus ih1 (`t1DD`). The measure is `mu v = 2 (|v| + 3 + e01 (111v)) + hd v`.
`wall_step` gives `mu` a strict drop on every bounce of a wall word with nonempty `v`:
`v = 0 v1` gives `v' = v1`; `v = 1 v1` gives `v' = 0 N'` and uses `fr_Q`. The body is
transparent (`body`), so `wall` holds for every `k` at once, by strong induction on `mu`.
`fr11` splits `X = (110)^k V` (`split110`). In the non-wall cases `V = 1 0 …` takes one bounce
into `wall`, and the rest halt (`body_none`, `fr_11`) or close.

**Build.** `lockf -k .git/heavy-build.lock lake build SeasBatch`: 20 jobs, with S1, S2 and S4
replayed and S3 built in 67 s (67.6 s wall), peak RSS 12.7 GB, nearly all of it the two
certificate checks. `#print axioms … S3.decided` gives `[propext, Quot.sound]`. The hand part,
about 600 lines, type-checks in about 3 s with the rank checks stubbed. The module is 289 KB,
of which 253 KB is the certificate.
