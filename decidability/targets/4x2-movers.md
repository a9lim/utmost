# (4, 2): the period-2 defect movers (2026-12-28)

The movers lane. The defects lane (`4x2-defects.md` §1, §7) left five
group-N holes closest to a rank, which its period-2 frame patterns (`Z2`,
`WP`, `Z2W`) don't close:

| name | machine | left (defects lane) |
|---|---|---|
| M2 | `---1LB_1RC0LD_1LD0RB_0LA0LC` (defects' machine 2, halters' H3) | 146 |
| M3' | `---0LB_1RC1LD_1LA0RB_1RC1LC` | 140 |
| M1 | `---0LB_1LC1LB_1RD0RA_1LB0RC` (defects' machine 1, halters' H1) | 194 |
| M4' | `0LA1LB_1RC1LA_1RD0RB_1LB---` | 103 |
| M5' | `0LA1LB_1RC1LA_1RD0RB_1RA---` | 103 |

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean],
[open], [dead]. Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/movers/`.

## Log

### 1. M2 in raw coordinates: two sweeps that stop at walls [hand] [ran]

`---1LB_1RC0LD_1LD0RB_0LA0LC`. A *wall* is two equal neighbouring cells.

- Right sweep, `B`/`C`: `B` expects 0, `C` expects 1, each flips its cell
  (`B0: 1RC`, `C1: 0RB`). So it runs over an alternating stretch and stops
  at the first wall.
- Left sweep, `D`/`C`: `D` expects 1, `C` expects 0, each flips (`D1: 0LC`,
  `C0: 1LD`). It also stops at the first wall. `B` in the right sweep sits on
  the same parity as `D` in the left sweep, so the stretch the right sweep
  leaves is the one the left sweep expects.
- Left turns: `C` reads 1 at `p` (`C1: 0RB`): `p` is flipped and joins the
  block (eats 1). `D` reads 0 at `p` (`D0: 0LA`): `A` at `p-1` halts on 0;
  on 1, `B` at `p-2` either turns (`B0`, eats 3) or, on 1, writes 0 and the
  left sweep goes on from `D` at `p-3`.
- Right turns: `C` reads 0 at `q` (`C0: 1LD`, call it R1): `q` joins the
  block; in the blank this is the growth by 2 a round. `B` reads 1 at `q`
  (`B1: 0LD`, R2): a 10-step dance (`D A B C B C D C D C`) after which the
  block is `[q-3, q]`, `B`'s parity has flipped, and the old block, left of
  `q-4`, is junk on the left that later left turns eat.
- The defects lane's glider (`C:11[0]01...`, period 15, shift +1) is R2 at
  `q`, `q+1`, `q+2`, ... into a run of 1s, which it turns into 0s behind it.
  At the end of the run it meets the blank and halts on those 0s.

So the termination argument is the usual one for a sweeper with junk on both
sides: right junk falls at R2 and at R1 short of the blank, left junk falls
at every left turn and rises only at R2.

### 2. A wall count that only `B1` raises [hand]

Give each class a virtual head value `v(q, s)`: 0 for `B` and `D`, 1 for `C`
and `A` (for a left move it is the value written, for a right move the value
read). Let `R_w` be the number of walls in `v, c_{h+1}, c_{h+2}, ...` up to
the last nonblank cell. Over every transition of M2:

- right moves (`B0`, `C1`) change `R_w` by `[v' = c_2] - [v = c_1] - [c_1 = c_2]`,
  which is 0 or -2 (-2 when the sweep runs into a wall pair);
- left moves change it by `[v' = w]`, which is 1 for `B1` and 0 for the others.

So `R_w` rises by exactly 1 at `B1` (R2) and nowhere else, falls by 2 in the
glider's next period, and nets -1 a period. The same trick with a left virtual
value `u(q, s)` for the nearest left wall fails at `A1 -> B0` (the 3-cell left
turn) and `C1 -> B1` (the start of R2): the position of the nearest wall is
a coarser thing than the count.

### 3. Side question: why the class run skips two DefectBatch certificates [ran] [read]

`utmost rank 4 2 --certs F --no-search` walks the Rust enumerator
(`src/enumerate.rs`), whose orbit representative is the lexicographically
least table (cells row-major, code `1 + (2·write + [R])·m + next`, halt 0),
and looks a certificate up by `Table::index()` of that table. The holes list
(`4x2-holes.tsv`) is in the Lean walk's representatives (`lean/Enum.lean`,
`enum plan 4`), which mostly agree and here don't:

| as listed (Lean walk) | Rust's least table of the orbit |
|---|---|
| `1LB---_0RC1LD_0LA1RB_1LC0RC` | `0LB1RC_0RD1LA_1RB0LB_1RA---` (mirror, relabel) |
| `1LB---_1LC1RD_1LA0RC_0LC0RB` | `0LB0RC_1LD0RB_1LB1RA_1LC---` (mirror, relabel) |

Each has a 0-writing left move on a 0 somewhere (`C0 = 0LA`, `D0 = 0LC`),
which relabelled to `A0` gives code 2 against `1LB`'s 10. The Rust checker
says so itself: `utmost rank 4 2 --proved P` on those lines prints "is not the
least machine of its orbit; its theorem is not used" for these two and not for
`1LB---_1LC0RD_1LA1LD_1RB0RB`, which is least. So nothing fails silently; the
class run never visits the tables the certificates are for. The split form
takes certificates as given, and `enum emit` files a table with what is on
file "for it or for any machine of its orbit", writing the symmetry into the
row (`via`), so the fold-in sees both. Any check that goes through the Rust
class run, `--proved` included, drops these two (and any other hole whose
listed form is not Rust-least); `canon.py` in the scratch lists the orbit
minimum of a machine.

### 4. Machine 2 is closed by the halters lane; frontier exemptions on the other three [ran]

Machine 2 (`---1LB_1RC0LD_1LD0RB_0LA0LC`, the halters lane's H3) is decided and
kernel-checked on the halters branch (`HaltersBatch`, `worktree-agent-a2a4a1d3b37ede77e`
ae57573): `utmost rank SPEC --sweep --exempt 'C:[0].*'` ranks in 7 levels over 2x1
side states (reproduced here, 0.6 s), and `C:[0].*` (C on a blank, blank to its left)
halts in 3 steps whatever the right half holds, by `rfl` on three tape shapes. It
leaves this lane's list; machine 1 (H1) stays with the halters lane. One read of
why it suffices, from the left-end counts: over every start of up to 12 cells, the
left end is lengthened at most 4 times a run, always by `B` (9+ steps before the
halt) or `C` (2 steps before), and the `C` writes are the last thing a run does.

The three left here all have closed sets (non-halting runs: `A` walking left on
blanks in the two `0LA1LB_...`, a left-growing run in `---0LB_...`). With frontier
classes exempt, each ranks at once (`--sweep`, `--threads 1`):

| machine | exemption that ranks | levels | exempt starts (span 6) |
|---|---|---|---|
| `---0LB_1RC1LD_1LA0RB_1RC1LC` | `B:.*10[0]` (smallest found) | 8 | 3 halt (slowest 34), 5 enter the set (longest 165) |
| | `C:.*1[0]`, `B:.*0[0]`, `C:.*01[0]` also work; `C:.*0[0]` (halts in 2) does not | 8-9 | |
| | left frontier `ABCD:[0].*` alone: 37 left | | |
| `0LA1LB_1RC1LA_1RD0RB_1LB---` | `B:.*[0]` with `B:[0].*` (either side alone fails: 5 or 11 left; right side `C` or `D` with left `B` also works) | 6 | |
| `0LA1LB_1RC1LA_1RD0RB_1RA---` | `B:.*[0]` with `B:[0].*`; any right state with left `B`, `C` or `D` also works | 6-8 | |

So for all three the obstruction is again the tape-lengthening step. Unlike H3,
the exempt configurations do not settle in a few steps, and on the right the
visits grow with the start: over every start of L cells, the most right-frontier
visits (any state) a halting run makes are, for L = 4, 6, 8, 9,

| | right | left |
|---|---|---|
| `---0LB_...` | 6, 8, 14, 16 | 3, 3, 3, 4 |
| `..._1LB---` | 2, 6, 9, 9 | 2, 3, 4, 4 |
| `..._1RA---` | 3, 8, 12, 12 | 2, 3, 3, 3 |

(`fvis.py` in the scratch, cap 3000). A uniform visit bound, the shape of
`Utmost/Descent.lean` and `ZigzagOne`, is then out for the right side; what the
exemption needs is a count that never rises and falls at each right-frontier
visit with no bound fixed in advance, which joined to the exempt rank is an
ordinary rank over finer automata.

What that count is, for `---0LB_...` [ran] (`atfr.py`, tape at each right-frontier
visit, start `C:10100010[1]`, 308 steps): each right sweep adds two cells, and
the tape settles into `(1110)*110` from the right while the irregular part on the
left (1-runs shorter than 3, 0-gaps longer than 1) is evened out a pass at a time;
1-runs of the left part go 1,1,1 -> 1,1,1,3 -> 1,1,1,2,2 -> 1,1,2,3,2 -> ... ->
3,3,3,3,3,2, and the run halts at the left end once it is all regular. The
left scan (`D1 1LC`, `C0 1LA`, `A1 0LB`, `B1 1LD`) passes over `(1101)*` turning it into
`(1011)*`, a shift of the regular pattern by one cell, so the regular region is
transparent to it. The fuel is the left part's deficit from `(1110)*`, spread over
the whole tape, not a window at the frontier.

### 5. What the exemption leaves to prove, for the two `0LA1LB_...` [ran] [open]

For `0LA1LB_1RC1LA_1RD0RB_1LB---` and `..._1RA---` the exempt set is `B` on a blank
beyond the support, either side. Visits to it per run, over every start of L
cells (`c/ev.c` in the scratch, cap 4000):

| L | 8 | 10 | 12 | 13 |
|---|---|---|---|---|
| `_1LB---`, halting runs (right + left) | 3+3 | 3+5 | 4+5 | 4+5 |
| `_1LB---`, runs past the cap, total | 9 | 10 | 11 | 11 |
| `_1RA---`, halting runs (right + left) | 3+3 | 3+4 | 4+4 | 4+5 |
| `_1RA---`, runs past the cap, total | 8 | 9 | 10 | 10 |

The last visit in a run past the cap comes by step 418, so those runs stop
visiting before they settle in the closed set. The counts creep up with the
number of isolated 1s in the start (worst right starts `B:10001001000[0]`), so they
are probably not uniformly bounded. A count bounded in advance (`Descent.lean`)
would then not do, and what is needed is a potential that never rises and falls
at each visit.

The mechanism, from `atfr.py` on `B:10001001000[0]` (168 steps):
- **Left scan:** `A0 0LA`, `A1 1LB`, `B1 1LA`. It passes through 0s and through even 1-runs.
- **Turn:** at the first odd 1-run it meets (`B0 1RC`), it makes the run even and turns.
- **Regular part:** the tape becomes `(011)*` from the right. All its 1-runs have length 2, so the scan passes through it.
- **Each right-frontier visit:** `B:.*[0]` writes `111` (B, C and D each write a 1), so the tape grows by 3, and one isolated 1 of the left part is absorbed.
- **Counts at the four visits:** the `00` pairs between the outer 1s are 5, 3, 2, 1, and then the run halts at the left end.

The plain rank's stuck transitions (`UTMOST_RANK_DUMP`) are just these:
- the right-frontier steps `B:.*[0] -> C -> D`;
- the left turns `A:..[1] -> B:[0]`;
- `C:..[1] -> B`.

So the class graph closes that loop, while the concrete runs go round it at most once for each isolated 1.

Potentials I tried, by simulation, that fail:
- **The number of `00` pairs between the outer 1s:** rises within sweeps by up to 6, and mostly stays level across a visit.
- **The number of odd 1-runs:** rises by 1 in single steps, changes by ±1 at visits and by -1 to +2 between them.

So the fuel is not a plain count of local patterns. What looks right is the defect's own count: an odd run moving right through `(011)*`, absorbed at the right end. Stating it needs to know where the regular part begins.

LP search (`mvlp.py`, which now takes `--closed`; `closed_line.py` makes the line from the
`--lean` closed set, needed because the Rust search writes no line without a rank):
stuck after 1-2 levels on all three with `nb,n1` / `nb,n2` (29-140 needing).

Status of the three:
- **Reduced:** each is decided given that its exempt set halts or enters the closed set. The `--lean` output of `utmost rank SPEC --sweep --exempt ...` proves this conditional form (`machine_decided_of_exempt`). [ran, not built]
- **Open:** that hypothesis, i.e. finitely many frontier visits, by a potential not bounded in advance. [open]

Exempting only frontier patterns that halt within a few steps without reading
the free half (the halters lane's `haltsoon.py`, w up to 6, 60 steps; 80-94
patterns at once) is not enough on any of the three:
- `_1RA---`: 21 left;
- `_1LB---`: 23 left;
- `---0LB_...`: 132 left.

M5' also ranks with `A:.*[0]` on the right, a step that does not lengthen the tape, together with
`B`, `C` or `D` on the left (7-8 levels). So on the right the step to excuse is the
one after the growth, `D0 1RA` onto the blank, rather than the growth itself.
