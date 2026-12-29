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
