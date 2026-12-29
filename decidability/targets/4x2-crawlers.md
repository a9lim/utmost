# (4, 2): the crawlers of triage family 5 (2026-12-29)

One lane of several. Targets, the seven of `4x2-triage.md` family 5, whose
leftover transitions (evtc set, both frontiers exempt) sit at one right-end
word:

| # | machine | group |
|---|---|---|
| T1 | `---0LB_1LC1RD_1LA1LD_1RB0RB` | N |
| T4 | `---0LB_1RC0LD_1LA0RB_1RD0LC` | N |
| T5 | `---0LB_1RC1RD_0RC1RB_1LA0LD` | T |
| T8 | `---1LB_1RC1LD_1RD0RB_0LA0LB` | AT |
| T17 | `1LA0LB_0LC---_0RA1RD_1LD0RC` | T |
| T18 | `1LA0LB_0LC---_0RD0RA_1RC0RC` | T |
| T27 | `1LB---_1RC1LD_0RD0RC_1LA0LB` | N |

Marks: [ran], [hand], [read], [lean], [open], [dead]. Tools in
`../docket4x2/crawlers/`.

## Collatz watch

(none met yet)

## Log

### 1. First pass: plain ranks, and T18 in macro form [ran, hand]

Plain sweep ranks over each machine's evtc set (`../docket4x2/triage/rkd.sh SPEC plain
--sweep --threads 1 --time-limit 60`, no exemption): T18 8 left (2x2 sides), T4 59 (10x8),
T5 59, T8 36 (13x11), T17 122, T1 1,607, T27 1,661. In a sweep rank only the steps before a
turn need a strict level (`rank::sweep_ok`), and that is where the leftovers sit: on T18
they are exactly the zigzag's two inner turns, `B0 -> 0LC` and `C1 -> 0RA`.

Refining T18's sides by windows, the far-end phase mod 2 or 3 or the run residue mod 2
(`../docket4x2/crawlers/sides.py`, `rk.sh`): 16 to 443 left, worse as the automata grow.

**T18 as two modes** [hand, checked by simulation]. `C(p)`: while `c_p = 0`, flip `c_{p+1}`
and `p += 2`; then erase `c_p` and go to `A(p+1)`. `A(p)`: while `c_p = 0`, write 1 and
`p -= 1`; then erase `c_p`, halt if `c_{p-1} = 1`, else `C(p-2)`. (`B` only checks a cell;
`D` is the flip.) The escapes are `C` past the right end and `A` past the left end. A right
pass turns dense stretches (`0111`, `01111`, runs of 1s eaten three cells a cycle,
`111 -> 100`) into sparse ones (`10`, `100`); a left pass turns sparse back into dense.
Both passes are crawls (net drift about 2 cells per 3 rounds right, 4 to 5 a round left),
so in both the sparse form is left of the zigzag and the dense form right of it.

- The exact remaining time (steps to halt or to enter N) has full Hankel rank on T18
  (4, 8, ..., 64 for words to 6 cells; `hankel.py` in the lane scratch): no level computes
  it.
- An LP for a potential over macro rounds of 1,700 sampled runs, with counts of windows of
  1 to 5 cells on each side and a window of up to 9 cells at the head: infeasible, and the
  lexicographic version stalls after one level. The Farkas certificate mixes forward
  rounds of a right pass with rounds of a left pass, whose window counts cancel. So the
  transient is a bouncer whose sweeps are crawls, and a rank needs a level that pays for
  the outer turns, as the triage said of T1.

Worst case over hill-climbed starts (`slowsearch.py`, scratch): T18 276, 538, 996, 1,080
steps at spans 20, 40, 60, 80; T4 311, 818, 1,855, 2,420; T8 216, 731, 975, 1,859.

### 2. Span with a closed set: infeasible over windows [ran, dead so far]

`Utmost/Span.lean` already takes a marked set `N` (its checks skip steps into or out of a
marked class), and a potential that never rises does not have to pay for a bounce, only
for the tape's growth. The span survey's `x` column (farthest a halting run goes past its
word, L = 4 to 10) is small on five of the seven: T18 1, 1, 2, 2; T17 2, 2, 2, 3; T8 3,
4, 5, 5; T4 4, 5, 5, 5; T5 2, 2, 4, 7. `../docket4x2/crawlers/spann.py` is the LP of
`spancert.py` over the product of the evtc set's automata with `sides.py` features, `N`
marked. Infeasible on T18 for `c`, `w1` to `w5`; on T4, T8 and T17 for `c`, `w1` to `w3`.
The slack sits on the steps that lengthen the tape: on T18 `C:..1[1]` stepping right onto
the blank (then `A0 -> 1LA` writes there) and `B:[0]1` stepping left onto it. Something
has to pay for that cell, and what does in the real runs is the junk the bounce eats at
its far turn, which far-end windows cannot tell from processed tape.

