# (4, 2): group N's non-bouncers (2026-12-28)

The slice: of the 110 N holes left in `../data/4x2-holes-left.tsv`, the
machines that halt from everywhere, the translated cyclers, and the few left
unresolved by the N lane's survey (`4x2-neither.md` §1). The bouncers are the
bouncer lane's.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean.
Scripts: `../docket4x2/` under `ev*` names. Scratch: the session scratchpad,
`ev/`.

## Log

### 0. Start

- 110 N holes left (group `N` in `4x2-holes-left.tsv`). The N lane's follow-up
  on jobe (`~/scratch/utmost-n/lane`, `ctl3-all.txt`) has, by 20:05, two OKs
  among them (`---1LB_1LC0RD_1LA0LB_1RB1LD`, `---1LB_1LC1RB_1RD0LB_1RA0RC`,
  both with `A:.*11.*[0]`), which land at their fold-in.

### 1. The sort, redone on the 110 [ran]

`evsim.c` (here): random configurations (100 at each of L = 8 to 128, 300,000
steps) and every configuration of 8 cells (30,000 steps), with a sound
translated-cycler check (records beyond the input, same state, cells from the
lowest visited between them to the record equal shifted) and a Brent cycle
check. 13 s on the Mac for all 110. Output `../data/4x2-everywhere-survey.tsv`
(machine, halted, tc, cycled, unresolved, slowest halt, its start, record-time
exponent of the worst unresolved run).

| class | machines |
|---|---|
| every run halted | 18 |
| every run halted or a translated cycler | 33 (one, `1LA0RB_0LC0RA_1LD---_1LB1RD`, also plain cyclers) |
| a few runs unresolved (1 to 9 of 8,692) | 5: slow halters or long transients |
| many unresolved (bouncers, counters) | 54, the bouncer lane's and the counters' |

The five near ones: `---1LB_1LC0LC_0RD1LB_0RA1RD` (1 unresolved; the survey's
1.19M-step halter), `1LA0LB_1LC---_0RD1RD_0LA0RC` (3),
`0LB---_0LC0RD_1RD1LC_1LA1RB` (5), `0LB---_0RC1LC_1RD1LD_1LA0RD` (5, records
quadratic), `0LA1RB_1LC1RC_1RD0LC_0RA---` (9, quadratic).

### 2. The nearest cell is the marker: `--refine 'A:.*1[0]1.*'` [ran]

`---0LB_1LA1LC_1RD0LC_1LA0RC` (halts from everywhere, slowest halt 9,655 from
128 cells) was the N lane's example of a machine whose rank must count between
two markers. Its runs are a bouncer inside an alternating `(10)^k` stretch that
widens until it eats the left word. The walls of an alternating stretch are
two equal neighbours, so the side automata need only know the nearest cell of
the half-tape beyond the cell they read. `'A:.*1[0]1.*'` gives exactly that on
both sides (2 x 2 side states), and the rank search finds a rank in 1.3 s
(8 levels, dimensions [1,2,3,3,1,2,1,2]). `'A:.*(00|11)(10)*[0]'` (the wall
spelled out) does not (78 transitions left).
