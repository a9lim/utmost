# (4, 2): family 2, translated cyclers behind short transients (2026-12-29)

The family2 lane. Targets: family 2 of `docs/STATUS.md`'s "The 26 outside that
group" (`4x2-triage.md`'s tables): T24 `1LB---_1LC0RD_0LB1LA_1RB0RB`, T19
`1LA0RB_1LC1RA_0LD---_0RA0LC`, T20 `1LA0RB_1LC1RA_0LD---_1LA0LC`, T9
`0LA1LB_0LC---_1LA0RD_1RC0RC`, T2 `---0LB_1RC0LC_1LA0RD_1LB1RD`. Output goes to
`lean/CyclersBatch.lean`, modules under `lean/Decidability/M4N2/Cyclers/`,
rows in `../data/4x2-cyclers-proved.tsv`. Scratch scripts are in the lane's
scratchpad (`family2/`).

Marks: [ran], [hand], [read], [lean], [open], [dead].

## Collatz watch

Nothing yet.

## Log

### 1. The learnt sets don't hold the cyclers, so family 2's `hE` is false as triaged [ran]

The triage's reduction (`4x2-triage.md`, "Learnt closed sets") was: `utmost rank`'s own learnt
set (span-6 audit) ranks each of T9, T19, T20, T24 with the right frontier exempt, so each is
a rank plus `hE`. The premise left open was whether the learnt set holds the long cyclers. It
doesn't, on any of the four. `mitm.py LEAN MACHINE visits L` (scratchpad) reads the emitted
`machineClosed` and `machineExempt`, runs every exempt configuration with an `L`-cell left word,
and checks membership the way Lean's `Mitm.inN` does (left word folded from the far end):

| | exempt | `L` = 10 | 12 | 14 |
|---|---|---|---|---|
| T9, learnt `alternate-left-2` (9 x 2 sides) | `C:.*[0]` (narrowest) | 0 | 14 | 87 |
| T24, learnt `patched-2` (43 x 29) | `ABCD:.*[0]` | 92 | 769 | 4,914 |
| T19, learnt `patched-2` (18 x 7) | `ABCD:.*[0]` | 60 | 429 | 2,445 |
| T20, learnt `patched-2` (19 x 5) | `ABCD:.*[0]` | 52 | 418 | 2,517 |

(the count of exempt starts that come back to the exemption more than 200 times without entering
the set). They are the translated cyclers with junk beyond what the cycler reads. On T9,
`C:111101010100[0]` becomes `C: 1^3 (010)^k (10)^4 0 [0]`, one more `010` every 41 steps, and the
learnt left automaton sinks on the leading `111`; evtc's `C:.*101010100[0]` holds it at once.
A learnt set is built from span-6 starts with clean far ends, so its side automata read the
whole half-tape and reject what they haven't seen. evtc's patterns start with `.*` and hold a
cycler whatever lies beyond what it reads. So each of the four needs evtc's set (or one like
it) under its rank, and over evtc alone none of them ranks even with both frontiers exempt
(`4x2-aside-exempt.tsv`: 23 to 37 left).

Tool added: `UTMOST_RANK_JOIN` in `src/rank_cmd.rs`. With `--closed` given, each learnt
candidate is joined to the given set (`decide::union`; a union of closed sets is closed),
`UTMOST_RANK_JOIN=1` for every candidate or `=alternate-left-2` for one by name. On T9,
evtc joined to `alternate-left-2` (70 x 19 sides) with `C:.*[0]` exempt leaves 33, the same
33 as evtc alone: `B:w[0]101`, `D:w[0]101`, `D:w[1]101` with `w` in `1(0|10|100)*`, the right
walk's last steps before the frontier.
