# (4, 2): the "few visits" tier by hand (few lane, 2026-12-29)

The narrow survey (`4x2-narrow.md`, `../data/4x2-narrow-exempt.tsv`) ranked the 66 `hE` holes by
how small their exemption's frontier map looks. This lane takes #1, #4, #5, #9, #11 and #12 of
that list (the easy lane holds #2, #3, #6; m4 held #10) and tries to prove `hE` by hand in Lean:
an emitted exempt rank plus a hand proof that every exempt configuration halts or enters the
closed set, as in `Seas/S1.lean`, `Seas/S4.lean` and `Bouncers/B5.lean`.

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean], [open], [dead].
Scratch tools are in `../docket4x2/few/`.

## Collatz watch

None seen so far.

## Log

Tools (all `../docket4x2/few/`, seconds each): `visits.py` and `longest.py` (visit chains),
`fv.py` (chains of an exemption with evtc's closed set checked at visits, `--rand N` for random
words), `turns.py` (the tape at each head turn), `ones.py`, and per machine `pass12.py`,
`gaps12.py`, `chain12.py` (#12's pass map on gap lists), `m9inv.py`, `m9reg.py` (#9's invariants).

## #12 `0LB---_1LC0RD_1LB0LA_1LC1RB`, exempt `B:.*01[0]`

`A`: 0 → 0LB, 1 halts. `B`: 0 → 1LC, 1 → 0RD. `C`: 0 → 1LB, 1 → 0LA. `D`: 0 → 1LC, 1 → 1RB.
The base rank: 11 levels, 0.12 s over evtc's 26 patterns. `B:.*101[0]` does not rank (28
transitions left), with or without `--refine` [ran].

**The left walk [hand].** From `B` reading leftwards, `00 → 11` (back to `B`), `010 → 100`
(back to `B`), `1` turns (`B1 → 0RD`), `011` halts; off the end of the tape `B`/`C` write 1s
forever (`B:[0].*`, `C:[0].*`, closed). The exempt configuration starts with the token
`010` (blank, then the fixed `1 0`). In gaps (the left word nearest first as
`1 0^g1 1 0^g2 1 …`) the walk passes every even gap and turns at the first odd one; an even gap
followed by a 0-gap halts. Left behind, in tape order from the turn cell `x`:
`0 · 1^(2m_k) · (0 0 1^(2m_j - 1))_{j=k-1..1} · 0 0 1`, with `D` at `x + 1`, where
`g_j = 2m_j` (j < k) and `g_k = 2m_k + 1`.

**The D-walk [hand].** `D1 → 1RB`, `B1 → 0RD`: pairs `11 → 10`. At a group `0 0 1^(2m-1)` it
zigzags (`D0 → 1LC`, `C0 → 1LB`, `B1 → 0RD`, …): the group's first two cells become `1 0`
and `y1 y0` before it `0 0`; the odd run of 1s then sends a new left walk back from its end.

**The pass map in gaps [ran]** (`gaps12.py`, exact over all lists tried):

- `(1, 0, c, R) → (1, c+2, R)`
- `(1, 2j, c, R) → (1, 2, 1^(j-1), c+1, R)`; `(1, 2, …)` is the glider `B:.*100101[0]`
  (closed): each pass moves it one cell right and lengthens the gap behind it.
- `(3, b, R) → (1, b+3, R)`; `(2j+1, b, R) → (1, 3, 1^(j-2), b+1, R)` for `j ≥ 2`.
- `(1, odd, …)` and an even first gap mostly halt or escape, but with more gaps they return
  (`(2, 2, 1, 2) → (1, 3, 2)`, `(1, 5, 1, 4, 1) → (1, 1, 2, 1, 2)`, `(6, 3, 1, 1) → (1, 2, 2, 1, 2)`).
- Every return so far starts `(1, …)`: the head moves one cell right a visit.

**Chains [ran].** Over all gap lists up to 5 gaps of at most 7 and every 18-cell word: at most
three passes, e.g. `(5, 2, 1, 1) → (1, 3, 3, 1, 1) → (1, 1, 2, 1, 2) → (1, 2, 1, 2)` (glider).
Whether three is a bound is [open]; longer lists are running.

## #9 `---1LB_1LC0RD_0LC1LA_0RB1RD`, exempt `B:.*0[0]`

`A`: 0 halts, 1 → 1LB. `B`: 0 → 1LC, 1 → 0RD. `C`: 0 → 0LC, 1 → 1LA. `D`: 0 → 0RB, 1 → 1RD.
The rank over the TSV's closed set `C:[0].*` is tiny: 4 levels, 48 classes, 0.01 s [ran].

**Reading [hand].** Only `B` writes. The `C`-walk goes left over 0s; at a 1 `A` reads the next
cell (0 halts) and `B` the one after: `0 → 1` and `C` goes on (tape `0 1 1 → 1 1 1`), `1 → 0`
and `D` turns right (`1 1 1 → 0 1 1`). So the left material, as tokens `011` = 0 and `111` = 1
with the low digit nearest the head, is a binary number that each `C`-walk decrements. The
`D`-walk goes right over 1s; at `0 z`, `z = 1 → 0` and `D` goes on (a carry), `z = 0 → 1` and
`C` goes back left: a binary counter in alternate cells to the right. A visit is that counter
overflowing onto the blank end, so visits grow like the log of the left number (up to 5 at
16 cells). Gaps between tokens make nested bounded counters.

**Invariants [ran]** (`m9inv.py`, every word up to 15 cells): from an exempt start at `P0`,
every `C`-turn happens left of `P0`; cells at or right of `P0` never hold two adjacent 1s
(1s sit at even offsets only); the tape as a word from the left end, read with the turned cell
counted as already 0, falls lexicographically at every `C`-turn. With the turns left of `P0`
the cells `[lo, P0)` form a number that falls at every turn segment, which bounds the turns,
so this is a measure; proving the invariants by hand is the work [open].

## #4 `1LB---_1LC0LA_1LB0RD_0RB1RC`, exempt `C:.*0101[0]`

`A`: 0 → 1LB, 1 halts. `B`: 0 → 1LC, 1 → 0LA. `C`: 0 → 1LB, 1 → 0RD. `D`: 0 → 0RB, 1 → 1RC.
Left walk from `B`: `00 → 11`, `10 → 01` (reading order), `01` turns (`C1 → 0RD`), `11` halts.
**Chains [ran]:** visits grow with the word (5 on random 40-cell words): a canonical prefix
`1 0 1 0^3 1 0^5 1 (0 1 0 1 0^3 1 0^5 1)*` grows by about half a period a visit and eats the
tail from its near end, the far end untouched until reached. The same shape as S4 (a cluster
that rewrites the junk beyond it): the measure would be the length of the unread tail [open].

## #1 `---0LB_1RC1LC_0RD0LD_1LA1RD`, exempt `B:[0]011.*`

**Chains [ran]:** after the first visit the prefix runs through a fixed sequence
(`0 1^2 0 1^2 0 1 0 1 0 1`, then `0 1^2 0 1^2 0 1^2 0 1 0 1 0 1`, `0 1^3 0 1 0 1 0 1^3 0 1 0 1`,
…) while the tail stays put; up to 5 visits on random 30- to 40-cell words. A counter at the
front that absorbs the tail [open].

## #5 `1LA0LB_1RC0LA_0RD1RA_1RB---`, exempt `B:[0].*`

**Reading [hand].** `B` at `q` on a blank: `00 → 101` (B to q+3), `01` halts, `10 → 001`
(eraser `A` at q-1), `11 → 000` (eraser `B` at q-1). `B` on 1 after `01` writes `101` and goes
on: a 1-run shifts (`0 1 1^k → 1^k 0 1`). Erasers: `A0` writes 1 and stays `A`, `A1 → 0` and
`B`, `B1 → 0` and `A`, `B0` starts a new `B` phase. **Chains [ran]:** gap-like, each visit
moving the head one cell left; at most 4 visits at 14 cells. No measure yet [open].

## #11 `---0LB_1RC0LD_1RB0RC_0LC1LA`, exempt `C:[0]000100.*`

`C`/`B` stride right, `D`/`A`/`B` erase going left (keep, erase, erase). Visits grow with the
word (5 at 60 cells), a gap counter after the `0^3 1` prefix. evtc's closed set has 7
patterns [ran]. Not read further.
