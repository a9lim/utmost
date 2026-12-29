# (4, 2): closed sets holding the S-counters' gliders (2026-12-29)

One of about seven parallel lanes. The slice: the four T-side counters on
which the scounters lane (`4x2-scounters.md` §5–6) found left visits that never
end, each a glider moving left into the blank:

| # | machine | glider (scounters) |
|---|---|---|
| M3 | `---1LB_1RC0LD_0RB1RC_1LA0LB` | 2 cells / 50 steps, 0s behind |
| M4 | `0LA1LB_1RC0LA_1RB0RD_0RB---` | 1 cell / 11 steps from `A` on `11001`, 0s behind |
| M6 | `---1LB_1LA0LC_1RD0LC_0RC0LA` | 2 cells / 158, 170, 182 steps, `(10)*` behind |
| M7 | `---1LB_1LA1RC_1RD0LC_0RC0LA` | 1 cell / 133, 145, 157 steps, 0s behind |

The plan: read each glider by hand, write its family as a regular set, union it
with evtc's closed set, check closure, rank with no exemption (a certificate
outright) or with the left frontier exempt (`hE` then reads "every left visit
ends or becomes a glider").

**Result.** No rank without an exemption, so no batch. M3 joins the `hE`
group: it ranks once the `00` wall is exempt along with the frontier (§4).
On M3 and M4 the glider was already in evtc's closed set (§1). M6's and
M7's exempt ranks over evtc's set have an `hE` that is false as stated,
because their gliders aren't in that set. Regular sets holding M7's glider
family and M6's j family pass the exact closure check (§2–3), but **M6's
gliders are a two-parameter family** with period quadratic in one parameter,
and the second parameter isn't in that set (§5). `hE` on all four is the
growth question M1 and M5 leave open, plus "unbounded growth means a glider"
(§8).

Probes in `../docket4x2/gliders/`. Marks: [ran], [hand], [read], [lean],
[open], [dead].

## Collatz watch

Nothing Collatz-like so far.

## Log

### 1. Where the gliders already are: M3 and M4 have theirs in evtc's set [ran]

`gcoll.c SPEC N0 N1 LANG W` (every word, every left-entry state; a visit that
goes 400 cells past its word is matched on the state and the W cells behind
the front at each new deepest cell) finds, to 20-22 cells:

- M3: one glider, 2 cells / 50 steps, front state `B`, window
  `[0]00110001100000...` (front first, deeper is left); 508 starts.
- M4: the blank escape (`A0 -> 0LA`) and one glider, 1 cell / 11 steps,
  front `B:[0]10001`, 0s behind; 20,732 starts.
- M6: one family, 2 cells / (146 + 6j) steps for even j = 2, 4, 6, 8, front
  `C:[0]00000 111 0 111 0 1^j 0 11 0`, `(10)*` behind.
- M7: one family, 1 cell / (127 + 6j) steps for odd j = 1, 3, 5, 7, front
  `C:[0]000 1111 0 111 0 1^j 0 1 0`, 0s behind.

evtc's closed sets (`m3-evtc.txt` etc. here, from `evtc.py`, 2026-12-29):
M3's 52 patterns are the two right sweepers plus all 50 phases of its glider
(`A:[1]100000110.*` ...), and M4's 14 are the sweepers, the blank escape
`A:[0].*` and the 11 phases of its glider (`B:[0]10001.*` ...). So on M3 and
M4 the glider is already in the closed set, and M4's exempt rank (left
frontier, 1.4 s, 10 levels) already reduces M4 to `hE` = "every left visit
ends, escapes or becomes the glider". M4's no-exemption rank leaves 39
transitions (sweep, 30 s); M3 with the left frontier exempt leaves 33, so on
M3 the glider is not what blocks the rank. M6's and M7's evtc sets are only
the two sweepers (`C:.*[0]`, `D:.*[0]`): their gliders have long periods
(158+ steps) and evtc's random starts never reach one, so their exempt ranks
over evtc are ranks with `hE` false (a glider visits the left frontier once
a period).

### 2. M6's glider family as a regular set [hand, ran]

One period of the j = 20 member, in run-length form (`gpat.py`, `.*` past
the farthest cell the period reads, which is 16-17 cells behind the front):
the front sweep `C0 -> 1RD`, `D0 -> 0RC` writes `10101` over the front
zeros; the body's blocks `111 0 111` are rebuilt one by one; then a C/D
sweep turns `0 1^j` into `1^(j+1) 0` two cells at a time
(`1^i 0 [1] 1^(j-i)`), `C1 -> 0LC` wipes the block back
(`1^(j-2i) [1] 0^(2i-1)`), D writes `(10)^i` over the zeros, and B/A turn
the `(10)^i` back into `1^(2i+1)`. So at every phase at most two runs depend
on j, and they always sum to j plus a constant: a regular set holds every
phase of every member once each j-dependent run is starred with the right
parity.

`gpat.py SPEC K P SEED...` runs each seed to its second period and writes one
pattern per step (blank left of the glider, `.*` past the period's reach);
`BLOCKS='10:5:1,1:8:2,0:8:2'` stars runs of `10` (5 or more, any count), `1`
and `0` (8 or more, parity kept). The fixed runs reach `1^6`, so the 1-block
needs K >= 7 (K = 6 starred a fixed `1^6` and broke closure, `pcheck.py`).
evtc's 2 patterns, the literal orbits of j = 2, 4, ..., 30 and the starred
orbit of j = 60: 3,884 patterns, **passes `utmost rank --closed`'s exact
check**, 76 x 140 side states, 85,120 classes, 146,355 transitions. Big; the
first no-exemption sweep (60 s) left 18,536 at the time limit.

Fewest literal seeds: with the starred j = 60 orbit, literal j = 2..18 is
the least that passes `pcheck.py` (j to 10: 10 instances leave; to 14: 2);
2,108 patterns (`m6-L18` in the scratch, regenerated by the commands in §6).

M6's exempt rank over this set (left frontier, sweep, 120 s) stops at the
time limit with 13,141 left: the class graph is about 40 times evtc's. The
rank over evtc's 2-pattern set (which passes in seconds) is still a rank over
the bigger set in principle: the glider set's side automata refine evtc's
(its two patterns are in the union), and a level that falls on every
non-exempt step outside evtc's set falls on every such step outside the
bigger one. So the reduction is sound with the glider set as N, and hE then
reads "from every left frontier configuration the run halts or enters
evtc's set or a glider", which is true as far as anything measured. The
tool can't take a closed set and a coarser level basis separately, so this
is an argument, not a certificate.

### 3. M7's family the same way [ran]

M7's glider is M6's with one cell of period: `C:[0]000 1111 0 111 0 1^j 0 1 0`
for odd j (1, 3, 5, 9, 15 checked by `gtest.py`; even j return), 1 cell per
127 + 6j steps, reaching 14 + j cells behind the front (15 at j = 1, 29 at
j = 15), 0s behind. The orbit (j = 21) has the same phases as M6's: `1^i 0 [1] 1^(j-i)`,
`1^(j-2i) [1] 0^(2i)`, `(10)^i [0] 0^(j-2i)`, `[1] 1^(2i) 0 1 0`, so the same
starring works: evtc's 2 patterns, literal j = 1, 3, ..., 17 and the starred
j = 61 orbit, 1,861 patterns, pass `pcheck.py` (to 13: 2 instances leave)
and `utmost`'s exact check. Exempt rank over it, 60 s: 19,488 left at the
time limit, as with M6.

### 4. M3: the `00` wall is a second frontier, and with it exempt M3 ranks [ran, hand]

M3 doesn't rank over evtc's set even with the left frontier exempt (33 left,
sweep, 30 s). `UTMOST_RANK_DUMP=1` shows all 33 leftovers in one left side
state, the one after `...00`: `A:100[1]1 -> B`, `C:100[0]11 -> B`,
`D:100[1]001 -> B`, and so on. On M3 a `00` inside the tape is a wall [hand]:
moving left onto a 0 happens in `B` (fills it, `B0 -> 1RC`, and turns back),
`D` (`D0 -> 1LA`, then `A` on the second 0 halts) or `A` (halts), so nothing
past a `00` is read until the wall wears away, one 1 a visit, exactly as a
visit wears into the blank at the true frontier. So the rank meets the same
growth step at every wall.

With `--exempt 'ABCD:.*0[0].*'` (head on a 0 with a 0 on its left, the true
frontier included) **M3 ranks over evtc's set in 0.01 s**, 3 levels
(dimensions 1, 2, 3). Exempting `.*00[0]` and `.*00[1]` (the cell next to
the wall) leaves the same 33. So M3 joins the `hE` group with that
exemption: `hE` is "every configuration with the head on a 0 next to a 0
halts or enters evtc's set (which holds the glider)". By §2 of
`4x2-scounters.md` that is again "every left visit ends or becomes the
glider", since right sweeps are bounded by the right part's 1s and wall
visits by left visits.

Token side automata (main's `tokens.py`, via `tsides.py` here) over evtc's
set do not help M3: memories `3.1.1/3.1.1`, `3.1.0/3.1.1`, `2.1.-/2.1.-`,
`4.1.-/3.1.-`, 90 s each, leave 749 to 3,305 with no exemption and 140 to
1,873 with the left frontier exempt, all worse than without them.

### 5. M6's gliders are a two-parameter family; M7's one-parameter set looks complete [ran]

`gcoll` with random words (`SAMPLES SEED BIAS`: 100 no-`00` words of each
length 40 to 400 at 70 percent 1s, then 30 of each length 300 to 1,000 at 80
percent) finds on M6 gliders the exhaustive run to 22 cells never reached:

    C:[0] 0^(5+2a) 111 (01)^a 0 111 0 1^j 0 11 0 (10)*     a, j even, a >= 0, j >= 2

2 cells a period, `(146 + 6j)` steps at a = 0 and then 296, 482, 716, 1,010,
1,328 at a = 2, 4, ..., 10 (j = 2): the base rises by 138, 186, 234, 282,
330, second differences 48, so the period is quadratic in a. One a = 8
period (1,022 steps, `gpat.py` run-length view) is a nested sweep: the front
sweep writes `(10)^a` into the blank, and then for each of the a pairs a
pass carries one `01` from the front block to the back one, with up to four
counts that depend on a and on the pass in one configuration, as in
`(10)^4 11 (01)^4 [0] 0^7 111 (01)^6 11 0 1^6 0 11 0` at step 660. The front configurations that glide are
not only those with 5 + 2a zeros: `gtest.py` on `C:[0] 0^k 111 (01)^a 0 111
0 11 0 11 0` for a <= 4, k <= 16 glides exactly when k is odd and
`a + (k - 5)/2 ≡ 0 (mod 4)` (k = 13, a = 0 and k = 5, a = 4 become a = 2
gliders); every other (a, k) there halts. So the gliding set is cut by
residues, which a regular set can see, but a closed set holding every phase
of every (a, j) member has to carry those four correlated counts, and
whether starring them by residue stays closed is untested. **So §2's
one-parameter set does not hold all of M6's gliders**: with it as N, `hE`
is false on M6 from the starts that become a >= 2 gliders.

M7 shows nothing beyond its j family: the same random census (100 words of
each length 40 to 400) finds only j = 1, 3, 5, 7, and front configurations
`C:[0] 0^k 1111 (01)^a 0 111 0 1 0 1` or `... 111 (01)^a ...` (a <= 6,
k <= 18) glide only at a = 0, k = 3. M3's census finds only its one glider.

### 6. Exempt ranks over the glider sets: none found; the pullback that would give one [ran, hand]

With 600 s on one thread (sweep, left frontier exempt) the search stops by
itself after 277 s on both: M6 over the j-family set (2,108 patterns) 454
left after 15 levels, M7 (1,861 patterns) 444 after 21. Over evtc's two
patterns the same search ranks both in seconds, so the finer classes defeat
the search, not the rank. A certificate for the reduction with the glider
set as N can be built without a search [hand]: take the product of evtc's
side automata with the glider set's, pull evtc's levels back along the first
projection, mark a product class if either factor is marked, and exempt the
product classes over evtc's exempt classes that the glider set leaves
unmarked. Every product transition projects to an evtc transition, which
falls, is exempt, or starts in evtc's set; so `Rank.check` and `A.check`
pass, and `hE` is then about frontier configurations outside the glider set.
Not built: it only pays once someone has `hE`.

`utmost rank --closed @FILE` (one pattern a line) is new in this branch, for
unions past the command line's length; `rk.sh` uses it.

### 7. M4 as a recursion: validated, and its growth [ran]

`m4rec.py` is §6 of `4x2-scounters.md` written out (`A`, `B`, `psi`), with
`E` for the far-blank escape and `G` for a call deeper than 4,000 (the
glider): equal to the machine on all 4,095 words to 12 cells (state and
output). Over no-`000` words (last cell 1) to 20 cells, visits that come
back grow the tape by 0, 1, 2, 3 or 4 cells, 4 first at 13 cells
(`1100110111011 -> C:11111110011110011`, near cell first) and 3 only from
18 (1 to 5 words of 100,000). Outputs that grew end in blocks `1001`,
`10011` (`A(111) = B:11001`, `A(0111) = C:111001`): the far end of a
grown visit is a glider's body that came back. Of the 35,890 `A` visits on
such words of 18 cells, 1,833 become the glider (`G`) and 5,215 escape.

### 8. Where the slice stands

- **No rank without an exemption on any of the four, so no batch** (no
  certificates, TSV or `GlidersBatch`). On M4, whose glider is already in
  the closed set, the 39 transitions left (sweep, 30 s, `UTMOST_RANK_DUMP`)
  are all the growth step at the left end, `A:[1]0^k1 -> B:[0]` (`A1 ->
  1LB` onto the blank) and the `C`, `D` steps beside it. What a rank lacks
  there is a bound on the growth, not a glider.
- **The `hE` group, per machine:**
  - M3 joins it (new): rank over evtc's set with `ABCD:.*0[0].*` exempt (§4).
  - M4 is as it was, and its `hE` was already the honest statement, with
    the glider inside evtc's set (§1).
  - M6 and M7's ranks over evtc's set have an `hE` that is false as
    stated: the gliders aren't in that set and visit the frontier once a
    period. With the glider sets as N (§6's pullback), M7's `hE` is true
    as far as the census goes. M6's needs a closed set for its whole
    (a, j) family (§5). A first try failed closure: 20,774 patterns, `a` in
    {0, 2, 4, 6} literal and a = 24, 26 starred (`10`, `01` mod 4, `0` mod
    8), 230 s for `utmost`'s exact check. Literal seeds for every small
    (a, j) on both counts would run to tens of thousands of patterns, and a
    hand description of the nested pass is the better route if this is
    wanted.
- **How far `hE` is from a proof.** By `4x2-scounters.md` §1–2, on all
  four `hE` is "every left visit that doesn't become a glider (or M4's
  far-blank escape) ends", and by the lex lemma a visit ends iff its growth
  is bounded. So two things are missing. The first is a growth bound for
  the visits that end: the question M1 and M5 leave open (no measure known,
  value and far-end potentials dead), with M4's growth at most 4 to 20 cells
  and 3 or 4 rare (§7). The second is a classification, "unbounded growth
  implies a glider", for which there is nothing beyond the census (§1, §5)
  and the fact that on M6 the gliders themselves come in an unbounded
  hierarchy of sizes. M4 is the nearest: one recursion `A` with three cases
  (`m4rec.py`), its one glider the fixed point `A(11001) -> A(11001)` one
  cell deeper, and its escape `A()`.
- **Collatz watch:** nothing Collatz-like. Every non-halting run seen is a
  glider, the far-blank escape or a right sweeper.

### Tools (`../docket4x2/gliders/`)

- `tr.py SPEC CONFIG STEPS [EVERY]`: a trace. `front.py SPEC CONFIG STEPS W`:
  one line per new leftmost cell.
- `gcoll.c` (`cc -O2`): `gcoll SPEC N0 N1 all|no00|no000 W [MAXSTEPS
  [SAMPLES SEED BIAS]]`, the glider census, exhaustive or random.
- `gtest.py SPEC CONFIG`: is it a glider, and what is its period and reach.
- `gpat.py SPEC K P SEED...` (`BLOCKS=u:k:p,...`): one pattern per step of a
  glider period, `.*` past its reach, runs starred by residue.
- `mkclosed.sh OUTDIR`: §2–3's sets, `m6-glide.txt` (2,108) and
  `m7-glide.txt` (1,861), each passing the exact check.
- `rk.sh SPEC FILE [flags]`: `utmost rank` with `--closed @FILE`.
  `m3-evtc.txt` ... `m7-evtc.txt`: evtc's sets of 2026-12-29.
- `tsides.py OUT KL EL GL KR ER GR`: token side automata from
  `../tokens.py`, for `UTMOST_RANK_SIDES`.
- `m4rec.py N`: M4's left visits as a recursion.
