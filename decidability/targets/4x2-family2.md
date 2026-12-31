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

Nothing Collatz-like in the five. T2's counter (§7) is regular: the gaps between its records
come in equal pairs that quadruple, 18,502, 18,502, 73,770, 73,770 in the triage's run.

## Where it stands

No machine closed. The triage's reduction for T9, T19, T20 and T24 (a learnt set and an
exempt frontier) has a false `hE` (§1). Over evtc's set, T19 and T20 rank with a narrow wall
exemption (§2, §3). Their `hE` is then a proof about a bouncer that eats arbitrary junk, with
settle times quadratic in the word (§3) [open]. T9 and T24 have no rank over a set that holds
their cyclers (§4, §5) [open]. T2's transients are exponential counters (§7). It sits better
with the counters than here [open].

## Log

### 1. The learnt sets don't hold the cyclers, so family 2's `hE` is false as triaged [ran]

The triage's reduction (`4x2-triage.md`, "Learnt closed sets") was: `utmost rank`'s own learnt
set (span-6 audit) ranks each of T9, T19, T20, T24 with the right frontier exempt, so each is
a rank plus `hE`. The premise left open was whether the learnt set holds the long cyclers. It
doesn't, on any of the four. `mitm.py LEAN MACHINE visits L` (`docket4x2/family2/`) reads the emitted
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

### 2. Over evtc's set a wall exemption ranks where the frontier doesn't [ran]

`tryex.sh MACHINE CLOSED TIME PAT...` (scratchpad): one `utmost rank --sweep` try. On T19 over
evtc's 23 patterns, exempting the right frontier (`ABCD:.*[0]`, with or without the left one)
leaves 32, but exempting the configurations whose right half is exactly `1` ranks:

| exempt (T19, evtc) | result |
|---|---|
| `ABCD:.*[0]` | 32 left |
| `ABCD:.*[.]1` | rank, 14 levels, 0.8 s |
| `B:.*[.]1` | rank, 14 levels, 0.8 s |
| `C:.*[.]1`, `C:.*[0]1`, `C:.*1[0]1` | rank, 18 levels, 0.1 s |
| `C:.*01[0]1` | rank, 18 levels, 0.1 s (narrowest by context) |
| `C:.*001[0]1`, `C:.*101[0]1` | 100, 59 left |
| `A:.*[.]1`, `D:.*[.]1` | 100, 188 left |

(the sweep is not monotone in the exemption: `ABCD:.*[0]` plus `ABCD:.*[.]1` fails where the
second alone ranks.) `C:.*01[0]1` is the moment a `11` glider has hit the wall: the glider
`A:[1]1` reaches the last cell `1`, `A` erases it, `B` steps onto the blank and writes a new
wall one cell on, and `C` stands on the old wall's cell with `0 1` to its left. It is one step
after the `B` frontier, restricted to the glider's arrival. So for T19 `hE` is the statement
that a glider hits the right wall only finitely often before the run halts or becomes the
cycler. Visits to it (`fmap.py`, evtc set): at most 3 to 16 cells, and the second visit's left
word ends in `1 0^5 1` or `1 0^3 1 0 0 1` (`vmap.py`).

### 3. T20's wall exemption, and what its `hE` has to say [ran] [hand] [open]

Over evtc's 25 patterns, `ABCD:.*[.]1` and `B:.*[.]1` rank T20 in 9 levels (0.06 s), and
`ABCD:.*[.]01` ranks in 10 levels. Narrower ones fail: `B:.*[0]1` leaves 108, `B:.*[1]1` and
`B:.*0[1]1` leave 23, and `B:.*10[.]1`, `B:.*010[.]1`, `B:.*0010[.]1` and `B:.*000010[.]1`
leave 108 to 186. So E = `B: w [s] 1`, with `B` one cell short of the rightmost `1`.

**Phase rules** (T20 `1LA0RB_1LC1RA_0LD---_1LA0LC`, words nearest the head first; `W(u, R)`
is `C` on `u`'s first cell, `F(u, R)` is `A` on `u`'s first cell, `Z(l, R)` is `B` on `R`'s
first cell, and `G(l, R)` is `A` on `R`'s first cell, with left `l` and right `R`). `macro.py`
(scratchpad) checks every rule on 300 random instances each; none fail:

| rule | steps |
|---|---|
| `W(1 u, R)` halts | 1 |
| `W(0 1 u, R) -> W(u, 0 0 R)` (erase walk) | 2 |
| `W(0 0 u, R) -> F(u, 1 0 R)` (T19: `F(u, 1 1 R)`, 4 steps) | 2 |
| `F(0 u, R) -> F(u, 1 R)` (fill) | 1 |
| `F(1 u, R) -> Z(0 u, R)` | 1 |
| `Z(l, 1 1 R) -> Z(0 1 l, R)` (unzip) | 2 |
| `Z(l, 0 R) -> W(l, 1 R)` | 1 |
| `Z(l, 1 0 R) -> G(1 0 l, R)` (launch) | 4 |
| `G(1 l, 0 R) -> G(1 0 l, R)` (glide) | 3 |
| `G(1 l, 1 R) -> Z(0 1 l, R)` (hit) | 1 |

T19 differs only in its turn (`D0 -> 0RA` against `1LA`). At the ends, `F` on a blank left half
is the left cycler, and `G` into a blank right half is the right glider, both in evtc's set.
E is `Z(w, s 1)`, so `E0 -> W(w, 1 1)` and `E1 -> W(w, 0 0 1)`. After a fill of `a` zeros the
unzip runs over `1^(a+1)`. When `a + 1` is even, it ends in `Z(.., 0 ..)`, and the walk goes on
further into `w` with one more `1` laid to the right. The right word stays `(0^even 1)*`
followed by E's own. When `a + 1` is odd, it launches a glider back to the right.

**What the runs from E do** (`evis.py`, `emax.py`, `front.py`). E is visited at most 3 more
times before the run settles, and the third visit is already the cycler. The visits sit one
cell further right each time. Over every word of length `L` the slowest settle takes 104, 128,
240, 376 and 520 steps at `L` = 8, 10, 12, 14 and 16. That is quadratic. The slowest words end
in `1001000` next to the head, the cycler's own wake. `front.py` shows why. The right-moving
cycler's left sweeps reach back to the junk and take one cell of it at each arrival, at
intervals of 100 to 200 steps. So until the junk runs out the cycler is a bouncer whose left
wall is the junk. The run halts when a sweep's `C` meets a `1`, and goes off to the left (in
the set) when the junk is used up. The body between junk and wall (`111110001001001`, then
`111000100001001001`, `1111100000100100101`, ...) has no invariant evident from these few
cases.

So `hE` for T20 is a B5-sized hand proof: an invariant for that body under one bounce, and
induction on the junk. The phase rules above would be its run lemmas, each one `rfl` with
symbolic tails, as in N2. Not written [open]. Ordinary ranks over evtc with bouncer side
automata (`bdom.py` `b100.1.3.f`, `b100.2.3.f`, `b001.1.3.f`, `b1.1.3.f`, `b10.1.3.f`
through `UTMOST_RANK_SIDES`, 30 s each, nothing exempt) leave 288 to 39,288 on T20. That is
worse than evtc's own sides (108). On T19 the same sides leave 237 to 50,849 [dead].

T19's E (`C:.*01[0]1`, §2) is the same moment seen from the glider's side. The table in §2 and
the visit chain of §2's example (left words `1 0^3 1 0 1`, `1 0^5 1`, `1 0 1 0^3 1`,
`1 0 0 1 0^3 1`, `1 0^3 1 0^3 1` at successive visits, one cell further right each time) are
the same bouncer over junk.

### 4. T9 [Lean, decided]

**Update.** [The proof in §19 of 4x2-gliders2.md](4x2-gliders2.md#19-t9-by-right-scans-and-an-exact-cycle-lean-decided)
uses the right half to detect the cycle. It works for all left
contexts.

Over evtc's 42 patterns with `C:.*[0]` exempt, and with bdom's stretch sides (`1.2`, `1.3`,
`1.3.f`, `2.2`), 212 to 4,857 are left. Joined to `alternate-left-2` (`UTMOST_RANK_JOIN`, 70 x
19 sides), the narrow survey (`narrow.py` over the join) finds ranks only at the far right
frontier. The narrowest is `A:.*00[0] B:.*00[0] C:.*00[0] D:.*00[0]`, 11 levels, 6 s. Here
the join holds the cyclers, so its `hE` is not refuted the way §1's was. But visits to it grow
with the word: up to 5 at 8 cells, 9 at 12 and 13 at 16 (`fmap.py`, evtc's set). The long
chains are `A` walking left over a zero run (`A0 -> 0LA`), one visit a cell, which is harmless,
and then `C100` returns. A hand `hE` there would need the walk-back's structure. Not tried
further.

### 5. T24 [ran] [open]

Over evtc's 46 patterns, a runsides grid of 49 side pairs (15 s each, nothing exempt) hit the
time limit every time. Wall exemptions with right words up to 3 cells (`wallsearch.py`, 8 s
each) never rank. A slow halt traced by hand (`D:100011111[1]11101001011010110011`, 479 steps)
is a zigzag that rewrites the tape into `(101)^3`, `(110)^4` and `(011)^3` stretches as it
drifts. That is the same kind of transient as T19 and T20, with a wider body.

### 6. Is the miss particular to family 2? [ran]

`mitm.py` (now running both sides) on three of `4x2-noclosed-exempt.tsv`'s learnt-set rows:
`0LA1LB_1RC0LC_0LA0RD_1RB---` (left frontier), `---0LB_1RC1LD_1LA0RB_1RC0LC` (right) and
`---0LB_1LC0LC_1RD0LA_1RB0RB` (left). At `L` = 10 and 12 every exempt start either enters the
learnt set or halts. The exception is 3 and 88 starts of the third that are still running at
20,000 steps, and the one traced (`B:[0]1010101001`) halts at 98,582. So those learnt sets
hold up. The miss in §1 comes from translated cyclers that read only a bounded part of their
wake, which is where a `.*` pattern and a learnt side automaton part ways.

### 7. T2: a regular counter in front of the cyclers [read] [ran]

From the triage's T2 section, the run it traced has records at 12,733, 31,235, 49,737, 123,507
and 197,277. The gaps are 18,502, 18,502, 73,770, 73,770: equal pairs that quadruple, with each
record eating one cell of a `1^j` run in the junk. Three more unresolved random starts
(`rndrun.py`, 60 cells, 14 of 1,000 unresolved at 30,000 steps) give right-record gaps of
18,425 and 18,457; 36,935, 36,913 and 73,867; and 13,853 and 9,273. After those, each turns
into the right translated cycler (2 cells per about 53 steps, laying down
`0110110 (101)^3`). That is a binary-style counter whose length is exponential in a run of 1s.
It has no parity-dependent multiplier, so it isn't Collatz-like. A rank has to carry the
counter's value, which is the counters lanes' kind of work (`4x2-counters*.md`), not a cheap
tool's.
