# (4, 2): the four mark-in-a-sea holes, by hand (2026-12-29)

The seas lane. Four N holes that the garbage lane (`4x2-garbage.md` §3, §5) read as a sea of
one symbol with a lone mark that moves a cell per bounce, and that the noclosed lane
(`4x2-noclosed.md`, `../data/4x2-noclosed-exempt.tsv`) reduced to `hE`, the claim that the
exempt frontier is visited finitely often outside the closed set:

```
S1  ---0LB_1LC0LC_1RD0LA_1RB0RB   code 64223269     learnt set, learnt sides, left exempt
S2  1LB---_0RC0LD_1RB1RA_0LB0LC   code 4113732389   learnt, b1.1.3.f, both
S3  ---1LB_1RC1LC_0LA1RD_1RB0RB   code 263602057    hand set (docket4x2/noclosed/), right
S4  0LB---_1LC1LB_1RD1LA_1RB0RD   code 837212438    orbit set (docket4x2/noclosed/), right
```

Route: the exempt rank as `utmost rank --exempt ... --lean` emits it, and `hE` proved by hand,
a frontier map and an induction, as `Docket/CounterB.lean` does for its exempt state.

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean], [open], [dead].
Scripts named below are in `../docket4x2/seas/` (`sim.py` is the shared simulator; each runs
from that directory).

## Collatz watch

None so far. S1's frontier map is a mark annihilation system with a well-founded count (§1);
S4's is a block rewriting of the junk beyond a growing cluster (§2), S2's a sea of marks fed by
junk on the far side (§3), S3's a wall that eats its junk a cell a bounce (§4). None looks
arithmetic: no residue grows, every long run seen is a junk count running down.

## Log

### 1. S1 `---0LB_1LC0LC_1RD0LA_1RB0RB`: a frontier map and a count of marks [hand, ran]

`A`: 0 halts, 1 → 0LB. `B`: x → ¬x, L, C. `C`: 0 → 1RD, 1 → 0LA. `D`: x → ¬x, R, B.

**Seen at `C`.** `B` and `D` flip the cell they read; `A` on a 1 erases it and goes on as `B`.
So from `C` at cell `p` there are two moves and a halt:

- `C` on 0: write 1, flip cells `p+1` and `p+2`, `C` at `p+1` (three steps, `C D B`);
- `C` on 1 with a 1 to its left: erase both, flip cell `p-2`, `C` at `p-3` (`C A B`);
- `C` on 1 with a 0 to its left: halt (`A` on 0).

**The frontier map.** At the left frontier (`C` on a blank, only blanks to its left, the word
`w` to its right) one bounce goes right to the first 1 after `w`'s first cell, erases what it
wrote on the way back, and comes back to a frontier:

| `w` | next frontier word | head |
|---|---|---|
| `0 y r` | `1 0 0 ¬y r` | 2 left |
| `1 0^a 1 y r`, `a ≡ 2 (mod 3)` | `1 0^(a+3) ¬y r` | 2 left |
| `1 0^a 1 y r`, `a ≡ 0` | `0^(a+3) ¬y r` | 1 left |
| `1 0^a 1 y r`, `a ≡ 1` | halts (the left sweep ends on `C` over a 1 with a blank left) | |
| `1 0^∞` | the translated cycler `C:.*[0]1`, for ever | |

Checked against the machine on 5,000 random words of up to 12 cells, no mismatch (scratch
`m1map.py`); the iterated map ends in a halt or in one of the two non-halting forms below on
20,000 random words of up to 20 cells (most bounces 24,726; `m1iter.py`).

**What a bounce does.** Read `w` as a frontier marker (its first cell, if 1) and the *real*
1s after it. With `a ≡ 2` the first real 1 (the mark) moves one cell right, `1 0^a 1 0 r →
1 0^(a+3) 1 r`, and `a` stays `≡ 2`; when it meets the next real 1 the two annihilate,
`1 0^a 1 1 r → 1 0^(a+4) r`. That is the garbage lane's "lone mark that moves a cell per
bounce". The two non-halting forms are `1 0^∞` (the cycler) and `1 0^a 1 0^∞` with `a ≡ 2`
(the clean bouncer, the mark running off into blanks for ever).

**The count.** Let `real(w)` be the 1s of `w` after a leading frontier marker. Every case
either lowers it or starts a *travel* (the mark at `a ≡ 2` walking right to the next real 1
and annihilating with it, `1 0^a 1 0^k 1 r →* 1 0^(a+3k+4) r`, by induction on `k`) whose
end has a smaller count:

- `0 1 r → 1 0 0 0 r`: `real` falls by 1 (the bounce erases that 1 and writes the marker);
- `0 0 r → 1 0 0 1 r`: a new mark, then travel to the first 1 of `r` (or the clean bouncer if
  `r` is blank): `real` falls by 1;
- `1 0^a 1 ...`, `a ≡ 2`: travel, `real` falls by 2 (or the clean bouncer);
- `a ≡ 0`: `0^(a+3) ¬y r`; if `y = 1` `real` falls by 2, if `y = 0` the next bounce is the
  first row, `1 0 0 1 0^(a+1) 1 r`, and travel to that 1 gives `1 0^(3a+12) r`, `real`
  down by 1;
- `a ≡ 1` halts; `1 0^∞` is the cycler.

So strong induction on `real(w)`, with travel by induction on the gap, proves every frontier
configuration halts or reaches the cycler or the clean bouncer. **No Collatz-like behaviour:**
the map is an annihilation of marks, each bounce moving one.

**The exempt rank over the learnt set is too heavy for the kernel** [ran, dead]. `utmost rank
---0LB_1LC0LC_1RD0LA_1RB0RB --sweep --exempt 'ABCD:[0].*' --lean M1`: 12.7 s, the learnt set
(81 x 27), 18 levels, a 338 KB module whose `decide +kernel` on the rank ran out of heartbeats
after 149 s at 23 GB.

**A hand closed set** [hand, ran]. The machine's non-halting runs are the cycler (evtc's three
patterns `C:.*[0]1`, `D:.*1[1]`, `B:.*0[0]`) and the clean bouncer, whose orbit I wrote out by
the moves above: the right sweep `C:1^i[0]1 0^m 1` with `i + m ≡ 2` (three patterns, one per
residue, and likewise for `D` and `B` between), the turn at the mark (five configurations, each a
pattern in the number of 1s mod 3), the left sweep `C:1^J[1](000)^s 1` with `J ≡ 1` (and its `A`,
`B` steps) and the end of it, `B:[0]00(000)*1`. 21 patterns
(`../docket4x2/seas/S1-closed.txt`). `utmost` accepts them as a closed set at once, 11 x 9 side
states, and over it the exempt rank (left frontier) takes 0.02 s: 8 levels, an 8.7 KB module,
`decide +kernel` in 2.8 s at 0.96 GB. With this automaton the classes `hE` needs are
`classR (1 0^k) = 1` and, after `1 0^a` the zero orbit from state 1 is `1, 2, 4, 7, 2, 4, 7, ...`,
so `classR (1 0^(3j+2) 1 0^k) = dR 4 1 = 8`; both are marked for `C` on a blank with left class 0.
Left class 0 is the blank half-tape alone (`dL` takes 0 only at `(0, 0)`). The exempt classes
are left class 0, head 0, every state and right class: `A` there halts, `B` writes a 1 and steps
left onto a `C` frontier, `D` halts in four steps (`D B C A`).

**S1 closed in Lean** [lean]. `lean/Decidability/M4N2/Seas/S1.lean` (575 lines): the
certificate above unchanged (`../docket4x2/seas/emit.py S1 --check` compares), then `hE` by
the frontier map: the moves as `run` equations by `rfl` (`run_right`, `run_left`, the two ends
of the left sweep), `prop` and `sweep` by induction, the three bounce residues, `caseA`,
`travel` by induction on the gap, the cycler and bouncer classes by the automaton's zero orbit,
and `frontier` by induction on the 1s after the first cell. `SeasBatch`: 17 jobs, 3.3 s,
1.08 GB; `#print axioms Decidability.M4N2.Seas.S1.decided`: `[propext, Quot.sound]`. Row in
`../data/4x2-seas-proved.tsv`. `omega` and `simp only` throughout, no `grind`.

### 2. S4 `0LB---_1LC1LB_1RD1LA_1RB0RD`: a narrow exempt set and a block map [ran, hand, open]

`A`: 0 → 0LB, 1 halts. `B`: 0 → 1LC, 1 → 1LB. `C`: 0 → 1RD, 1 → 1LA. `D`: 0 → 1RB, 1 → 0RD.

**A narrow exempt set ranks** [ran]. Over the orbit set (`../docket4x2/noclosed/0LB---_1LC1LB_1RD1LA_1RB0RD.txt`,
502 patterns), sweep, 60 s: with `--exempt 'B:.*01[0]'`, `B` on the right frontier with `1 0`
nearest it, a rank is found in 1.2 s (19 x 21 sides, 3,192 classes, 12 levels). The
regular expression `.*0(000)*1` is the same set (the `.*` absorbs the zeros) and gives the same
rank; `B:.*[0]` and `ABCD:.*[0]` give 15 levels over 14 x 21. So `hE` here is one statement:
**every `B` on the right frontier with left word `1 0^a r` (`a ≥ 1`, nearest first) halts or
enters the closed set.** Re-basing `a` to `a' ≡ 1 (mod 3)`, `a' ≤ a`, puts the extra zeros at
the front of `r`, so `a ≡ 1` is enough.

**One bounce** [hand, ran]. From `B ⟨1 :: 0^(3m+1) ++ r, 0, []⟩` (Lean tape: left nearest first):

- *the cluster*: 3 steps, then a 9-step cycle `B ⟨0::0::0::L, 0, 0::R⟩ → B ⟨L, 0, 0::1::1::1::R⟩`
  (the slow cycler of `4x2-noclosed.md` §6), `m` times, ending at `B` on `r`'s first cell with
  right `0 :: 1^(3m+2)`, after `9m + 3` steps;
- *the left pass* reads `r` as units, with the right half always `0 :: 1 :: X`:
  `B_a = 1^a 0 1 0` (`a ≥ 0`; `B` over the 1s, then `B C A`, `a + 3` steps; the block becomes
  `1^(a+2) 0`, right gains `0 :: 1^(a+2)`), and `Z = 000` (9 steps; the block becomes `1 1 0`
  and the 0 at the front of the right half becomes 1);
- *the turn* at the first `T_b = 1^b 0 0`: `B` over the 1s, `B` on the first 0 writes 1, `C` on
  the second 0 writes 1 and turns right as `D`;
- *the right pass*: `D` erases 1s; at each 0 it meets (the 0 at the front of each unit's right
  segment) it zigzags (`D B B B C D D D`), leaving a single 1 two cells further out, and at the
  old frontier it writes the new cluster's 1.

So the next `B` visit is `1 0^(3m+4) r'` with **`r = U_1 … U_k T_b s → r' = U'_1 … U'_k 1 0^(b-1) 1 s`**,
`B'_a = 1 0^(a+2)`, `Z' = 000`, `s` untouched (absolutely, `r'[i]` is the cell of `r[i+1]`).
Checked against the machine: 2,000 random block words with a random `s` (`s4blocks.py`), and
every `r` up to 11 cells (`s4meas.py`), no mismatch. The other outcomes are all at the parse's
end: a remainder that is no unit and no terminal (`001`, `011`, `1^a 011`) halts within the
bounce (every case up to 11 cells), and a remainder of blanks after a `B_a` (no terminal ever)
is the left-moving cycler (`escape`: the cycler of the cluster runs off into the blank half).
The clean bouncer is `r = 111 ↔ 1001`.

**Termination: the measure is open** [ran, open]. Iterating the symbolic map from every `r` up
to 14 cells ends in a halt (15,218), the escape (1,158) or the clean cycle (8), within `|r| + 3`
bounces. A bounce whose terminal lies inside the support shortens `r` by one; one whose terminal
needs blanks past the far end (`r = U… 1^b`, "far" bounces) lengthens it by one, and far
bounces recur (up to four from 14 cells: `010101011` goes `F I I I F I I F I F I I`, then halts).
Absolutely, the near wall (`1001`/`111`) walks outward a cell per bounce through zeros and
pushes the far junk out two cells at each far bounce. Not a potential: `|r|` alone, `|r|` and the
1s, linear potentials over factor counts up to length 5 (with the near end marked) and over
counts of the parse's tokens by kind (LP infeasible, `s4lp.py`, `s4lp2.py`; the cores are
cycles of the closed bouncer and token aliasing), nor `(|r|, b)` lexicographic between far
bounces (`0101 → 1111`). What's left is a measure that sees positions, perhaps the far junk's
own parse read from the far end. Also dead: the index of the first unparsable remainder in a
greedy parse of the whole word (`s4stuck.py`): the rewrite shifts the alignment
(`100001`: `100 | 001` stuck at 3, then `11001` parses `1100 | 1` and has no stuck at all).
Once one is found, the proof is the S1 pattern: the cluster
cycle and the units as `run` equations, the passes by induction over the unit list, the map,
then induction on the measure.

### 3. S2 `1LB---_0RC0LD_1RB1RA_0LB0LC`: half of `hE` is easy, the other half is the machine [ran, hand, open]

`A`: 0 → 1LB, 1 halts. `B`: 0 → 0RC, 1 → 0LD. `C`: 0 → 1RB, 1 → 1RA. `D`: 0 → 0LB, 1 → 0LC.

**How it moves** [hand]. A right sweep from a launch cell (`B` on a 0) puts `B` on even offsets
and `C` on odd ones and writes a 1 at every odd offset. The first 1 it meets decides the bounce:
at an odd offset (`C` reads it, "in phase") `A` looks at the next cell, halts on a 1 and otherwise
writes the new mark there, and the left sweep (`B` on 1 erases, `D` on 0) wipes the `(01)`
pattern back to the launch cell, one cell left of the last one. So a lone mark moves right one
cell a bounce and the sea grows by two: `[B] 0^2k 1 0 w → [B] 0^(2k+2) 1 w`, `[B] 0^2k 1 1 w`
halts. At an even offset (`B` reads it) the phase flips and the sweep goes on. On the far side
the left sweep eats junk: a 0 extends the sea, `…0 1 1` (reading leftward) becomes `…1` with a
shorter sweep, and `…1 1 1` leaves a stray 1 in the sea, which becomes the turning mark until it
reaches the real one (then `1 1`, a halt) or is erased by a phase flip.

**Exempt sets that rank** [ran] over the learnt set with `b1.1.3.f` sides (23 x 24), sweep, 40 s
each: both frontiers whole (11 levels, 0.9 s); `ABCD:[0].*` with `A:.*[0]` (29 levels);
`B:[0].*` with `A:.*[0]` (28); `B:[0](00)*1.*` with `ABCD:.*[0]` (39); **`B:[0](00)*1.*` with
`A:.*[0]` (49 levels, 7.7 s)**. Either frontier alone leaves 186 / 333 transitions at 60 s, and
my hand closed set (`B:[0](00)*1`, the two right cyclers and the bouncer's sweeps) none.

**The left half of `hE`** [hand]: `B` on the left frontier with `0^2k 1 w` to its right halts
or enters the closed set, by induction on `|w|` with the bounce above (blank `w` is the clean
bouncer `B:[0](00)*1`). **The right half** [open]: `A` on the right frontier, any left word,
is the whole junk-eating process. Writing the left word as `J (01)^(k+1)` with `J` the junk
(maximal `(01)` suffix stripped), the next `A` visit has a shorter `J` on 2,981 of the 2,988
words up to 12 cells that come back (`s2phi2.py`); the seven others look like a sea with a stray
(`(01)^4 1 (01)^2`) and reach the cycler at once. But the junk processing is not local (one left
sweep can cross a long stretch of junk, leaving strays), and once a stray is the turning mark
the run stops visiting the right frontier, so a frontier map like S1's has to carry a list of
marks. Random starts all settle fast (span 24: 1,000 starts, the slowest halt 2,108 steps).

### 4. S3 `---1LB_1RC1LC_0LA1RD_1RB0RB`: a wall that eats a cell a bounce [ran, open]

The exempt rank over the hand set needs the right frontier (`4x2-noclosed.md` §5). At `C` on
the right frontier the bouncer's word (nearest first) is `R_j V`, `R_j = 1^4 0 (110)^j`, with `V`
the wall and what lies beyond it. One bounce takes `R_j` to `R_(j+1)` (the head two cells right)
and rewrites only the near end of `V`: absolutely, `V = x s → y s` with `|y| = |x| - 1`, so
`|V|` falls by one while the rewrite stays inside it, the same shape as S1's count. From every
`V` up to 11 cells (`s3rules.py`): 164 stay in this form (16 rules, among them `1110 → 111`,
`1^7 0 → 1110111`, `11010110 → 1110111`, `111101 00 → 1110111`, and longer ones up to 12 cells),
1,373 halt, and 511 leave it, 196 into the translated cycler (`1011101 1…`, in the closed set)
and the rest into `R` forms with a different `j` (a `V` that starts `110` is one more block of
`R`). The walls alternate `1^7` and `1110111`, as the garbage lane saw. The rules' left sides
grow with the junk, so the map is an infinite family not yet written down; that, and the
cycler's membership in the closed set, is what a proof needs.

### 5. What carries to other `hE` holes [ran, hand]

- **Narrow the exempt pattern before proving anything.** `--exempt` takes any regular set, and the
  rank often survives a much smaller one than a whole frontier: S4 needs only `B:.*01[0]` (one
  state, one shape nearest the head), S2's left half only `B:[0](00)*1.*`. Each narrowing makes
  `hE` a statement about one frontier map on one shape, and it costs a few seconds to try.
- **A hand closed set keeps the kernel light.** S1's learnt set gave a 338 KB rank the kernel could
  not check; 21 hand patterns gave 8.7 KB checked in 2.8 s.
- **The frontier map first, by simulation, then a measure, then Lean.** On S1 the measure was a
  count of marks; on S3 the analogue (the junk's length, falling a cell a bounce) is visible but the
  rules are an infinite family; on S4 the map is a clean block rewrite and the measure is what is
  missing; on S2 the far-side junk feeds marks into the sea, so the map has to carry them.
