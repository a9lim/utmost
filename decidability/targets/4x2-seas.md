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
Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/seas/`.

## Collatz watch

None so far: S1's frontier map is a mark annihilation system with a well-founded count (§1).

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

- `0 1 r → 1 0 0 0 r`: `real` falls by 1 (the 1 becomes the marker's neighbour's erasure);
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
