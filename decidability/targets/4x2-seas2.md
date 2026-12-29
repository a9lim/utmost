# (4, 2): seas follow-up, S4, S2, S3 (2026-12-29)

Fresh eyes on the three mark-in-a-sea holes the seas lane left open (`4x2-seas.md` §2-§4; S1 is
closed there). Scripts in `../docket4x2/seas/` (new ones prefixed `s4b`, `s2b`, `s3b`).

Marks: [ran], [hand], [read], [lean], [open], [dead].

## Collatz watch

Nothing yet.

## Log

### 1. S4: the measure is two-level, and it is short [hand, ran]

Notation as in `4x2-seas.md` §2: `r` the word beyond the cluster (nearest first, trimmed), the
bounce `T` reads units `Z = 000`, `B_a = 1^a 010` up to the first terminal `T_b = 1^b 00` and
rewrites `Z → Z`, `B_a → 1 0^(a+2)`, `T_b → 1 0^(b-1) 1`, `s` untouched. Recursively:
`T(000 x) = 000 T(x)`, `T(1^a 010 x) = 1 0^(a+2) T(x)`, `T(1^b 00 s) = 1 0^(b-1) 1 s`.

**Near bounces shrink, far bounces land in a small language.** A *near* bounce (the terminal's
`00` inside the support) gives `|T r| = |r| - 1` exactly: the trimmed word keeps its last 1 and
loses one cell. A *far* bounce (`r = U… 1^b`, the `00` in the blanks) gives `|T r| = |r| + 1`,
and its image is the whole word rewritten, so it lies in

    I = (000 | 1 0^(a+2))* 1 0^h 1      (a, h ≥ 0)

isolated 1s with gaps at least 2, except the last gap. That's the whole difficulty: `|r|` is a
measure until a far bounce, and after one the word is an `I`-word, whose first bounces are forced.

**On `I`-words, `ν(w) = 2|w| + [g ∈ {2, 3}]` falls from one far image to the next**, `g` the gap
after the first 1 (leading `000`s are inert, `T(000 x) = 000 T(x)`). From `w = Z^j 1 0^g 1 X`:

- `g ≥ 4`: `T_1` then `T_2`, both near: `Z^j 101 0^(g-4) 1 X`, two cells shorter. Any later far
  image has length at most `|w| - 1`, so `ν ≤ 2|w| - 1`.
- `g = 3`: `T_1` (near) gives `Z^j 11 0 1 X`; if the next bounce is far it parses `B_2` first, so
  its image is `Z^j 1 0000 T(…)`, length `|w|`, gap at least 4: `ν = 2|w| < 2|w| + 1`. Later far
  images are shorter.
- `g = 2`, `X = 0^k 1 …`, `k ≥ 2`: `T_1`, `T_3`, both near, two cells shorter. `X = 0 1 0 Y`:
  `Z^j 111 010 Y`, whose far image is `Z^j 1 0^5 T(Y)`, `ν = 2|w|`. `X = 01`: escape.
  `X = 1` (`w = 10011`): `1111 → 10001 → 1101 →` escape. `X` empty: `1001`, the clean bouncer.
- `g = 1` (`101`): escape. `g = 0` (`11`): `→ 101 →` escape.

So two inductions: on `|r|` through near bounces (given every `I`-word of length at most `|r|`
settles), then strong induction on `ν` over `I`. Checked on every `I`-word up to 20 cells
(`ν` falls on every return except `1001`, `Z1001` (the bouncer), `11`, `Z11`, `10011`, `Z10011`,
the special cases above). Why the old candidates failed: a far bounce is paid for by the
structure of the next `I`-word, not by anything local in the current one.

**Narrower exemptions from the survey lane** (forwarded by main, same closed sets and sides):
S4 `B:.*00001[0]` (12 levels, 2.1 s), S3 `B:.*10111[0]` (32, 8.9 s), S2 `A:.*01[0]` with
`B:[0]0.*` (28, 4.6 s). For S4 it changes little: a bounce takes `1 0^a r` to `1 0^(a+3) r'`, so
every later frontier is in the narrow set anyway; `hE` there is the same statement for `a ≥ 4`.

Kept `B:.*01[0]`: with the orbit closed set its certificate is 46 KB (12 levels, 19 × 21 sides)
against 73 KB for the narrow one, and the hand proof is the same.

### 2. S4 closed in Lean [lean]

`lean/Decidability/M4N2/Seas/S4.lean` (`SeasBatch`), 1,044 lines, `decided` on
`[propext, Quot.sound]`; the module builds in 19 s at about 3.5 GB. The certificate is
`emit.py S4` unchanged (closed set: the orbit patterns in
`../docket4x2/noclosed/0LB---_1LC1LB_1RD1LA_1RB0RD.txt`).

What the Lean proof does, in the order it's written:

- **Pass** (`pass`, CPS): by induction on the unit list, the left pass of `B` through units
  pushes a 1-segment per unit onto the right, the turn at the terminal gives `D`, and `D`'s
  right pass erases each segment and zigzags at its 0 to leave the unit's image. `stuck_pass` and
  `escape_pass` are the same induction ending in a halt (`001`, `1^a 011`) or the cycler
  `B ⟨[], 0, 0 1 …⟩`, which is closed for every right class (`decide` over the 21 classes).
- **Bounce** (`G_bounce`): `G r := ∀ m, Fr m r`, with the cluster's blanks read as `Z` units
  (`flat_zs`), so the bounce is `pass` on `Z^m us`.
- **Reading** (`reads`): every word is, up to trailing blanks, `flat us ++ term b ++ s`, a stuck
  remainder, or `flat us`.
- **Measure** (`tl`, the length up to the last 1): the near and far identities (`tl_near`,
  `tl_nearI`, `tl_far`, `tl_img`), then `nearA` (induction on `tl r`) and `allI` (induction on
  `tl w` over far images), split as `case0` (gap 2), `case1` (gap 3, through `g3`), and `two12`
  (gap at least 4). The δ term of §1 isn't needed: in the gap-3 case the far bounce that follows
  is followed two more (near) bounces to a word two cells shorter.
- **Exempt classes**: `machineExempt` marks `B`, head 0, right class 0, left class in
  `{1, 5, 8, 12, 14, 16}`; those left classes are entered only on a 1 from a class entered only on
  a 0 (`dL_Mk`, `dL_Pz`), so the left word is `1 0 L`, and right class 0 is blank only
  (`blank_of_classR`). The clean bouncer `1001` is in the closed set by the left automaton's zero
  orbit (`classL_bouncer`).

Pitfall met on the way: the first draft's `by_cases` on `tl s = 0`, and an `rcases` on
`Nat.eq_zero_or_pos` inside the structurally recursive `sc_nil_of_tl`, left `Classical.choice`
in the axioms; `rcases` on `Nat.eq_zero_or_pos` with the case analysis moved into non-recursive
helpers (`tl_tail_zero`, `tl_head_zero`) removed it. `#print axioms` on each lemma finds where.

### 3. S2: a hand closed set, the left half in Lean, the right half open [ran, lean, open]

**Certificate size is the closed set's doing.** Over the learnt set (23 x 24 sides) the narrow
exemption `A:.*01[0]` + `B:[0]0.*` ranks in 28 levels, but the certificate is 133 KB and the
kernel takes 59 s at 10.0 GB [ran]; `B:[0](00)*1.*` + `A:.*01[0]` is 229 KB. A hand closed set of
eight patterns (`../docket4x2/seas/S2-closed.txt`: the right cyclers `B:.*[0]`, `C:.*[0]` and the
six phases of the clean bouncer, `B:(01)*[0](00)*1`, `C:(01)*0[0]0(00)*1`, `C:(01)*0[1]`,
`A:(01)+[0]`, `B:(01)*0[1](00)*1`, `D:(01)*[0]0(00)*1`, closure checked by hand and by utmost) on
its own pattern sides (6 x 6) ranks only with both frontiers whole (10 levels, 3.8 KB); over the
product with the `b1.1.3.f` stretch sides (14 x 13):

| exempt | levels | bytes |
|---|---|---|
| `A:.*01[0]` + `B:[0]0.*` | 18 | 28,049 |
| `B:[0](00)*1.*` + `A:.*01[0]` | 17 | 26,109 |
| `B:[0](00)*1.*` + `A:.*101[0]` | 12 | 21,704 |
| `B:[0](00)*1.*` + `A:.*0101[0]` | 13 | 24,121 |
| `ABCD:[0].*` + `A:.*01[0]` | no rank | |

Took the third (`emit.py S2`, which now takes a `bdom.py` side variant).

**The left half in Lean** [lean]: `lean/Decidability/M4N2/Seas/S2.lean` (in `SeasBatch`, 4 s).
`B` at the left end with `0^(2k) 1 w` settles by induction on `w`: `[B] 0^(2k) 1 0 w` comes back
as `[B] 0^(2k+2) 1 w` (right sweep `sweepR`, turn, left sweep `sweepL`), `1 1` halts, and
`[B] 0^(2k) 1` is the clean bouncer (its right class is 1 or 4, both closed). The exempt classes
decode exactly: right classes `Ev`/`Od` are the words `0^(2k) 1 …`/`0^(2k+1) 1 …`, left classes
`{5, 10}` are `1 0 1 …`. The module's theorem is `decided_of_rightHalf : RightHalf →
MachineDecidedBy (TM.ofCode 4 2 4113732389) (decider hR)`, axioms `[propext, Quot.sound]`; it
isn't in `4x2-seas-proved.tsv`.

**Open: `RightHalf`**, `∀ L, Settles (A ⟨1 :: 0 :: 1 :: L, 0, []⟩)`. Main's second narrow pass
(`A:.*101[0]` + `B:[0]011100.*`, 30 levels over the learnt set) agrees on the `A` side; its own
caveat, that narrowing cuts classes and not the process at the core, applies here.

**What `RightHalf` reduces to** [ran]: `../docket4x2/seas/s2b_right.py 14`. From
`A ⟨1 0 1 L, 0, []⟩`, every `L` up to 14 cells ends in one of three ways: `B` at the left end
with `0^(2k) 1` to its right (the proved left half; 3,273 of 16,384 at 14 cells), the right
cycler (12,016), or a halt (1,095). None runs long: the slowest is `L = 0^n`, 486 steps at 14
cells, about `2.4 n²` (the bouncer walking left through blanks). The run comes back to `A` at the
right end at most `n - 1` times. So `RightHalf` is a statement with three exits and no other
recurrent behaviour; the closed set needs nothing more.

**Junk as the measure** [ran]: `s2b_junk.py 13`. With `J` the left word at an `A` visit minus
its nearest `(1 0)*` and far blanks, `J` falls strictly from visit to visit except on two
families. One ends in the left half, and its counts are the Fibonacci numbers (1, 1, 2, 3, 5,
… 144 at 13 cells). These are the words whose `J` reaches 0, after which the bouncer walks
through blanks with `J = 0`, so a second coordinate (the blanks left) pays for them. The other
ends in the cycler (1, 3, 7, 16, 34, 70, 143), about doubling: the strays of `4x2-seas.md` §3.
So the lexicographic measure is (`J`, blanks) on every visit that doesn't end in the cycler.
What a proof still needs is the visit-to-visit map on arbitrary `J`. It isn't local: one left
sweep crosses a stretch of junk, and a `1 1` (reading leftward) can leave a stray mark that
turns the next sweep early. So a proof of the S1 kind would carry the strays as a list of marks.

### 4. S3: not started beyond one trace [open]

One bounce traced (`C` at the right end, `R_1 V`, `V = 1110`, 120 steps). Each wall cell is
crossed by several left/right zigzags, so the S4 approach (a parse of the word into units
whose images are fixed) may carry over, but the units aren't visible from one trace.
`4x2-seas.md` §4 still holds.
