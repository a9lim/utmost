# Rule 110 on finite rows: can the spacing reader's queue grow?

Started 2026-12-29. Lane: the growth obstruction left by
[`rule110-spacing.md`](rule110-spacing.md) ("Where it stands"). The
spacing reader (single `A` leaders at `g ≡ 18 (mod 84)`, a unary `d = 21`
tape read in pairs, `D1` reading the within-pair separation mod 10) emits
at most as many data as it consumes characters. Four ways past it were
named: (1) a read route with 3 or more data, (2) a write of two chars per
datum, (3) a write of the tight 35-pair, (4) leader gap `g ≡ 4`. This lane
looks for a read-and-write cycle whose queue grows, or the arithmetic that
rules each way out.

Scripts: [`scripts/rule110/grow/`](scripts/rule110/grow/) (on top of the
spacing lane's `slib.py`, `readpt.py`, `multi.py`).
Marks: **[ran]**, **[hand]**, **[read]**, **[open]**, **[dead]**.

## Where it stands (2026-12-29)

**Nothing grows.** The spacing reader at `g ≡ 18` takes two chars per
pair and emits 0, 1 or 2 data, and each datum writes one char, so the
queue never grows. It keeps its length only when every pair is a 1-read
in an even band. Each of the four ways out is closed:

1. **A read with 3 or more data [dead; ran over four bands and both
   opening classes, hand for the mechanism].** `farscan.py` covers
   `n = 0..560` at openings 38 and 52. It finds 288 good routes, with
   the exact CA matching the clean model on every one, and none has
   more than two data. In an even band a 1-read gives 2 data and a
   0-read 0. In an odd band both give 1. The mechanism is the
   `Q`-automaton below. Two crossings in a row need `Q = 66`, and every
   move of `Q` seen so far is a multiple of 42, so `Q` stays in
   `{38, 80}` or `{52, 10}`. That lock is observed, not derived. The
   one clean route that puts a leader at 66 is a jam.
2. **Two chars per datum [dead; ran].** `E3` writes a 7 or a 77. Later
   `X` data die at the 77, or turn the 7 into a 63 and die after that.
   No other left-mover in the library keeps the datum beside a new
   `Ebar`.
3. **The tight 35-pair [dead; ran].** The first `X` datum fires it, and
   its `B~w2` wrecks the chars to its left. No blank writes a 35.
4. **`g ≡ 4` [dead; hand, plus the exact sweep at `g = 760`].** Classes
   10 and 66 form a permanent ghost, so a read gets at most one
   crossing. Opening 38 hands over to 52, and every route from 52 floods
   or jams.

**New on the write side [ran]:**

- A whole read-and-write cycle is verified exactly.
- The write map is `n' = 100 + s − 12j − 2m`, which contracts with
  slope `−1/5`.
- Under uniform `F` blanks, every written separation has the parity the
  blank spacing sets. A one-state reader therefore sees only 1s, or only
  0s, on written material.
- Each 0-read in between adds 100 to the next production's gap.

**What's left [open]:**

- **Non-uniform leader words.** By arithmetic, period 2 allows streaks
  of up to 5 crossings with no ghost, for example `(60, 74)`. The gun's
  own streams don't qualify: the pristine stream (46) and the escorted
  one `(60, 32)` both have ghosts. Data that cross at 10 or 66 arrive at
  the writer in new states (`eps` 35 and 63), so the writer's phase lock
  and the tag lane's write table would both need redoing. Nothing has
  been run, and no source of such a word is known.
- **Chemistry beyond two bodies.** The `B` multiplier
  (`Ebar + B → B~w10 Ebar A~w12`) is the one place data come out
  without a char being eaten. One `B` sent into a 9-char tape makes 4
  data and leaves irregular gaps and a `?w8`, so this is growth without
  control.
- **Non-clean jams.** Some read 3 data from 2 chars partway through the
  event, but over the whole event they eat as many chars as they emit.
  For example `(38, 137)` ends at 4 data for 4 chars.

## Log (appended as work proceeds)

- **The read point as an automaton on one class [hand].** Write `Q` for
  the class (mod 84) at which the next fresh leader meets the next fresh
  char. Every datum, `X` or `Y`, leaves a `d = 21` char so that the next
  `A` behind it at phase gap `G` meets it at `56 − G` (`eps(80) =
  eps(24) = 21`), and `d = 21` means a fixed `A` meets char `j + 2` at its
  class at char `j` plus 42. So:
  - a crossing at `Q` sends `Q → eps(Q) + 35 − g`; at `g ≡ 18` that is
    `80 → 38`, `24 → 38`, `10 → 52`, `66 → 80 → 38`, so a streak of two
    crossings needs `Q = 66`, and streaks are at most two;
  - a read that emits no `A` and uses `U` leaders moves `Q` by
    `42 − 18U`. Width mod 14 (`A` 6, `Ebar` 7) forces `U ≡ e (mod 7)` for
    a read of 2 chars emitting `e` plain `A`s, so a 0-read moves `Q` by 0
    or 42: from 38 to 38 or 80, from 52 to 52 or 10. A band that has gone
    round the receiver loop `b` times uses `7(b + 1)` leaders, so 0-reads
    in odd bands emit one crossing leader. This matches the far sweep
    (`out_routes_606_far.txt`, second `D1` band: `B~w4`, data `a14`,
    opener `a15` at 38).
  - a read that emits one `A` re-imprints the next char: `Q` becomes
    `eps(c_A) + 35 − G`, where `c_A` is the `A`'s class there and `G` its
    phase gap to the first leader the exhaust spares. In band 0 both
    `A`-emitting routes (`D1`: `B Bbar A`; `C1`: `B B~w2 A`) have
    `c_A = 80`, `G ≡ 60`, so `Q = 80`: one crossing, then 38.
  - *Correction (later the same day, from the far scan below):* I first
    wrote that a band shift keeps `(c_A, G mod 84)` fixed. It doesn't. A
    band shift moves the remnant by seven leader periods but the char it
    meets by whole `A` periods, so the same collision class recurs
    translated by a vector whose phase is `7 · 606 + 14m`, and only
    `c_A` survives (the emitted `A` is an `X` datum, 80 at char 3). The
    leaders move 42 against char 3 per band, so `Q` after a 1-read is 80
    in even bands and 38 in odd ones.
  - So in the clean model at `g ≡ 18` data per pair is 0, 1 or 2, and a
    third datum needs an `A`-emitting route that leaves `Q = 66`.
- **The `C2` band's unsettled `?w4 A` settles [ran, `grow/trace.py`].**
  At `n = 71` (opening 38) the exact CA turns it into a `B~w10` going
  left and one `A` going right; one leader crosses after it and the next
  opens char 3 at 38. Two data, like the other `A`-emitting routes.
- **The `F` band's emitted `A` opens char 3 [ran, `grow/cycle.py`].** `F +
  Ebar → B~w2 A` sends its `A` into char 3 at 52, so char 3 is opened
  off the leader grid (the next leader meets its `E2` at 38, not 24). What
  follows is a cascade over four more chars with two data and the exact
  CA disagreeing with the clean model. Not a route.
- **Non-clean events don't beat one datum per char [ran,
  `grow/diffsweep.py`, `grow/fewK.py`; `out_diffsweep_606.txt`,
  `out_fewK_606.txt`].** Every within-pair separation `n = 0..138` at
  opening classes 38 and 52 (`g = 606`), exact CA, a tail of 0-pairs.
  The jam and wave classes are multi-char events: `n = 13` eats `c1`–`c4`,
  makes a fresh char out of an `F` (`F + A → Ebar`) and emits 3 data;
  `n = 137` (second `D1` band) eats 4 chars for 4 data and ends clean.
  With only as many leaders as pair 1's event needs, four cases show 3
  data with 2 chars gone (38: `n = 125, 137`; 52: `n = 129, 135`), but
  each is a snapshot of an event still eating chars: with more leaders
  they settle at 3 or 4 data for 4 or more chars, or leave junk. No
  event that ends clean emits more data than it consumes chars.
- **A whole cycle in the exact CA [ran, `grow/cycle.py`, `grow/wmap.py`].**
  Leaders at 606, a tape of pairs, uniform `F` blanks 57 cells apart
  (`V_B = (0, 57)`, phase step 81 so every datum meets its blank at the
  same class), class 38. Exact = clean model over two 1-reads and their
  four writes. Written chars are `d = 21` (after the crossing each takes
  before its right neighbour is written), and their separations are:

  | read `n` | within the written pair `n'` | to the next production |
  |---|---|---|
  | 6 | 100 | 62 |
  | 16 | 98 | 62 |
  | 26 | 96 | 62 |
  | 36 | 94 | 62 |

  So a 1-read at `n = 6 + 10j` writes `n' = 100 − 2j`, slope `−1/5`. Only
  the `D1`'s world line sees a char's position: an `A`-made event moved
  by a whole number of `A` periods is the same `A` instance, so the gap to
  the next production (`a8` to the next pair's `c*`) doesn't depend on `n`.
- **Written separations all have one parity [hand + ran, `grow/wmap.py`].**
  Data phases at the writer are locked mod 84 by the tape (each crosses
  the last char at 80), so with blanks at a uniform spacing `V_B` every
  datum meets its blank in the same class, and its written char is that
  blank's instance translated by a whole number `k` of `F` periods
  `(36, −4)`, which is `(6, 4)`, two `A` periods, against the `Ebar`
  lattice. So every written separation is `L(V_B) − 78 + 84 Δk`: all `n`
  the same parity, fixed by `V_B`. Exact runs: blanks `(0, 57)` give
  `n' = 100, 164, 98` (even); widening the spacing by one ether vector
  `(3, 2)` (same phase step) gives `101, 165, 99, 195`, then `102, …`,
  `103, …`. The 38-reader's 1 is even (`n ≡ 6`) and its 0s odd (`5, 7,
  9`), so on written material a one-state reader sees only 1-type pairs
  (and jams on `n ≡ 0, 2, 4, 8`) or only 0-type ones. The 52-reader has
  the opposite parities (1 at `n ≡ 9`, 0s at `8, 0, 2`), but nothing at
  `g ≡ 18` moves `Q` between the two worlds (below).
- **The write map [ran, `grow/wmap.py`, three blank gaps, read `n` in
  both orders].** A 1-read at `n = 6 + 10m` writes its pair at
  `n' = 100 + s − 12j − 2m`, where `s` widens the blank spacing by `s`
  ether vectors and `j` narrows the blank gap by `28j` cells (gaps 85,
  57, 29 give `n' = 112, 100, 88` at `n = 6`); the between gap is
  `62 + 2m'` for the next pair's `m'`. So the writer records the read
  separation's quotient, contracted by `−1/5`. An all-1 tape would have
  an attracting fixed separation, but for the `D1` 1-route (`m ≤ 5`) it
  needs `s − 12j = 12m − 94`, which puts the blanks under about 6 cells
  apart; not run.
- **Each intervening 0-read adds 100 to the next production's gap [ran,
  `grow/wmap.py 6,25,5,25,16,25,7`].** The gap from a 1-read's last datum
  to the next 1-read's first goes from 62 to 164 across one 0-read (7
  leaders, 2 chars: phase `4242 − 42 = 50 · 84`, so `Δk = 50`, `n` + 100,
  plus 2 from the next pair's `j = 1`). The reader skips that gap, so the
  count is written and never read.
- **Four bands, both opening classes, every good route [ran,
  `grow/farscan.py`; `out_farscan.txt` (38), `out_farscan52.txt` (52)].**
  `n = 0..560` (to about 1,570 cells), clean model first, exact check on
  every clean route whose next pair opens at the same class. 288 good
  routes, exact = clean on all of them:

  | band (about `n`) | 0-reads (`Bbar`, `B~w4`, `C2`'s `B~w10`) | 1-reads (`D1`'s `B Bbar A`, `C1`'s `B B~w2 A`) |
  |---|---|---|
  | 0 (to 120) | 0 data | 2 (`c*` at 80, then one leader) |
  | 1 (140–260) | 1 (a leader at 80) | 1 (`c*` at 80, the next leader opens) |
  | 2 (285–400) | 0 | 2 |
  | 3 (425–540) | 1 | 1 |

  Opening 52 is the same with the leader crossing at 10. No good route
  has 3 data, and no clean route at all puts a leader at 66 except
  `F + Ebar → G1 A~w12` (`n = 263, 269, 545, 551`), whose `A~w12`
  crosses two chars and is absorbed by the third: a jam.
- **Why `Q` never reaches 66 [hand, from the table].** Every move of `Q`
  is a multiple of 42: 0-reads by width (above), 1-reads because in every
  `A`-emitting route the emitted `A` sits on the leader grid mod 42
  (`G ≡ 60` or `18`). So the 38-world visits `{38, 80}` and the 52-world
  `{52, 10}`; a streak of two needs 66 (or 24), 28 away. The mod-42 lock
  is observed in all four routes over four bands, not derived; `B`, `C`
  and `D` phases are only defined mod 14, so it isn't an ether invariant.
- **`g ≡ 4` can't hold a read point [hand + read, `out_routes_wide.txt`].**
  At `g ≡ 4` a crossing at 24 or 80 is followed by absorption at 52, and
  10 and 66 map to each other: a ghost, crossed by every later leader.
  It drifts by `η(66) − η(24) = −84` (5.6 cells) per two leaders, away
  from char 2, so nothing ever closes it. So at most one crossing per
  read, at most 2 data per pair. In the exact sweep at `g = 760` the
  good routes from 38 open the next pair at 52, and from 52 (where the
  remnant is a `C3`) every route floods (a ghost, 17 data) or jams.
  The "two-state reader" goes one step and dies [dead].
- **`E3` writes are fatal [ran, `grow/e3.py`].** An `X` datum that has
  just crossed a char meets an `E3`: class 10 gives `Ebar A` with the new
  char at `d = 77`, class 24 `Ebar A` at `d = 7`, class 38 an `E2`. The
  surviving `A` is in the imprint relation with the new char, so it does
  write a second char. But the next `X` datum dies at a 77, and turns a 7
  into a 63 (going `Y`), at which every later `X` datum dies. `F` and
  `E`-speed blanks can't share a uniform stream either (an `E`-speed blank
  overtakes an `F` at 7/45 cells per step) [dead]. The other left-movers
  in the library don't help either (swap `catalog.py`): `A + B` leaves
  nothing, `A + Bbar` a `B~w10`, `A + E1` a `D1` or `C3`, `A + E2` an `E1`,
  and `A + G1` either passes (`G1 A`), dies (`Ebar C1`, `C3 D2`, `B~w2`)
  or leaves `F C1 A`. Only `F`, `E3` and `E4` keep the datum beside a new
  `Ebar`.
- **The tight 35-pair wrecks the tape on its left [ran,
  `grow/tripmid.py 3 2 3000`].** With three 21-chars before it, one `X`
  datum fires it (three `A`s go right, as in the spacing lane), and its
  `B~w2` turns the char on its left into an `A~w4` cascade; by 3,000
  steps the left part holds `E2`, `E1` and `F` junk at irregular
  spacing. So the tripler only works as the first pair of the tape,
  which is the read point, and it can't get there: every `X` datum
  emitted after it is written fires it. No blank writes a 35 for an `X`
  datum anyway (tag lane) [dead].
- **A `B` from the right does make data without eating chars, but not
  usefully [ran, `grow/bwave.py`, swap `catalog.py Ebar B`].** `Ebar + B →
  B~w10 Ebar A~w12` in both classes: the char survives (moved by
  `(13, 14)`) and two `A`s' worth go right, the finite lane's
  multiplier. One `B` sent into a 9-char tape gives 4 data and leaves the
  tape at gaps 155, 81, 105, 77, 105, 45, 44 (from 85 each) with a `?w8`
  in it. `Bbar` from the right turns the char into `E1` and `C2`.
- **Leader words of period 2 or more lift the streak cap [hand,
  `grow/streaks.py`].** Over every necklace of gap classes (`≡ 4 mod 14`),
  the longest crossing streak with no ghost is 2 for period 1 (only
  `g ≡ 18`), 5 for period 2 (`(60, 74)`), 7 for period 3, 9 for period 4.
  The gun's own streams don't qualify: the pristine stream (`46`) has the
  ghost `10 ↔ 24`, and the escorted one, `(60, 32)` (supply lane's
  `γ = (1, 5)`), has `24 ↔ 80`, which is the escort itself. Arithmetic
  only: the remnant chemistry for such words hasn't been run.
