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

(in progress)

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
    phase gap to the first leader the exhaust spares. A band shift adds 7
    leaders to both, so `(c_A, G mod 84)` is fixed per route. Both
    `A`-emitting routes seen (`D1`: `B Bbar A`; `C1`: `B B~w2 A`) have
    `c_A = 80`, `G ≡ 60`, so `Q = 80`: one crossing, then 38.
  - So in the clean model at `g ≡ 18` data per pair is 0, 1 or 2, and a
    third datum needs an `A`-emitting route with `G ≡ 74` (`Q = 66`).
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
