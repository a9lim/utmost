# #18, #19, #33: wall lemmas over the words with no `00` (heavy8 lane, 2026-12-29)

The three holes of `4x2-steppot.md` §8.5 and §9 whose excursions read the region as a
lazy-Fibonacci numeral. All three have their frontier on the left; the tools reflect them
(`../docket4x2/fib/fx.py`), so the region is right of the wall (cell 0) and an excursion starts on
cell 1.

| hole | table | reflected |
|---|---|---|
| #18 | `---1LB_1RC0LB_0RB0LD_1LA1LD` | `---1RB_1LC0RB_0LB0RD_1RA1RD` |
| #19 | `---1LB_1RC0LB_0RB0LD_1LA0LD` | `---1RB_1LC0RB_0LB0RD_1RA0RD` |
| #33 | `---1LB_1LA1LC_1RD0LC_0RC0LA` | `---1RB_1RA1RC_1LD0RC_0LC0RA` |

Tools: `../docket4x2/fib/` (`fx.py` the library, `span.py`, `trace.py`, `rec18.py`).

## 1. First readings [ran, hand]

- **The counter is lazy Fibonacci.** Weights `1, 2, 3, 5, 8, …` on cells `1, 2, 3, …`; the words
  with no `00` (up to trailing blanks) are exactly the lazy representations, one per number. On
  #18 and #19 `E_B` (on #33 `E_C`) is the successor: `1^k 0 v ↦ alt_k 1 v`, the swept 1s coming
  back alternating (`…0101 0`, the cell next to the new 1 a 0). From blank the region runs
  through every number in order. Every other excursion that comes back also raises the value.
- **The exit state is the result's first cell** (#18, #19: exits are `B0 → 1LC` and `C0 → 0LB`, so
  `C` leaves a 1 behind and `B` a 0). That makes #18's excursions a recursion on lists with no
  flag (`rec18.py`, exact against the machine on every no-`00` word to 14 cells, all three entry
  states):
  - `inc(0v) = 1v`, `inc(1v) = (¬h) :: u` for `u = inc(v)`, `h` its head (`E_B`);
  - `E_A(0v)` halts, `E_A(1v) = G(inc v)`;
  - `E_D(0v) = G(E_A v)`, `E_D(1v) = G(E_D v)`;
  - `G(u) = (¬h') :: u'` with `u' = inc(u)` (`= 1 :: tail u`) when `u` starts with 0 and
    `u' = E_D(u)` when it starts with 1.
  The one call that no length measure takes is `E_D(u)` on a result `u` starting with 1.
- **"Grows by at most 2" breaks at 16 cells** on #18: `E_D(0101101111101011) =
  1011101111011010101` (3 cells longer). On #33 the growth is 5 already at 12-13 cells and the
  overshoot 13 at 14 cells (`span.py 33 14`). Every exit word to 16 (#18) and 14 (#19, #33) cells
  has no `00`.
- Steps per excursion are linear in the word (#18: at most 247-265 at 16 cells).
