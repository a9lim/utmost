# Zigzag 5: `0LA0RB_1RA0LC_1LD---_1LB0LD`

Started 2026-12-27. Machine 5 of "The zigzags" in [`4x2-docket.md`](4x2-docket.md).
Probes: [`zigzag5.py`](../docket4x2/zigzag5.py),
[`zigzag5rec.py`](../docket4x2/zigzag5rec.py). Marks: **[ran]**, **[hand]**,
**[open]**.

`A`: 0 → 0LA, 1 → 0RB. `B`: 0 → 1RA, 1 → 0LC. `C`: 0 → 1LD, 1 halts.
`D`: 0 → 1LB, 1 → 0LD.

## 1. Visits to the left [hand, ran]

Visits are entered in any state and come back in `A` (from `B` on 0) or `B`
(from `A` on 1). After a visit comes back, the cell it left from does one
of two things. If it holds 0: back in `A` it visits again in `A`, back in
`B` it becomes 1 and the head moves on in `A` (call this `loop0`). If it
holds 1: back in `A` it becomes 0 and the head moves on in `B`, back in
`B` it becomes 0 and visits in `C`, then goes on as `loop0` (call this
`loop1`). Words are written nearest first:

    LA(0^k 1 v) = A, 1 0^k v  (k >= 1);   LA(1 v) = B, 0 v;   LA(0 0 0 ...) never ends
    LB(0 v) = A, 1 v;          LB(1 v) = loop0(LC(v))   (cell := 0)
    LC(1 v) = halt;            LC(0 v) = loop1(LD(v))   (cell := 1)
    LD(0 v) = loop1(LB(v));    LD(1 v) = loop0(LD(v))   (cell := 1, resp. 0)

Checked against simulation, every word to 11 cells, all four states, no
disagreement [ran]. `LA` only moves the first 1 up to the top, and it runs
left for ever on a word with no 1: that is the run to the left of the
closed set. `LB` always comes back in `A`, `LD(1 v)` in `A`, `LD(0 v)` in
`B`. Every call is on a strict suffix except one: in `LC(0 0 v)`, `LD`
comes back in `B` and `loop1` calls `LC` on the word `LD` left. Unfolding
it, that call needs `LD` on the tail of what `LB(v)` left, which is a
strict suffix of the original word when `v` starts with 0 and, when `v`
starts with 1, is `LD` on (nearly) the output of `LC` on a strict suffix.
The word can grow (`LC` on blanks leaves `1 0 1 0 1`), so length is not a
measure. [ran]: visits in `B`, `C`, `D` end on every word to 13 cells (the
longest in 173 steps, about quadratic in the length), and those in `A` end
whenever the word has a 1.

## 2. The run is a walk to the right [hand]

A cell reached for the first time from the left, in `A` or `B`. `A` on 1
writes 0 and moves on in `B`. `B` on 0 writes 1 and moves on in `A`. `A`
on 0 visits in `A`, and `B` on 1 writes 0 and visits in `C`, then
`loop0`. `LA` coming back in `A` leaves a word that starts with 1, so the
next `LA` comes back in `B`. So each cell gets at most three visits, unless
an `LA` meets a word with no 1, which is the run to the left.

## 3. Over blanks it glides [hand]

`A` arrives on a blank (a `B` arriving writes 1 and sends `A` on). With
left word `1 w`, `LA` comes back in `B` with `0 w` and the cell becomes 1.
With left word `0^k 1 w`, `LA` comes back in `A` with `1 0^k w`, and a
second `LA` comes back in `B` with `0^(k+1) w`; the cell becomes 1. So `A`
meets the next blank with left word `1 0 ...`, the lone 1 moves right one
cell every three steps, and the visits never read past the first 1: the
glider. With no 1 on the left, `A` runs left for ever.

So the machine is decided by simulation (halt; `A` with nothing but blanks
to its left; or `A` on a blank right of everything with `1` directly left)
as soon as visits in `B`, `C`, `D` are known to end: the same kind of
question as zigzag 4, with lighter nesting. [open]
