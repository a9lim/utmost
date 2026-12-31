# Zigzag 5: `0LA0RB_1RA0LC_1LD---_1LB0LD`

Started 2026-12-27. Machine 5 of "The zigzags" in [`4x2-docket.md`](4x2-docket.md).
Probes: [`zigzag5.py`](../docket4x2/zigzag5.py),
[`zigzag5rec.py`](../docket4x2/zigzag5rec.py). Marks: **[ran]**, **[hand]**,
**[open]**, **[lean]**.

**Closed** in §4 by scanning right. The original leftward calculation follows.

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

## 4. #31 decided by scanning right [lean, 2026-12-31]

For `0LA0RB_1RA0LC_1LD---_1LB0LD` (573931921), the rightward scans
have a useful length bound. The proof is in
[`Narrow/N31/`](../../lean/Decidability/M4N2/Narrow/N31/).

Start X(w) in B on 0w, with the right word in reading order. Record
the state b, c or d on the first return to the left half, and the
new right word. A stop means a halt or entry into the glider.
Empty and singleton 1 stop. Otherwise the rules are

    X(11w) = d 010w
    X(10w) = d 0x, c 0x or stop   on X(0w) = d x, b x or c x
    X(0w)  = b 1x, d 1x or X(x)   on X(w)  = d x, c x or b x

Stops propagate. To see the middle rule, B on 00w takes two steps
to A on 10w, leaving the left half alone. B on 010w takes just one
step to the same scan with an extra 1 on the left. The last rule
uses the same idea with an extra 0.

A return on w has length |w|+1. In the last rule the nested call
is therefore the same size as its parent. But every b return starts
with 1, so at each length prove totality first on leading 1 and
then on leading 0.

At B on blank left with right word w, run X(w). A b return with x
gives the next word x, a d return gives 1x, and a c return gives
11x. The latter immediately gives 1010x. Thus after at most two
visits the word starts in 1. Measure the part after that 1.
With P = 010 it suffices to show these three decreases.

    1w → Pw
    0w → 0x       if X(0w) = d x
    0w → P0x      if X(0w) = b x

**Finding the measure.** Count positions where consecutive bits
are equal. A scan on the right can remove such positions and
often preserves the count, but c can add one at the frontier.
Keep the lengths of two alternating stretches modulo four instead.
Starting at bit 0 and a single counter 0 at the far end, prepend bits.
On a change of bit increment the first counter mod 4, and on an
equal bit push a new counter 0 and keep at most two counters. This
gives 36 reachable colors. Fit nonnegative edge weights and a final
bonus by linear programming. Merging states while keeping feasibility
leaves 12 colors.

For each input color, output color and return state the search also
fits a bound on output cost minus input cost, before the bonus.
The rules above give linear inequalities on those bounds. In the
nested case add the two bounds and subtract the weight of the
initial zero. `Cost.lean` checks the resulting tables exhaustively
in the kernel. `Bounds.lean` derives the three decreases by induction
on scans. No search code enters the proof.

Finally process the remaining left half by induction on its length in
B, C and D. From A cross the leading zeros to the first 1 or escape
on blank left. The only other nonhalting case needed is the three-step
glider of §3. `lake build Narrow2Batch` checks `N31.decider` and
`N31.decided` with only `propext` and `Quot.sound`.
