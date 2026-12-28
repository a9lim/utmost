# Zigzag 7: `0LB1LC_1LA0RD_1LB---_1RB0RB`

Started 2026-12-27. Machine 7 of "The zigzags" in [`4x2-docket.md`](4x2-docket.md).
Probes: [`zigzag7.py`](../docket4x2/zigzag7.py) (equations, walk, glider),
[`walkabs.py`](../docket4x2/walkabs.py) and [`walkabs2.py`](../docket4x2/walkabs2.py)
(the prefix abstraction of zigzag 6, made generic; neither takes this machine). Marks:
**[ran]**, **[hand]**, **[open]**.

`A`: 0 → 0LB, 1 → 1LC. `B`: 0 → 1LA, 1 → 0RD. `C`: 0 → 1LB, 1 halts.
`D`: 0 → 1RB, 1 → 0RB.

## 1. Visits to the left end [hand, ran]

Visits are entered in `A`, `B`, `C` and come back in `B` or `D`. At a cell, a
visit has at most two sub-visits (`A` or `B` on 0, then `B` on the 1 it
wrote, which leaves; `D` leaves on either symbol), so the cell process has
no cycle. On the blank end `A`, `B` and `C` all move left over blanks for
ever (`0LB`, `1LA`, `1LB`): call that an *escape*. So, as in zigzag 6, every
visit halts, escapes, or comes back without having read past its word, by
induction on the length of the word.

The three visits reduce to one, the visit `σ` from `A` (words nearest cell
first; `flip` at a cell holding 1 exchanges `B` and `D` and writes 0):

    σ(1 1 u)   = halt
    σ(1 0 1 u) = D, 0 0 0 u
    σ(1 0 0 u) = flip at both 1s: (swap s), 0 0 0 u'     where σ(u) = s, u'
    σ(0 1 u)   = B, 1 0 u
    σ(0 0 u)   = B, 1 0 u'                              if σ(u) = B, u'
               = (swap s''), 0 u''                      if σ(u) = D, u' and σ(0 u') = s'', u''
    σ on too short a word: escape

Checked against simulation on every word up to 14 cells, no disagreement
[ran]. The only call on a word that is not a suffix is `σ(0 u')`, on a word
no longer than `0 0 u`. A `D` result always starts with 0, so that call is
again `σ(0 0 …)`.

## 2. The walk, and over blanks [hand]

A cell reached from the left in `D` is passed (`1RB`/`0RB`). In `B` a 1 is
passed (`0RD`), and on a 0, `B` writes 1 and visits in `A`. Coming back on
that 1 it is passed again in either state. So the run is a walk to the
right with at most one visit per cell. Over blanks, with `B` arriving on a
blank right of everything and left word `w`, the next arrival in `B` has
left word

    Φ(w) = 0 v       if σ(w) = D, v
    Φ(w) = 1 0 v     if σ(w) = B, v      (the arrival in D on the next blank writes 1)

## 3. The glider [hand, ran]

`Φ(1010101 x) = 00000101 x`, `Φ(00000101 x) = 1010101 001 x` and
`Φ(0010101 x) = 0010101 0 x`, and the visits read at most the first 6 cells.
So `G` = {left words that start with `1010101`, `00000101` or `0010101`} is
closed and never halts (the third is the pattern moving right over blanks
with nothing behind it). From every left word up to 16 cells, `Φ` reaches
a halt (74,766), an escape (5,621) or `G` (50,684), within 8 steps. From
20,000 random words of 16 to 80 cells it does so within 9 [ran]. So the
decider would simulate until a halt, an escape (A/B/C on a blank with
nothing but blanks to its left), or `B` on a blank right of everything with
its left word in `G`. Proving that this always happens is what is left [open].

## 4. What did not work [ran]

- **Zigzag 6's prefix abstraction** (`walkabs.py`, K up to 16): it finds a
  cycle outside the glider, for example `B:00100010101010 → B:00101000000001`.
  No real orbit follows it. The visits read through 0-runs of any length and
  through the `100` and `00` blocks that `σ` recurses on, so a word known to
  K cells leaves most visit outcomes open.
- **Runs of 0 kept by parity** (`walkabs2.py`): `σ(0^(2i+1) 1 x) = B, (10)^(i+1) x`
  whatever `x` is, so parity is the right summary for a 0-run read in the odd
  case. But in the even case the visit turns `101` into `000` and goes on
  reading, and a cycle `B:z101z → B:z101z` (`z` an even 0-run) stays. Every
  real word of that shape escapes at once.
- **A finite typing of left words**: the coarsest equivalence that keeps every
  visit's exit state and the class of the word it leaves has 1, 2, 4, 8, 15,
  28, 52, 96, 176, 322, 588, 1070, 1946, 3534 classes on words of 0 to 13 cells.
  It grows by about 1.8 per cell, so there is no finite table of visit
  behaviours. This agrees with the trail search finding no typing.

The uniform bound (9 steps whatever the length) says a finite argument
exists. The thing a proof has to handle is the deep reading of the first
few steps. `σ` parses its word from the top into `100` and `00` blocks
until it meets `11` (halt), `101` (D) or `01` (B), and what it leaves is
mostly 0s and `10`s, which the next steps read through again.
