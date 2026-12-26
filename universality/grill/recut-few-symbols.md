# Recutting ais523's `(2, 14)` Grill Tag machine for few symbols

Started 2026-12-25. One of six parallel lanes. Target: a standard universal
machine with **three symbols and at most eight states**, or **two symbols and
at most fourteen states**, simulating Grill Tag (or a superset: cyclic tag,
`a vd vt`). Scripts: `universality/scripts/grill/recut-few/`.

Marks: **[ran]** a simulation was run here, **[hand]** argued by hand,
**[open]** not settled, **[dead]** a design that broke, with the point where.

This file is appended as the work goes; the latest state is at the bottom
until a summary is written at the top.

**Status: ended 2026-12-25 at 17:12, not by a finding.** The agent was
stopped by an API safeguard a few minutes after the coordinator asked it to
write down what it had so far. No machine and no script. Section 1 is all
there is; the "design D1" it refers to was never written. Its one number:
the natural design with three symbols comes to about 12 states and 34
entries, against 8 states and 24 entries for a new cell.

## 0. Log

- (start) Read `AGENTS.md`, `universality/2x14.md`, the Stack Exchange
  answer, `lab214/probe.py`.

## 1. Design analysis before any machine (hand)

What the `(2, 14)` table pays for, and what changes with 3 symbols:

- In `(2, 14)` the two states are shared by every region and the regions are
  told apart by alphabet (4 register symbols, 10 word symbols). With 3
  symbols it is the other way round: the alphabet is shared and the regions
  have to be told apart by state. Every boundary crossing costs entries.
- **Register.** With the XOR accumulator in the state the register is three
  states and nine entries, all used: `L` (walk left over `1`,`2`; bounce on
  `0`), `R0`, `R1` (prefix XOR over `1`,`2`; leave on `0`). The Wolfram
  carry trick of the original (2 states, `q` transient) also fits 3 symbols
  with `q = 0`: the blank at the left end is read as a `q`, so the register
  grows one inert leading cell per visit and no `e` is needed. But then all
  six entries of the two states are register work and neither state can
  recognise the right end.
- **Garbage (dequeued cells).** Trailing cells are not inert under prefix
  XOR from the left (a trailing cell integrates the output stream), leading
  cells are. So dequeued cells can only be swallowed by the register if the
  scan starts at the word side, and then the command has to be carried back
  neutrally (two more states). Otherwise garbage is `0` and each crossing
  state needs an entry on `0`, which collides with `L`'s bounce on `0`.
- **Mode.** Idea used below: do not turn the dequeued cell into garbage at
  once. Keep the *current* bit `c` in place as the mode cell: `c = 2` is
  extending, `c = 1` is blocked, and "dequeue" is "erase `c`; the next cell
  is the new `c`; halt if it is blank".
- Re-encodings considered for the word: polarity cell (`b_i = s_i xor P`,
  invert = flip `P`), position parity (`s_i = b_i xor (i mod 2)`, a grill is
  a constant run opposite to the previous run), differential. All move the
  inversion to one cell but the appended symbol then depends on a cell that
  has to be carried to the tail, so the two carrier states stay.

Naive count for 3 symbols with dedicated states (design D1 below): 12
states, about 34 entries. Target is 24.
