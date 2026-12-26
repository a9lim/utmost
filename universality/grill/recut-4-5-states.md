# Recutting ais523's `(2, 14)` for four and five states

Started 2026-12-25. Target: a standard universal machine at `(4, 5)` or
`(5, 4)` (20 entries) on the Grill Tag architecture of `../2x14.md`.
Scripts: `../scripts/grill/recut-45/`. Notes are appended as the work goes;
later sections may correct earlier ones. Marks: **[hand]** argued by hand,
**[ran]** simulated here, **[open]** not settled.

## 0. Where the 26 entries of the `(2, 14)` go

| part | symbols | entries | what it buys |
|---|---|---|---|
| register | `e p P q` | 6 | prefix XOR; left end `e`; `q` is a zig-zag that a third state would replace |
| block marks | `> <` | 4 | transit of the consumed cells, blocked and double-blocked, restore on return |
| word, idle | `i I` | 4 | pass (state 0), dequeue (state 1) |
| word, extending | `x X` | 4 | invert going right, in either command state |
| word, transit | `a A` | 4 | return left: to `x` (state 0) or to `i` (state 1) |
| ends | `_ o` | 4 | `o` marks extending; append; halt |

The three letter pairs encode (a) the direction of travel, because both
states are spent on the command, and (b) the mode. With a dedicated
left-moving state (a) is free, so `a A` is the pair more states take over
outright. The mode (b) has to survive the head's trip into the register, so
it must be on the tape whatever the number of states.

## 1. Building blocks worked out by hand (before any simulation)

**Register with three states, no quirk [hand].** `L` walks left, turns on the
blank, `R0`/`R1` carry the running XOR back. Two forms:

- no-flip: `L` passes bits; `(R0,0)->0 R0`, `(R0,1)->1 R1`, `(R1,0)->1 R1`,
  `(R1,1)->0 R0` (cell := acc xor cell, acc := the same).
- flip-in (Wolfram/ais): `L` flips every bit; `(R0,1)->0 R0`, `(R0,0)->1 R1`,
  `(R1,1)->1 R1`, `(R1,0)->0 R0`.

Both are the map prefix XOR; 7 entries, no end marker (the blank is the left
end), no spurious command. In the 2-state machine the blank is taken, hence
`e`; and `q` is a zig-zag standing in for the missing state.

**Leading zeros are transparent [hand].** In the no-flip form a `0` cell at
the start of the sweep stays `0` and leaves the acc alone. A cell appended at
the *end* of the register is not transparent: it integrates the command
stream (out'(t) = out'(t-1) xor out(t)). So consumed word cells cannot simply
be relabelled as register cells in the standard layout (register left of the
word, sweep toward the word); they can in the reversed layout (sweep away
from the word), at the price of carrying the command back across the
register.

**A register of length 2^n is a delay line [from the answer, hand].**
out(t) = stored(t - 2^n) xor carry-in(t), and the stored bit is replaced by
the output. A carry-in of 1 edits the program permanently, so the sweep must
always start with acc 0.

**Inversion can be done by the return trip [hand].** If word bits and
register bits are the same symbols and `L` flips, the return over the word
inverts it for free; "append 1 then invert the old part" is `vt`.

**Grill Tag with unconditional inversion [hand].** A run `vt^(2n+1) vd` has
2n+2 inversions, an even number. So for Grill Tag proper (not for all of
`a vd vt`) a machine may invert on every command, blocked or not.

**Grill Tag as `a v (vf)^(2n+1)` [hand].** Dequeue raw, invert the rest, then
2n+1 times "append 0, invert the old part". The k-th appended 0 is inverted
2n+1-k more times: `0 1 0 ... 0`. Total inversions 2n+2. So the dequeue can
come first in the command (no pending inversion) if the appended symbol is 0.

**Difference coding [hand].** With d_i = w_i xor w_(i-1), the production
`0(10)^n` is `0 1^(2n)` and the mode after a dequeue is mode xor d: a
consumed 1 toggles the mode, a consumed 0 keeps it. No inversion sweeps at
all. Corner: the first appended cell is 0 only if the last word bit is 0;
false for an initial word ending in 1, or when the word empties on a 1.

## 2. Entry accounting for natural designs (hand, not yet run)

- Standard layout, separate symbols: register 7 + transit of a garbage block
  3 = 10 before any word logic. Word logic with a kept current bit and
  inversion: arrive 4, invert sweep 4, right end 2, return 2, halt 1 = 13.
  Total 23+.
- **Skeleton A, `(5, 4)`**: states `L R0 R1 E0 E1`, symbols `_ 0 1 S`.
  Shared bits; `R_c -> E_c` on the first `S`; `E_c` pass `S` and bits;
  `(E1,_)` appends; `L` returns flipping. 18 entries, does `vt` and `v` on
  every command. Missing: mode and dequeue, with 2 spare entries
  (`(R0,_)`, `(R1,_)`). The crossing states cannot tell the head cell from
  any other bit.
- **Skeleton B, `(3, 5)`**: states `L R0 R1`, symbols `_ p P 0 1`. `R_c`
  XOR on `p P`, pass on `0 1`, append on `_`; `L` flips all. 15 entries,
  the whole of `(3, 5)`. A fourth state gives 5 more. Missing: garbage,
  mode, dequeue; and every `(L|R, p|P)` entry is committed to the register,
  so a mark written in register symbols can never be erased except by the
  fourth state.
- **Skeleton C, reversed, `(5, 4)`**: XOR sweep leftward by `L0 L1`, command
  carried back by `R0 R1`, which pass bits; the same four pass entries serve
  the trip back across the register and the trip across the word. `W`
  returns over the word. 17-18 entries. Consumed cells can become leading
  zeros of the register if the boundary `S` hops over the head cell.

The recurring obstacle: a state that crosses the word by "pass" entries
cannot act on the head cell, so the head has to be recognised from the cell
before it, and the mode has to be told to the state that reaches the right
end. Each costs entries or a symbol.

## 3. Second round of hand analysis (still before simulation)

**The 20-entry budget [hand].** Register 7 (three states), crossing the word
with one bit in the state 4, right end 2, return 0 to 2, transit of consumed
cells 0 to 3, mode and dequeue 3 or more. So 20 needs almost every entry to
do two jobs. States do not save entries by themselves: with a direction bit
in the state the three letter pairs of the `(2, 14)` become two, and the
word still costs 12 entries.

**Gate cells [hand].** A register-symbol cell `G` standing in the word region
obeys the XOR entries: the state leaving it is `c xor G` and `G` takes that
value. So with `c = 0` it is a free mode gate (leaves in state `G`, `G`
unchanged), and with `c = 1` it toggles. A run of `c = 0` commands therefore
sees a stable mode at no cost in entries. This is the sharing the `(2, 14)`
does not have. Its limits:
- garbage cannot be register symbols (a carry of 1 pollutes zeros), so
  consumed cells need a non-register symbol;
- the gate gives XOR, not AND: the `c = 1` command must be intercepted
  before it reaches the gate, by a mark with free entries.

**Traps [hand].** In the no-flip form `R0` passes `0` unchanged, so a word
written in symbols that `R0` passes can be crossed by the XOR state itself;
a `1` cell turns `R0` into `R1`, and what `R1` does on the next cell is a
free entry. Three states and four symbols (`L R0 R1`, `_ 0 1 S`) then hold
register, crossing, return, right end and gates in 12 entries. What breaks:
the entry `(R1, S)` is reached both by `c = 1` at the boundary and by a
trapped `c = 0`, and the two need different actions.

**Padding [hand].** The register has period 2^m, so the command string of a
program must be padded to a power of two. `a vd vt` has no neutral command.
The `(2, 14)` pads with commands ignored while blocked, and needs
double-blocked for that. Any recut needs its own neutral stretch; a design
that only does "dequeue" and "gated append" cannot pad. This costs entries
that the first accounting missed.

**Design M46 (four states, six symbols), first complete design [hand].**
States `L R0 R1 Q`; symbols `_ 0 1` (register, gate), `S T` (word, garbage),
`M` (pointer). Tape `PROG garbage M G word`. `R_c` XOR on `0 1`, cross `S T`
swapping them (inversion), `(R0,_)` appends logical 0, `(R1,_)` turns.
`(R0,M)` passes, so `c = 0` meets the gate: `vf` when `G = 0`, `v` when
`G = 1`. `(R1,M) -> S R Q`, `(Q,0|1) -> M R Q`, `(Q,S) -> 1 R R1`,
`(Q,T) -> 0 R R1`, `(Q,_)` halts: dequeue raw, move the pointer, set the
gate, invert the rest. Language `a v (vf)^(2n+1)`. 23 entries of 24. No
padding yet.

## 4. Target fixed by the coordinator (2026-12-25)

`(2, 14)` is now proved in Lean, and the bridge is generic: a recut machine is
universal as soon as it has a `GrillTagUTMWitness`
(`lean/Utmost/GrillTag.lean`): **one** start state, an `encodeTape` for every
nonempty list of runs and every word (the empty word included), and the
machine halts on that tape exactly when Grill Tag empties the word. So the
encoder here must take every program, which makes padding a requirement and
not a nicety.

## 5. Third round of hand analysis: padding, and what it costs

**No neutral command [hand].** In every design below the two commands are a
gated append (`c = 0`) and a handler (`c = 1`). Blocked, a pair of `c = 0`
is neutral (two inversions); extending, nothing is. A program-level fix
(dummy runs, doubled words) fails because every grill has odd length and
the place a production lands is data-dependent.

**Three forms are not enough [hand].** With forms X (extending), B (blocked)
and N (extending, handler consumes at once) and one handler map `h`, pads
must sit in B in both kinds of step, the number of handler calls must be
the same in both, and `h` must reach a consume from B. Chasing the cases:
`h(B)` must be B again after the calls that follow a blocked step and must
change an extending form into B in the same number of calls; every
assignment contradicts one of these. So the recut needs a second neutral
form (the `(2, 14)` has double-blocked) or a way to make a call neutral.

**Gate cells cannot stack [hand].** A second blocked form built from two
gate cells fails: `R1` crossing a second register cell obeys XOR, so `1 1`
lets the run through and `1 0` turns into `1 1`. With six symbols
`_ 0 1 S T M` every candidate second form (`0 1`, `M M 1`, `1 M 1`, a blank
gate, a flag at the right end) breaks on one of: XOR cancel, the entry
`(R1, M)` being reached by a trapped `c = 0`, or `(R0, _)` appending.

**The phase trick [hand].** A word-symbol cell `b` right after the register
is swapped by every `c = 0` run that crosses it, so its symbol at the time
of a `c = 1` is a function of the program alone. If `R1` *reads* it (lands
on it), `(R1, S)` can be the real handler and `(R1, T)` a no-op, and any
number of `1`s after a real call are neutral: padding for two entries and
no extra form. Cost: `R1`'s two word-symbol entries are spent on the phase,
so `R1` cannot also be the non-appending crosser or the landing state of a
gate trap. That forces a scanner state and a consumer state (five states)
and a blocked gate that is not `1` (a sixth symbol).

Designs that follow from this, to be run:
- `M46` four states, six symbols, 23 entries, no padding (programs whose
  command string has length 2^m only).
- `M47` four states, seven symbols, 27 entries: `M46` with garbage as a run
  of `M` and a second blocked gate `N` (double-blocked).
- `S56` five states, six symbols, 24 entries: scanner `Q`, consumer `C`,
  gate in `{0, N}`, phase cell.
- `S55` (five states, five symbols, 23 entries) is `S56` with the gate in
  `{0, 1}`. It breaks: a blocked run is trapped at `1` and `R1` lands on the
  head cell, where the phase entries act on a data bit (`S`: invert the
  word; `T`: nothing).

## 6. First simulations [ran]

Harness: `../scripts/grill/recut-45/harness.py` (table syntax, repo-format
emitter, Grill Tag reference, register encoder, word-by-word check).
Designs: `../scripts/grill/recut-45/designs.py`. The register is the clean
three-state one of section 1 (no-flip form); `register(cmds)` is
`xor_encode` of the command string itself, checked against `xor_outputs`.
Start state `L` (state `A`), head on the blank left of the register.

Test of point 3: 400 random systems per design (runs drawn from
`[0,0,0,1,1,2,3]`, one to six runs, words of zero to eight bits, seed 45),
the word read at every dequeue and compared with the reference; a system
counts as running on after 300 dequeues. An entry the table does not define
is an error, not a halt.

| design | cell | entries | programs | result |
|---|---|---|---|---|
| `M46` | `(4, 6)` | 23 of 24 | command length `2^m` only | 266 halt, 134 run on, all agree; 783 drawn programs not encodable |
| `M47` | `(4, 7)` | 27 of 28 | every program | 257 halt, 143 run on, all agree |
| `S56` | `(5, 6)` | 23 of 30 | every program | 257 halt, 143 run on, all agree |

All three passed on the first run. Tables (states `L R0 R1 Q [C]` = `A B C D
[E]`; symbols in the order listed):

- `M46`, symbols `_ 0 1 S T M`:
  `0RB1LA2LA3LA4LA5LA_3LA1RB2RC4RB3RB5RB_0LA2RC1RB4RC3RC3RD_---5RD5RD2RC1RC---`
- `M47`, symbols `_ 0 1 S T M N`:
  `0RB1LA2LA3LA4LA5LA6LA_3LA1RB2RC4RB3RB5RB6RC_0LA2RC1RB4RC3RC5RD---_---2LA5RD6RC1RC5RD2LA`
- `S56`, symbols `_ 0 1 S T N`:
  `0RB1LA2LA3LA4LA---_3LA1RB2RC4RB3RB5LA_---2RC1RB4RD4LA---_0LA3RE---4RD3RD3RE_---------5LA1RD---`

**`M47` in words.** Tape `_ PROG M..M G word`. `S`/`T` are word bits 0/1.
The gate `G` has three forms as in the `(2, 14)`: `0` extending, `N` blocked
since the dequeue, `1` stopped. Command 0 passes the `M`s and meets the
gate: on `0` it stays `R0`, crosses the word inverting it and appends `S`;
on `1` (an XOR entry, free) or `N` it becomes `R1`, which crosses inverting
and does not append. Command 1 is caught on the first `M` by `Q`, which
walks to the gate: `0 -> 1` and `N -> 1` (stop), and on `1` it dequeues:
gate becomes `M`, the head cell becomes the new gate (`T -> 0`, `S -> N`),
`R1` inverts the rest. Run `n` is `1 0^(2n+1) 1 0^j`, `j` even, all padding
in the last run; a program with an odd number of runs is written twice so
that the total is even. Start gate `1`.

**`S56` in words.** Tape `_ PROG b garbage G word`. `b` is a phase cell in
word symbols. Every command 0 crosses and swaps it; command 1 lands on it:
on `S` it is the dequeue (and sets `b = T`), on `T` it turns back. So `1`s
after a dequeue are padding, with no parity condition, and the `2n+1`
commands 0 of the run bring `b` back to `S`. `Q` scans the garbage to the
gate (`0` or `N`), turns it into garbage, `C` reads the head: `T` makes the
gate `0` and `Q` goes on to invert the rest; `S` makes it `N`, where `R0`
turns back. Run `n` is `1 1^j 0^(2n+1)`.

**`RV46`, a second `(4, 6)` machine without padding [ran].** Reversed
layout: tape `B GER 0..0 [B] word`. The register is swept *leftward* by
`L0`/`L1`, so consumed cells written as `0` are leading zeros and cost no
entry; `R0`/`R1` carry the command back over the bits unchanged. The left
end of the register is a `B`, not the blank, which frees `(L1, _)`: `L1`
doubles as the crosser that inverts without appending. A `B` before the
head is the blocked mark, on which `R0` turns back (no inversion when
blocked). `R1` lands on the head and is the handler. Symbols `_ 0 1 S T B`,
states `L0 L1 R0 R1`, 23 entries of 24, same language as `M46`
(`1 0^(2n+1)` per run):
`---1LA2LB3LA4LA5RC_0LA2LB1LA4RB3RB5RD_3LA1RC2RC4RC3RC5LA_---1RD2RD5LA1RB1RD`.
Test: 266 halt, 134 run on, all agree; like `M46` it takes only programs
whose command string has length `2^m`.

Repo parser (`cargo run --release -q -- parse`): `M46` 4 states, 6 symbols,
22 instructions; `M47` 4, 7, 26; `S56` 5, 6, 22; each with `has_halt=true`
and the canonical string equal to the one above.

## 7. Where the entries go, and why 20 was not reached

**The frontier table changes what is worth having.** `(5, 5)` is already
`U★` in this repository and `(4, 6)` is `U` by Rogozhin, not kernel-checked.
So of the machines above only `M47` would move cells if proved: `(4, 7)` and
`(4, 8)` are not under any `U★` cell today. `S56` is dominated by `(5, 5)`.
A complete `(4, 6)` machine would upgrade a cell; `M46` and `RV46` are one
missing mechanism (padding) away from it.

**What a complete machine needs [hand, confirmed by the three that run].**

| job | cheapest form found | entries |
|---|---|---|
| register | three states, blank as the end | 7 |
| return over the word | `L` passes `S T` | 2 |
| crosser that appends | swap `S T`, write at the blank | 3 |
| crosser that only inverts (once per run with a 1) | a second state's `S T _` | 3 |
| head: read it, set the mode, halt | `S T _` in a handler state | 3 |
| catch command 1 before the word | a pointer symbol, or a phase cell | 2 to 4 |
| mode visible to command 0 | gate in register symbols: free; else 1 or 2 | 0 to 2 |
| padding | third form (3 or 4) or phase cell (2, but see below) | 2 to 4 |

Sum: 22 at the least. `S56` is 23, `M47` is 27, `M46`/`RV46` are 23 without
the last row. I found no sharing that brings a complete machine to 20, and
none that brings one into six symbols with four states.

**The second inversion is forced [hand].** With one kind of trip (invert
and append) a run that appends `k` cells inverts the old word `k` times; a
grill has odd length, so the word comes out inverted. Fixes that fail:
- frame bookkeeping (let the word stay inverted): the frame then depends on
  the data, since only runs with a 1 flip it; making blocked runs flip too
  inverts the meaning of the head in every other run.
- even-length productions: `(1 0)^m` ("anti-grill") carries no
  information, the word is one alternating string.
- difference coding: the production becomes `0 1^(2n)`, again one odd cell
  out, now an append of the other symbol.
So a second kind of trip is needed, three entries.

**Padding is forced, and cannot be done in the encoding [hand].** The
round trip of any left-to-right two-state sweep with a one-state return is
an automorphism of the binary tree, so its orbits have length `2^m`:
prefix XOR is not special. A rotating register would have any period but
needs the output carried back (two more states). In the encoding: a block
code `0 -> P0, 1 -> P1` with dead program slots would need the productions
`P0 (P1 P0)^n` to be made of a bounded number of alternating strings, which
forces `P1 P0` alternating and then no cell of the code is constant, so no
slot is dead; the total command length comes out `2 q (sum of n_i + 1)`
with `q` odd.

**Padding needs three forms or a phase cell, and both cost a symbol at
four states [hand].**
- Three forms (`M47`, as in the `(2, 14)`): extending, blocked, stopped.
  Extending -> stopped is free with an XOR gate (`0 -> 1`). Blocked must
  differ from stopped, because the same command (the handler) must leave
  one alone and dequeue on the other. With the gate in `{0, 1}` the third
  value has to be a new symbol: every two-cell stand-in (`0 1`, `1 0`,
  `1 1`, `1 _`, `1 M`, a kept spent head) either cancels under XOR, is
  filled by `(R0, _)`, sends a trapped `R1` to the handler, or needs a state
  with free `S T` entries to step over it.
- Phase cell (`S56`): `R1` must *land* on the cell, so `R1`'s `S T` entries
  are spent and `R1` can no longer be the crosser that a `1` gate sends
  into the word. Then the blocked gate needs a symbol with a free `R0`
  entry (`N`), a scanner has to walk from the phase cell to the gate, and
  its `S T` entries are spent too, so the head needs a fifth state.
- Reversed layout (`RV46`): the garbage is free but the marks are not. The
  extending form has no mark cell at all, so "stop" has nowhere to be
  written; a kept head that the appends turn from `T` to `S` gives the
  stopped form in the extending branch for nothing, but the blocked branch
  still needs two forms on one cell.

**Other dead ends, one line each [hand unless marked].**
- Consumed cells as register cells in the standard layout: they integrate
  the command stream.
- `(5, 4)`: with four symbols the word must share `0 1` with the register;
  every `0 1` entry of every state is then spent (XOR, pass, return) and no
  state can act on the head cell.
- Reversed layout in `(4, 5)`: 18 entries, two free, no mode: a blocked
  mark must stop `R0`, and `R0` passes `0 1`, crosses `S T` and appends on
  the blank.
- Kept head as the mode (`R0` turns on `S`, hands a `T` to a crosser), five
  states and five symbols, 21 entries: no state left for the second kind
  of trip, and the padding has no cell.
- Level semantics (no pointer, command 1 toggles the gate, a returning
  state reads the level): with the gate at 1 one of the two commands
  yields an appending trip.
- Blank as blocked gate: `(R0, _)` is the append entry and fills it.
- Hole after the gate: stable only while blocked; `L` returning across it
  takes it for the left end.
- Trap skeleton (word crossed by `R0`, a `1` cell turns it into `R1`):
  `(R1, S)` is reached both by command 1 at the boundary and by a trapped
  command 0.

## 8. More runs, and a route to `(4, 6)` that does not need padding

**Edge cases and a second random test [ran].** On `[0]` with the empty
word, `[0]` on `0`, `[0]` on `1`, `[3]` on `111`, `[1]` on `1`, the wiki
example `[0,1,1]` on `110110` (19 dequeues, halts), `[2,0]`, `[5,0,0,4,1]`,
`[0,0,0]` on `1^8`, `[7]` on `01`, `[1..7]` on `1011`: `M47` and `S56` agree
with the reference on all eleven; `M46` and `RV46` on the seven they can
encode. Second random test, 600 systems, runs from `[0,0,0,0,1,1,2,3,5]`,
one to nine runs, words up to 14 bits, 200 dequeues: `M47` 304 halt and 296
run on, `S56` 283 and 317, all agree (65,103 and 68,279 dequeues compared).

**Dead runs in compiled programs [ran, a probe; not proved].**
`../scripts/grill/recut-45/dead_run_probe.py` compiles six random
three-symbol Genera Tag systems with `../scripts/lab214/genera.py` (1,568
runs each) and runs Grill Tag for up to 46,200 dequeues. In every one,
several hundred runs are never read on a 1 (629 to 769 of them, all but
five at odd index); 542 runs are never read on a 1 in any of the six,
starting with runs 1, 3, 5, 7. This is what the wiki's construction says:
the 1s of the variable grills fall on even runs, those of the fixed grills
on a short list of odd runs.

A run that is never read on a 1 can be given any length without changing
the computation, and the command string of `M46`/`RV46` has even length
`sum (2 n_i + 2)`, so one dead run pads it to `2^m`. So:

- `M46` and `RV46` do not have a `GrillTagUTMWitness` (that asks for every
  program), but each simulates every Grill Tag program whose command string
  has length `2^m`, and the programs the bridge actually produces can be
  brought to that form if `GeneraToGrill` can show one run dead on the
  reachable words. That would make `(4, 6)` a `U★` cell with a 23-entry
  machine. It is a change to the bridge, not to the machine, and I have not
  looked at what the Lean proof of `GeneraToGrill` already knows about
  which runs are read on a 1.
- It does not help below `(4, 6)`: without padding the count is still 23,
  and the sixth symbol is the pointer (`M46`) or the blocked mark and left
  end (`RV46`), not the padding.

## 9. State at the end of this session

No machine in `(4, 5)` or `(5, 4)`.

| machine | cell | entries | takes | tested |
|---|---|---|---|---|
| `M47` | `(4, 7)` | 27 | every program, every word | 400 + 600 random, 11 edge |
| `S56` | `(5, 6)` | 23 | every program, every word | 400 + 600 random, 11 edge |
| `M46` | `(4, 6)` | 23 | command length `2^m` | 400 random, 7 edge |
| `RV46` | `(4, 6)` | 23 | command length `2^m` | 400 random, 7 edge |

Encoders (all: word bit 0 is `S`, 1 is `T`; start state `A`):
- `M47`: if the number of runs is odd, write the program twice; commands
  `1 0^(2n+1) 1` per run, then an even number of `0`s after the last run up
  to a power of two; register `xor_encode(commands)`; tape
  `_ REG M 1 word`, head on the leading blank.
- `S56`: commands `1 0^(2n+1)` per run, with `1`s inserted after the first
  `1` of the last run up to a power of two; tape `_ REG S 0 word`, head on
  the leading blank.
- `M46`: commands `1 0^(2n+1)`; tape `_ REG M 0 word`, head on the leading
  blank.
- `RV46`: the same commands; tape `B GER word` with the register reversed,
  head on its last cell.

What stands between these and the target:
1. `(4, 6)` with every program: one more gate form, or a phase cell that a
   state other than the crosser can read. `M46` has one unused entry
   (`Q, M`), `RV46` one (`L0, _`); the handler row of the three-form design
   needs seven entries (scan, three forms, two head values, halt) in a row
   of six.
2. `(4, 5)`: on top of 1, the pointer or the blocked mark must go. With
   `_ 0 1 S T` a mark can only be a register symbol among word symbols,
   which catches command 0 for free and command 1 not at all.
3. `(5, 4)`: the word has to share `0 1` with the register, and then no
   state can act on the head cell. I have no design that gets past this.
