# A queue system the register drives more cheaply than the parity queue

Started 2026-12-28 (the "cheap queue" lane). The question, upstream of any
table: is there a provably universal system whose operations cost fewer
entries off ais523's prefix-XOR register than upstream's parity queue, so
that a table fits `(12, 2)`, `(7, 3)`, `(3, 7)` or `(4, 4)`?

Earlier accounting: [`12x2-2x12-design.md`](12x2-2x12-design.md) section 4
(the family's 26 entries), [`12x2-2x12-ideas.md`](12x2-2x12-ideas.md),
[`4x4-design.md`](4x4-design.md), [`near-miss.md`](near-miss.md),
[`13x2.md`](13x2.md). Scripts: [`scripts/cheapq/`](scripts/cheapq/).

Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**, **[dead]**
(with the point where it broke).

## Log

### 1. Reading so far, and the first idea **[hand]**

The accounting of `12x2-2x12-design.md` 4 holds up on every re-encoding of
the parity queue I tried by hand first: a queue in `(1|10)*` (letters
`o = 1`, `c = 1 0`, so the front cell is always `1` and an empty pop reads
`0` at once) gets the halt for free but pays a lookahead for the letter;
the separator pays for the double zero; the `(13, 2)` pays `F` and `P`.
Each comes to 13 states.

What breaks the count is that the **return walk can do the lookahead and
the repairs** if its double-zero entry writes. Take the `(13, 2)`'s creep
turn `M0 = 1LF`, `F0 = 0RU`, but `F1 = 1LL` (no repair state): at the left
end it adds the neutral pair, and at any other `1 0 0` that `L`, `M` meet
going left it writes the left zero to `1` and goes on. That one rule is

- the delimiter fix after a push exit (`b_n := 1`, the convention of
  `sep12`: the register for `c` is `enc(not c) ++ [1]`);
- the pop's back-write, if the pop writes the marker first and lets `L`
  look: `D0 = 1RJ`, `J1 = 0RL`, `J0` = halt. On a front `o` (next cell `1`)
  `L1 L0 M1` walk home and the marker is at `m+1`; on a front `c` (next cell
  `0`) `L0 M0 F1` put `m+1` back to `1` and the marker is the `c`'s zero.

So the pop is `D0 D1 J1` with `J0` the halt, and the lookahead state is `L`
itself. Twelve states: `U V W X L M F A B I D J`, 23 instructions and the
halt, if the end of a push costs nothing. With `I0 = 1LL` it does, and the
tokens it writes are what the next section tests.

### 2. `T12a`: twelve states, 23 instructions and a halt **[ran]**

    T12a  0RA1RV_0RU1RW_0RD1RX_1RW0RU_0LM1LL_1LF1LL_0RU1LL_0RB1RA_0RI1RB_1LL1RA_1RJ1RD_---0RL
          rows U V W X L M F A B I D J, start in U on the first marker

| entry | job |
|---|---|
| `U V W X` | ais523's register in pairs `1 b`, last value `1`; `U0` push, `W0` pop |
| `L0 L1 M1` | return walk |
| `M0 = 1LF` | at `x 0 0`: write the left zero to `1`, look one further left |
| `F0 = 0RU` | blank there: the left end, a neutral pair is added (creep), sweep |
| `F1 = 1LL` | `1` there: a repair, go on (delimiter after a push; the pop's back-write) |
| `A B I` | the parity walk of the `(13, 2)` (marker counted as a zero) |
| `I0 = 1LL` | end of a push |
| `D1 D0` | pop: cross the gap, marker to `1` |
| `J1 = 0RL`, `J0` | pop: front cell (always `1`) becomes the marker, `L` looks at the next cell; `J0` is the halt (empty queue) |

Queue: letters `o = 1`, `c = 1 0`, so the front cell is `1` unless the
queue is empty, and the only `0 0` the return walk meets is one it repairs
or the left end. The system it runs, **Sigma2**:

- **pop:** remove the first letter; halt on the empty queue;
- **push:** if the queue holds an even number of `c`, its last letter (an
  `o`) becomes `c` and an `o` is appended; if odd, `c o` is appended. (Empty
  queue: `o`.)

`scripts/cheapq/check12a.py` (seconds): 400 random programs of 2 to 32
commands (pushes in a row allowed), random queues ending in `o`, gaps 1 to 4,
150 commands: 41,649 commands agree with the reference after every command,
129 halt exactly at the pop of an empty queue, all 24 entries read.

So the register, the walk and the halt fit twelve states once the return
walk does the pop's lookahead. What is not settled is Sigma2: it is not the
parity queue. In the body view (queue = `B o`), a push appends `c` to `B`
when `#c` is even and `o c` when odd, so both tokens hold one `c` and the
parity flips at every push; a token is the *running* parity of the popped
`c`, where upstream's token is the parity of one group's window.

### 3. What Sigma2 is, and why this shape gives nothing else

**T12a is the `(13, 2)` with `P` deleted [read].** Against upstream's
`(13, 2)` (`0RB1RA_0RI1RB_1RJ1RD_0RU0LD_1RM1RA_0RP0LL_0LM1LL_1LF1LL_---1LL_0RA1RV_0RU1RW_0RD1RX_1RW0RU`,
rows `A B D F I J L M P U V W X`), T12a keeps 20 entries and changes four:
`J0 = ---` (was `0RP`, the lookahead into `P`), `J1 = 0RL` (was `0LL`),
`F1 = 1LL` (was `0LD`), `I0 = 1LL` (was `1RM`). The halt moves from `P0`
to `J0`. The price of dropping `P` is the queue encoding: the front cell
has to be `1` for `J0` to mean "empty", so the queue is in `(1 | 1 0)*`
(letters `o`, `c`) where upstream's is in `(1 | 0 1)*`, and the system
changes with it.

**Three forms of Sigma2 [ran].** All checked against the letter reference
(`sigma2.py`, 2,000 random runs):

- *letters:* push appends `c` (even `#c`) or `o c` (odd), before the final
  `o`; pop removes a letter.
- *tokens:* the queue is a list of tokens, short (`c`, one unit) or long
  (`o c`, two units), and a pop eats one unit. A push appends a long token
  iff the queue holds an odd number of tokens (a half-eaten one counts).
- *colours:* colour each unit by the parity of its token's index. Then a
  push compares the front unit's colour with the last unit's colour `l`
  and appends `not l` once if they differ, twice if they agree. Every push
  flips `l`, so `l` is known from the program: **CQ**, a binary queue whose
  push reads only the front bit (without removing it) and appends the next
  colour of a fixed alternation once or twice.

Upstream's parity queue has the same colour form, with colours the prefix
parity of zero cells: if front = `l`, append `l l (not l)` (that is `S`),
else `l (not l) (not l) l` (`T`). Both compare front with last. The
difference is what `l` is: after a parity-queue push `l` = not(the front at
that push), so a read compares the front now with the front at the last
push, which is the window parity upstream programs with. After a CQ push
`l` just alternates, so a read compares the front with a known bit: the
parity of *all* token ends consumed so far, not of the window. In letter
form: both tokens of a parity-queue push carry an odd/even number of zeros
(`S` one, `T` two), so after every push the parity is odd and the next read
is local; both Sigma2 tokens carry exactly one `c`, so the parity flips at
every push and a read integrates every window before it.

**No block simulation of the parity queue in CQ [hand].** Suppose each
parity-queue letter is a fixed unit string and each command a fixed CQ
fragment. A pop's fragment pops a fixed number of units, so all letter
blocks have one length `w`; the push fragment then pops nothing, so its
pushes all read the same front bit, and `m` pushes in a row append
alternately one and two units, `3m/2` units for `m` even whatever the bit,
`(3m +- 1)/2` for `m` odd. `S` and `T` need `3w` and `4w`: a difference of
`w` from a difference of at most 1 forces `w = 1`, and then `{3, 4}` is not
`{(3m-1)/2, (3m+1)/2}` for any odd `m`. So a universality proof for CQ
would need its own mechanism, not a recoding of upstream's. Two pushes in
a row append a 3-unit block `(c, not f, not c)` whatever the front bit `f`,
a copy of the bit at a data-independent length (so blocks of pushes give an
affine shift register); a lone push inserts a unit or not, shifting every
later read by one. Those are CQ's two moves.

**Dynamics [ran]** (`probe_s2.py`, seconds). Like `IPQ44` and the parity
queue: flipping one initial token changes about half of all later push
types (12 of 14 programs; the other two drain); long queues push long
tokens half the time, so the drift is `1.5 P - D`; draining programs at
`D/P = 5/3` settle on short orbits (queues of 4 to 9 units, long fraction
`5/9`) and some halt. Nothing forgets, nothing is obviously periodic.

**The shape gives only integrating or affine queues [ran, hand].**
`edit2.py` (11 s) frees `I0` and any one other entry of T12a (57,624
tables) and keeps those that still run a sound letter queue: pop removes
the first letter and halts exactly on the empty queue, push rewrites the
last `o` by a rule of the `c`-parity, checked on 60 random runs of 12
commands. 2,137 tables survive, in 19 push rules. Every rule either adds
the same `c`-count parity in both cases (integrating: Sigma2, its mirror,
padded versions `o -> c o o / o c o o`, or pushes that never write `c`) or
the same number of letters (affine: `o -> o o o / c o o`, `o -> o o / c o`).
None is local and nonlinear.

The reason is the end of the walk. Both parity paths reach the end through
the one entry `I0`; the odd path gets there one cell later, having written
one more `0` (`A0` at the blank). After the return walk's repair, the two
results differ by one inserted cell. In `(1 | 1 0)*` one inserted cell
either adds an `o` (letter count +1, `c` count unchanged: integrating) or
turns an `o` into `c` (letters unchanged, `c` count +1: affine). A local
nonlinear queue (tokens differing in length *and* in `c` parity, like the
parity queue's `o c o` / `c o c o`) needs the two paths to differ by a
whole `c` (two cells), which needs two end entries, so a fourth walk state
or a second end state: thirteen states. So on this shape (σ-encoded queue,
register's push exit into a three-state parity walk with one end entry)
the line that breaks at twelve is the parity queue itself: a twelve-state
table runs CQ or something decidable.

What would make T12a a result is a universality proof for CQ **[open]**.
It is a cousin of `IPQ44`'s open system (both integrate; CQ's push does
not transform the queue, so it is the simpler of the two: local in the
colour form, with a push that only inserts a unit or not).
