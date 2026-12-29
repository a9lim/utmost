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
