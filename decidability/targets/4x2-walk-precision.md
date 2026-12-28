# The walk family's A check, made more precise

Started 2026-12-27. One lane of the (4, 2) push: the 387 machines of
[`4x2-core-remaining.tsv`](../data/4x2-core-remaining.tsv) whose walk column
reads "A fails at K=11" (V and W hold on that side; 179 on the left, 208 on
the right), and zigzag 7 ([`4x2-zigzag7.md`](4x2-zigzag7.md)), which is one
of them (left). The family is [`4x2-walk.md`](4x2-walk.md). Marks:
**[ran]**, **[hand]**, **[lean]**, **[open]**.

## Log

### First probe: how many steps the real walk takes [ran]

For each of the 387 (on its A-failing side), the real walk over blanks from
every left word of up to 11 cells, every right-entered state, and 300 random
words of 11 to 40 cells, run until it halts, escapes or meets the K = 11
glider of `walkabs.py` (sound even where A fails), capped at 60 steps.
Of the first 268 machines:

| class | machines | what it means |
|---|---|---|
| plateau | 92 | the most steps stops growing with the word (zigzag 7: 7, 7, 8, 8, random 9) |
| growing | 84 | the most steps grows with the length (often by one every cell or two), G often empty |
| unresolved | 92 | some walk not settled in 60 steps (a glider the K = 11 prefixes miss, or long transients) |

This matters for the design. Any finite abstraction whose walk graph is
acyclic outside the glider bounds the number of steps to the glider
uniformly in the word. So only the plateau class can pass A with any
finite prefix-like domain, however precise. The growing class needs a
ranking that falls along a cycle of the abstract walk (the word's length,
or a pointer moving deeper), and the unresolved class first needs its
glider.

### Where precision is lost in zigzag 7 [ran, hand]

At K = 12 `walkabs.py` has the one-step cycle `B:000000101000 -> itself`.
No real word with that prefix maps to a word with that prefix (none among
the prefix followed by any word up to 14 cells): the spurious edge comes
from inside one visit, not from the walk's truncation. `σ(00u)` calls
`σ(u)` and then `σ(0u')` on what the first left; the first call reads
through `101` and leaves `000000X`, and the second reads that 0-run into
`X`. Outcomes are truncated to K cells at every nesting level, and a
second sub-visit that reads more than K cells below its own position finds
"anything" where the first one had written. The outcome of a key is exact
as a set only while no outcome is truncated; the loss is the correlation
between what one sub-visit wrote deep down and what the next one reads.

All 387 [ran]: **plateau 118, growing 129, unresolved 140** (zigzag 7 is
plateau). A growing example, `---0LB_0LA1LC_1RD0LB_0RC1RD` (right side):
`C:1 0^k 1^j -> C:1 0^(k+2) 1^(j-1)`, one cell of the 1-run per step, until
`C:1` escapes. Its argument is a ranking (each pass reads one cell further
into the word, and the word is finite), which no acyclic walk graph can
express.

### Run tokens (`walkabs3.py`) [ran]

`walkabs2.py` generalized: tokens are symbols or runs `b^n` (n >= c,
n mod P) of blocks from a list, normalized on the fly. On zigzag 7 with the
block `0` alone it fails at K = 8 (cycle through `B:1 0^odd 1 0 1 0`), and
the cost grows about tenfold per K (0.1 s at K = 6, 2 s at 8, 23 s at 9, over
60 s at 10); with blocks `0, 10` it does not finish K = 8 in three minutes.
Too many token words; dropped as a sweep tool.

### How many visit types (zigzag 7) [ran]

`β_k(u)`: for each entry state, the outcome of the visit on `u` and
`β_(k-1)` of what it leaves. Distinct `β_k` over words of n cells,
n = 0..14: `β_1` stops at 14 types from n = 9 on; `β_2` reaches 156 and is
still growing (by 15 to 19 a cell); `β_3` 609; `β_4` 1,333. So one visit
has 14 behaviours, but the second visit on what the first left already
needs a lot more of the word.

### Three domains that do not carry zigzag 7 [ran]

- **A tail automaton** ([`walkabsD.py`](../docket4x2/walkabsD.py)): the
  unknown tail summarized by a state of an automaton read from the far end
  (`walkabs.py` is the one-state case; splitting the tail is exact through
  predecessor states, truncation folds dropped cells into the state, and
  escapes only where the tail can be blank). Blank-or-not (`-Dblank`),
  leading 0-run length to 3 (`-Dlead3`) and its parity (`-Dpar4`) all leave
  a cycle on zigzag 7 at K = 11. Blank-or-not takes none of the first 58
  plateau machines at K = 11. Knowing that the tail is blank is not what is
  missing.
- **Exact walk prefixes** ([`walkexact.py`](../docket4x2/walkexact.py)):
  walk nodes with exact prefixes and the K-table only for unread cells. It
  does not terminate: a come-back from unread cells makes K more cells known,
  and the next sub-visit at the same cell reads past those, without end. A
  depth cap makes it `walkabs.py` again.
- **Relational run tokens with fresh reads** ([`walktok.py`](../docket4x2/walktok.py)):
  outcomes keep every cell read (normalized into runs of `0, 1, 10, 01`), so
  the tail below a visit's reach is still the original word, and a cycle is
  allowed if it reads an unread cell (the word's support shrinks; the blank
  case is checked apart). Meant for the growing class. On two growing
  machines at 6 tokens it fails through cut words: the first visit on a fully
  unknown word reads an arbitrary region (σ parses any sequence of `100` and
  `00` blocks), which is not a short run word, and once cut, the fresh
  frontier is lost. Over 20,000 random 40-cell words, zigzag 7's first visit
  leaves a region of 1 run token in 48%, 2 in 7%, and up to 10.

### Larger K [ran]

`walkabs.py` at K = 13 (still the existing `Walk.lean` certificate shape):
6 of the first 80 plateau machines pass, 3 time out at 60 s.

### The number of 1s as a ranking for the growing class [ran]

Over real walks (all words to 8 cells and 300 random ones to 30, outside
the K = 11 glider) of the first 30 growing machines, the step changes the
number of 1s in the left word by: never up in 4 of them (one never changes
it at all), and in the other 26 up in 9% to 98% of steps. An additive rank
is not what the growing class has in common; the shared shape is a run that
grows on top while the step reads one cell further into the original word.
