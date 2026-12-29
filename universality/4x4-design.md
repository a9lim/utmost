# `(4, 4)` by design: a 16-entry machine built for the cell

Started 2026-12-28. Lane: design a universal system around the `(4, 4)`
cell rather than recut an older table, and ask the same of `(6, 3)` and
`(3, 6)` (18 entries). Three questions from the brief:

1. Where do the four entries go when 20 is squeezed to 16? Jobs of each
   entry of `PQ54` and of the `(4, 5)`, which jobs could share an entry if a
   symbol carried the state.
2. Universal systems whose round is one sweep with a bounded rewrite per
   cell plus growth at one end.
3. 18-entry designs at `(6, 3)` and `(3, 6)`.

Scripts: [`scripts/design44/`](scripts/design44/).
Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**, **[dead]**
(with the point where).

## Log

- Read `5x4-architectures.md`, `4x4-3x5.md`, `register-transfer.md`,
  `no-shuttle.md`, `binary-tag.md`, `near-miss.md`, `4x5-machine.md`, the
  head of `R110.lean`.

## 1. Where the twenty entries go [hand, from the tables]

### 1.1 `PQ54`, entry by entry

States `A B` integrate leftward, `R E` differentiate rightward, `Z`
deletes. Layout at rest `_ queue x^j register x _`, queue front next to the
gap, back at the far (left) blank.

| job | entries | count |
|---|---|---:|
| integrate register and queue (prefix XOR) | `A0 A1 B0 B1` | 4 |
| differentiate both (the shift that pops) | `R0 R1 E0 E1` | 4 |
| push passes the gap | `Ax` (also starts the sweep on the trailing `x`) | 1 |
| delete diverts at the gap | `Bx` | 1 |
| reset at the gap and at the trailing `x` | `Rx = Ex` | 2 |
| chains at the far end | `A_` (parity 0), `B_` (parity 1) | 2 |
| turn at the far end, last chain cell | `E_` | 1 |
| turn at the register end | `R_` | 1 |
| delete: cross the popped cells, pop, halt on empty | `Zx Z0 Z1 Z_` | 4 |

The trailing `x` is a symbol carrying a state: it forces the return into
`R`, so `E_` is not needed at the register end and can be the far-end turn.
`E_` is the one entry `PQ54` spends for upstream's exact tokens (`3` and `4`
cells); `IDQ1`'s tokens (`2` and `1` plus the shift) leave it unread. So the
job count of the fused parity queue on this register is **19 plus nothing
spare for the turn's chain, 20 with upstream's tokens**.

### 1.2 The `(4, 5)`, entry by entry

`0RC3LA4LA1LA2LA_2LA3RB4RB1RB2RC_---3RD4RD2RC1RB_1LA3RD4RD3RA3LA`; symbols
`1 2` low 0 and 1, `3 4` high 0 and 1; `A` the one left-mover.

| job | entries | count |
|---|---|---:|
| toggle on the way back | `A1 A2 A3 A4` | 4 |
| turn at the left end, and the empty-queue route to the halt | `A0` | 1 |
| register: prefix XOR with carry `B` (0) / `C` (1), high in, low out | `B3 B4 C3 C4` | 4 |
| gate read by an append (it is one more register cell to `B`) | (shared with `B3 B4`) | 0 |
| cross low digits (gap and data), raising them | `B1 B2 C1 C2 D1 D2` | 6 |
| append at a closed gate (`2`), at an open gate (`1`) | `B0 D0` | 2 |
| delete at a closed gate: step over as `A`, which raises the next digit into the new gate | `D3` | 1 |
| delete at an open gate: close it | `D4` | 1 |
| halt: an append or a delete past the end | `C0` | 1 |

Twenty, none spare. Its sharing is already extreme: the gate costs no
entry for the append (it is read as a register cell), and the delete's test
of the new front digit costs no entry (it is `A`'s toggle).

### 1.3 What could share if a symbol carried the state

- `PQ54`: every state reads all four symbols, so a fifth job needs an entry
  freed elsewhere. The trailing `x` frees one (`E_`), and that is the only
  freeing I can find: the gap's four entries are four different jobs (pass,
  divert, two resets that the trailing `x` already merges), the four blank
  entries are four (two chains, two turns), and the eight bit entries are
  the two transducers. `Z` needs at least three (`Z0`/`Z1` as one pop
  instruction but two entries, the halt), four with a growing gap.
- The `(4, 5)`: the toggle is the reason three right-movers can share the
  register's entries with the queue's, and it needs every digit in both
  phases: two digits times two phases, four non-blank symbols. Three
  non-blank symbols leave one digit self-paired (`4x4-3x5.md` section 7).

So neither table loses its four entries by a recut. The next subsection
turns this into a statement about a family.
