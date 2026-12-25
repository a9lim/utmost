# Baseline Standard UTM Records

Transition tables for the seven standard universal machines on the frontier
(finite input on a blank tape), in bbchallenge standard notation: `_` separates
the state rows `A, B, …`; within a row the 3-character entries are for symbols
`0, 1, …, 9, a, b, …`; `---` is a halting entry. Symbol `0` is the blank.

Every table below is in `src/universal/` and is run by `cargo test --release`
and by `utmost utm`, which prints the tables and the battery totals. "Passed"
means checked by running, on the batteries described; none of this is a proof.
What a check does:

- The universal machine is started on the encoding of a system and a word. At
  the transition that ends each simulated production the whole tape is compared
  with the encoding of the system's next word: the production code must be
  intact, the cells between it and the word must be the machine's filler, and
  nothing else may be on the tape. The machine must halt exactly when the
  system reaches its halting symbol.
- `utmost utm` (60 random systems per machine, 40 productions each, seed
  `0xC0FFEE`) runs in under three seconds. In that battery every non-halting
  entry of every table is used.

## Neary and Woods (2009): bi-tag systems

Source: T. Neary and D. Woods, "Four small universal Turing machines",
Fundamenta Informaticae 91 (2009) 123–144, read from
<https://mural.maynoothuniversity.ie/id/eprint/12416/1/Woods_FourSmall_2009.pdf>.
The four strings agree entry by entry with Tables 4, 8, 12 and 16 of the paper
under `c=0, b=1, δ=2, g=3, d=4` (compared from a layout extraction of the PDF).
Encoders follow Definition 3.1, Equations (4), (5) and Tables 1–3; all four
start in state `A` (`u1`).

| Cell | Table | Instructions |
|---|---|---:|
| `(15,2)` | `0RB1RA_1RC1RA_0LG0LE_0LF1LE_1RA1LD_1LD1LD_0LH1LG_1LI1LG_0RA1LJ_1LK---_0RL1RN_0RM1RL_0LB1RL_0LC0RO_0RN1RN` | 29 |
| `(9,3)` | `1RA0LB2RC_0LC0LB2LB_0LC1LD2RA_1LI1LD2LD_0RF---2LH_1LD1RF2RF_2LD1RG2RG_0RG0RI2RH_1LE0RH0RA` | 26 |
| `(6,4)` | `2LA3LA0RB1LA_3RE3RB0RB3RA_2LC1LE2LE1LC_0RE3RD0RD1RB_1LC3RF2RE1LF_---3RE3RA1LD` | 23 |
| `(5,5)` | `2LA3LA0RB1LA1LA_1LC3RB0RB3RA3RB_2LC4RE2RC1LC1LE_2LC3RD0RD---1LB_---4RC4RA---1LD` | 22 |

All four passed:

- The paper's Example 2.1: 7 productions tracked, then a halt.
- 60 random bi-tag systems (at most 4 symbols in each alphabet), 32 of which
  reach the halt symbol: 1516 productions tracked.
- End to end from a binary Turing machine: `BB(1)` and `BB(2)` through
  Turing machine → clockwise Turing machine → bi-tag system → universal
  machine; the machine halts after exactly the bi-tag system's productions.
  The reduction chain itself is compared configuration by configuration on
  `BB(2)`, `BB(3)`, `BB(4)`, a 600-step prefix of `BB(5)`, five non-halting
  machines on three tapes each, and 300 random machines with up to four states.

- 16 random 2-tag systems translated to bi-tag systems the way the Lean
  reduction does it (`src/universal/tag_to_bitag.rs`, the executable copy of
  `lean/Utmost/TagToBiTag.lean`), 7 of which reach the halt symbol: 1814
  productions tracked. The tag systems have at most three symbols, so that the
  encoded bi-tag systems stay small.
- Words of three symbols with the control symbol in each position, and start
  words that already hold the halt symbol.

Things the bench found:

- `(9,3)` runs to the right for ever on a bi-tag word that is only a pair
  `e a`. It finds the end of the pair by the first cell of the next symbol. The
  other three handle such words. Words that come from Turing machines have at
  least four symbols and never shrink.
- None of the four halts on a system whose only control symbol is the halt
  symbol (`h = 1`), as encoded here. Three of them carry on as if a production
  had been read and `(15,2)` never returns. For `(9,3)` the cause is a count,
  worked out by hand from the table: the machine halts when a `b` of `⟨e_h⟩`
  finds no `δc*` word left to mark, `⟨B⟩` holds `4hq + 2` such words when its
  leftmost entry is a `⟨P(e, a)⟩`, and one more when it is `V²⟨P(a_q)⟩`. The
  other three were not analysed. Equation (4) of the paper does not say what
  `⟨B⟩` is for `h = 1`, so this is a fact about the encoder as much as about
  the tables. Both this and the pair are excluded by the Lean class
  `BiTag.Normal`, and neither arises from a Turing machine.
- The paper's prose says `(15,2)` halts in `u10` reading `c`; its table (and
  the string above) has the halting entry at `u10` reading `b`. The table is
  the one that works.
- `(5,5)` has three halting entries. Only `(E,0)` is reached; `(D,3)` and
  `(E,3)` never are.
- The clockwise conversion in `src/universal/clockwise.rs` is adapted from the
  paper's Lemma 2.1 for machines whose written symbols include the blank. That
  adaptation is this repository's own and has only been tested.

## Rogozhin (1996) and Kudlek and Rogozhin (2002): 2-tag systems

These machines take a 2-tag system with one halting symbol, numbered last, and
no empty production. The tape is `P R S`: `P = P_{n+1} P_n … P_1 P_0` codes the
productions, `S` codes the word with symbol `a_j` as `1^{N_j}`, and `R` is
what is left of the symbols already read, all rewritten to plain `1`. In the
symbol names, `x<` and `x>` stand for `x` under a left or right arrow.

### `(2,18)`: Rogozhin 1996, 35 instructions

```text
hLAhLA4RA1RA3LA7RA9RA5LA5RA8LAbLB8LB2LBeRAfLAgRB---0RA_2LB0RB0RB4RB1LBaRA7RB6LB9RB6LB5RA9RBeRBeRBdLBhRBhLAcLB
```

Symbols `0..h`: `1<` (blank), `1`, `1>`, `11>`, `11<`, `b`, `b>`, `b<`, `b1>`,
`b1<`, `b2`, `b3`, `c`, `c>`, `c<`, `c1>`, `c1<`, `c2`.

Source: Y. Rogozhin, "Small universal Turing machines", Theoret. Comput. Sci.
168 (1996) 215–240, a scan at
<https://raw.githubusercontent.com/Cerno-b/mtg-turing-machine/master/documentation/literature/1-s2.0-S0304397596000771-main.pdf>.
The table was read from the page image (p. 237) and agrees in all 35
instructions with the plain-text transcription in the same repository
(`mtg_turing_machine/classes/rogozhin_utm_2_18.txt`).

Encoding (p. 236): `N_1 = 1`, `N_{k+1} = N_k + m_k + 1`;
`P_i = bb 1^{N(a_{i,m})} 1b … 1b 1^{N(a_{i,1})}`; `P_0 = bb`;
`P_{n+1} = c1< c1<`; `S = 1^{N_r} c 1^{N_s} c … 1^{N_w} c`. Start in `A`
(`q1`) on the last cell of `P_0`. A cycle ends with `(B, c1<) → c2 L A`, which
leaves the head on the last filler cell with `c2` and then `S` to its right.
The same transition is used once more on the right cell of `P_{n+1}`, one step
before the machine halts on the left cell at `(A, c1<)`.

Passed: Kudlek and Rogozhin's example system for 120 productions; 60 random
systems (45 reaching the halting symbol, 808 productions). In a survey of 400
random systems it also handled the 22 whose word shrinks to the halting symbol
alone.

### `(3,9)`: Kudlek and Rogozhin 2002, 26 instructions

```text
8LA8LA7RA4RA3LA4RA2LB1LC0RA_2LB0RB0RB5LC5LB4RB7RB8LB7RB_6LC1RC---8RA5LC3RC1RA1LC5LB
```

Symbols `0..8`: `1<` (blank), `1`, `1>`, `b`, `b<`, `b>`, `c`, `c<`, `c>`.

Source: M. Kudlek and Y. Rogozhin, "A universal Turing machine with 3 states
and 9 symbols", DLT 2001, LNCS 2295 (2002) 311–318, read from
<https://cs.famaf.unc.edu.ar/~hoffmann/cc18/KR02.pdf>. The table was read from
the page image (p. 314).

Encoding: `N_1 = 1`, `N_{k+1} = N_k + 2 m_k + 2`;
`P_i = b1b bb 1^{N(a_{i,m})} bb … bb 1^{N(a_{i,1})}`; `P_0 = b`;
`P_{n+1} = 1> b`; `S = c 1^{N_r} c 1^{N_s} … c 1^{N_w}` followed by one `c>`.
Start in `C` (`q3`) on the first `c` of `S`. Every cycle opens with
`(C, c) → 1 R A` on the first `c` of `S`. The machine halts at `(C, 1>)`.

Passed: the encoder reproduces the initial tape printed in the paper's Example
symbol for symbol; that example for 120 productions; 60 random systems (45
reaching the halting symbol, 808 productions).

Fails outside the class: when the word shrinks to the halting symbol alone
(for example `a1 a1` with `a1 → a2`), the machine never finishes the
production. Of 400 random systems those 22 were its only failures. Such runs
are excluded by `NeverShort` in the Lean side's `TwoTag.Normal`; two-symbol
words are handled.

### `(4,6)`: Rogozhin 1996, 22 instructions

```text
3LA3LA4RA0RA2LA0RD_1LB0RB4LC4LB3RB2RB_5RA1RC3RD---2RC1RA_5LB0RD5LB---3RD2RD
```

Symbols `0..5`: `0` (blank), `1`, `b`, `b<`, `b>`, `c`.

Source: the same paper, pp. 231–232, read from the page image. The arrow in
`(q2, b) → b> L q3` is hard to read in the table; the stage description on the
same page gives the rule again and settles it.

This machine takes only the class Rogozhin calls `T2`: every production is
`a_n a_n β` with `β` non-empty, except `a_n → a_n a_n`, where `a_n` is the last
non-halting symbol. Encoding: `N_1 = 1`, `N_{k+1} = N_k + 2 m_k`;
`P_i = b1b 1^{N(a_{i,m})} bb … 1^{N(a_{i,3})} bb 1^{N_n} bb 1^{N_n − N_i}`;
`P_0 = b`; `P_{n+1} = b< b`; `S = 1^{N_r} c 1^{N_s} c … c 1^{N_w}`. Start in
`A` (`q1`) on the first cell of `S`. A cycle ends with `(C, c) → 1 R A`. The
machine halts at `(C, b<)`; the second halting entry `(D, b<)` was never
reached.

Passed: 60 random `T2` systems (15 reaching the halting symbol, 1870
productions), and one hand-written halting `T2` system.

Not checked: that every 2-tag system can be brought into `T2`. The paper's
Lemma 8.1 states it and omits the proof ("in the same manner as Lemma 7.1").
No reduction to `T2` is implemented here, so `(4,6)` has not been run end to
end from a Turing machine or from an arbitrary 2-tag system.

## Not yet on the bench

- The Rust side has no Cocke–Minsky translation, so the three 2-tag machines
  have been driven by random 2-tag systems and the worked example, not by
  translated Turing machines. The translation is proved in Lean
  (`lean/Utmost/CockeMinsky.lean`); running its output through
  `rogozhin::track` would close that gap. Expect it to be slow: tape contents
  are held in unary, and these machines re-cross the whole filler region on
  every count.
- Nor have the four bi-tag machines been run from a Turing machine through
  the route the Lean reduction takes (Cocke–Minsky, then `tag_to_bitag`). They
  have been run from Turing machines through the clockwise chain, and on
  translated 2-tag systems, separately. The route's bi-tag system for a
  machine with two states has 91 data and 92 control symbols, so 8281 encoded
  productions, each tens of thousands of cells long even in the most compact
  of the four encodings; it would first have to be cut down to the symbols a
  run reaches.
- M. Schroeder's 2026 `(5,5)` machines with 21 and 20 instructions (see
  [`notes.md`](notes.md)) have been read but not run.
