# Baseline Standard UTM Records

Exact transition tables for the current minimal standard UTMs (finite input on
a blank tape), in bbchallenge standard notation (`_` separates state rows
`A, B, …`; within each row, 3-character entries correspond to symbols
`0, 1, …`; `---` denotes halt).

## Neary & Woods (2009) — bi-tag simulation

Source: T. Neary & D. Woods, *Four Small Universal Turing Machines* (2009),
as archived on BusyBeaverWiki (`Universal_Turing_Machine`).

### `(15, 2)` — 15 states, 2 symbols (product 30)

```text
0RB1RA_1RC1RA_0LG0LE_0LF1LE_1RA1LD_1LD1LD_0LH1LG_1LI1LG_0RA1LJ_1LK---_0RL1RN_0RM1RL_0LB1RL_0LC0RO_0RN1RN
```

### `(9, 3)` — 9 states, 3 symbols (product 27)

```text
1RA0LB2RC_0LC0LB2LB_0LC1LD2RA_1LI1LD2LD_0RF---2LH_1LD1RF2RF_2LD1RG2RG_0RG0RI2RH_1LE0RH0RA
```

### `(6, 4)` — 6 states, 4 symbols (product 24)

```text
2LA3LA0RB1LA_3RE3RB0RB3RA_2LC1LE2LE1LC_0RE3RD0RD1RB_1LC3RF2RE1LF_---3RE3RA1LD
```

### `(5, 5)` — 5 states, 5 symbols (product 25, 22 instructions)

```text
2LA3LA0RB1LA1LA_1LC3RB0RB3RA3RB_2LC4RE2RC1LC1LE_2LC3RD0RD---1LB_---4RC4RA---1LD
```

## Earlier 2-tag records still on the frontier

- **`(4, 6)`** — Y. Rogozhin (1996), 22 instructions (smallest known
  instruction count for a standard UTM; 2-tag simulation).
- **`(3, 9)`** — M. Kudlek & Y. Rogozhin (2002), 2-tag simulation.
- **`(2, 18)`** — Y. Rogozhin (1996), 2-tag simulation.

*(Add exact verified tables for `(4, 6)`, `(3, 9)`, and `(2, 18)` here once
transcribed and cross-checked against a 2-tag simulator test battery.)*
