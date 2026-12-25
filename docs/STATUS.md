# Current state and open docket

Single authority for `utmost`'s live frontier antichains, formal verification
status, and ordered next targets. `README.md` carries the public table and repo
map; direction-specific notes live in `decidability/` and `universality/`.

Last updated: 2026-12-24.

## Frontier summary

### Decidable antichain (lower staircase — arbitrary finite inputs)

- **Literature proven:** `(1, n)` (Hermann 1968), `(m, 1)` (trivial), `(2, 2)`
  (Pavlotskaya 1973; Kudlek 1996), `(3, 2)` (Pavlotskaya 1978).
- **Literature claimed (unpublished proof):** `(2, 3)` with a halting transition
  (Pavlotskaya 1973).
- **Lean-verified in this repo:** none yet (scaffolding complete; `Utmost`
  foundation ready).

### Standard universal antichain (upper staircase — finite input on blank tape)

- **Literature proven:** `(15, 2)`, `(9, 3)`, `(6, 4)`, `(5, 5)` (Neary & Woods
  2009, bi-tag), `(4, 6)` (Rogozhin 1996, 2-tag, 22 instructions), `(3, 9)`
  (Kudlek & Rogozhin 2002, 2-tag), `(2, 18)` (Rogozhin 1996, 2-tag).
- **Lean-verified in this repo:** none yet.

### Known Collatz-hard strata inside the gap

- **Collatz-like (general inputs):** minimal antichain `(5, 2)`, `(3, 3)`,
  `(2, 4)` (Michel 1993/2004/2014). Every cell in the gap **except `(4, 2)`**
  dominates one of these three.
- **Exact `3x+1` never-halting:** minimal antichain `(10, 2)`, `(5, 3)`,
  `(3, 4)`, `(2, 8)` (Baiocchi; Margenstern; Michel 2014).
- **Exact `3x+1` halting on `2 ↔ 1`:** minimal antichain `(13, 2)`, `(6, 3)`,
  `(5, 4)` strictly inside the gap (Michel 2014).

## Ordered docket

### Decidability (`decidability/`)

Measured 2026-12-24 (`decidability/survey.md`): orbits with a halt transition
under state relabeling, symbol relabeling and reflection, and how many of them
have a start configuration up to the given span that is neither seen to halt
nor shown never to halt (state-graph reachability, cycles, translated cycles,
closed regular sets). This is a survey of small inputs, not a proof about any
class.

| Class | Orbits with a halt | Max span | Open machines |
|---|---:|---:|---:|
| `(2, 2)` | 625 | 10 | 0 |
| `(3, 2)` | 153,929 | 10 | 0 |
| `(2, 3)` | 230,599 | 8 | 0 |
| `(4, 2)` | 55,958,553 | 8 | 44 (`decidability/data/4x2_open_span8.tsv`) |

Lean, non-halting half: `Utmost.Mitm.not_halts_of_check` proves that a closed
regular set certificate passing a boolean check contains no halting
configuration; four emitted certificates are kernel-checked in
`lean/Decidability/Samples.lean`. The halting half (a ranking outside the
closed set) has no checker yet; see `decidability/certificates.md`.

1. **Warm-up / kernel validation:** formalize `(2, 2)` and `(3, 2)` in
   `lean/Decidability/` to exercise the computable-decider interface and Rust
   enumeration/certificate pipeline.
2. **Close the asterisk:** prove and formalize `(2, 3)` (Pavlotskaya's 1973
   unpublished claim) — see `decidability/targets/2x3.md`.
3. **First new decidable cell:** attack `(4, 2)` — the lone open cell in the
   entire gap with no known Collatz-like machine — see
   `decidability/targets/4x2.md`.

### Standard universality (`universality/`)

1. **Shared Lean universality bridge:** formalize one small reference universal
   model (e.g. binary tag / cyclic tag / 2-counter machine) with a verified
   reduction from arbitrary binary `TM m' 2`, so any candidate UTM proof only
   needs to simulate that intermediate model.
2. **Highest-slack target — `(2, n)` column:** Rogozhin's `(2, 18)` (1996,
   2-tag) sits at state-symbol product 36 vs. 24 at `(4, 6)` and `(6, 4)`.
   Target `(2, 17)` and below.
3. **Binary column — `(m, 2)`:** beat Neary & Woods's `(15, 2)` (2009, bi-tag,
   product 30) toward `(14, 2)` and below.
4. **Knees of the staircase:** `(3, 9) → (3, 8)` (still 2002 2-tag),
   `(9, 3) → (8, 3)`, and breaking the product-24 / 22-instruction floor with
   `(4, 5)` or `(5, 4)` (product 20).
