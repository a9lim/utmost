# `V37b`'s medium, and where `(3, 7)` could still be universal: working notes

Started 2026-12-28, one of about ten lanes. Inputs:
[`reversible.md`](reversible.md) sections 5 and 6, [`v37b-mean.md`](v37b-mean.md),
[`7x3-variants.md`](7x3-variants.md) sections 3 and 5,
[`strict-chase.md`](strict-chase.md) sections 4 and 7. Scripts:
[`scripts/v37b/`](scripts/v37b/). Marks: **[ran]**, **[hand]**, **[lean]**,
**[open]**, **[dead]**.

`V37b` (`0RB1LA2LA5LA6LA3LA4LA_4LA1RB2RC5RB6RB---3RC_3LA2RC1RB5RC6RC5RA4RB`)
in group form: the queue is groups `s^a t`, the program a cycle of entries
`q`, a group read at `q` halts if `a > q` and otherwise appends
`t^(q - a) s`. The register makes the command string `σ + 2P` long, a power
of two, so `μ = σ/P = 2^e/P − 2`.

## 0. Log

- (start) Read the inputs. Wrote the stream form (section 1) and its
  simulator `scripts/v37b/stream.py` (checked against `7x3var/v37b.py`).
- Section 2: two runs with the same initial counts differ by a field that
  is pushed along `D` and never grows. Checked on 3,000 pairs.
