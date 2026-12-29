# Formalizing AT1 (`NestedAT1.lean`)

Running notes of the Lean lane for AT1 `1LA0LB_0LC0RD_1LA---_0RB1RD` (code 3,746,295,269), from
neon's proof `consult-neon-at1.md` (§10 of `decidability/targets/4x2-nested-counter.md`).

## Route (2026-12-29)

neon's stack machine `(L, R)` collapses to a nested recursion on frontier words. Write `F(W)` for
the word at the next frontier turnaround (`L_raw`, after `A` is placed left of `1 0` at the right
blank). The pop of a segment only appends `0 0 1^a` per entry, so `E(W, seg) = F(W) ++ ...`, and
the whole inner loop is

- `F(v 1 1 0^k) = v 0 0 0 1^k`;
- `F(Y 0 0 1 0^k) = F(F(Y)) 0 0 1^k` (walking a `0 0 1` token pushes; `Y`'s run, then `F(Y)`'s,
  pop it);
- `v 1 0 1 0^k` halts, `0^k`, `1 0^k`, `0 1 0^k` close; a halt or close inside a call settles the
  whole.

Checked against `dvmap.dv` on every word of length ≤ 14: no mismatch (scratch `fcheck.py`).

In this form neon's lemmas become inductions on the derivation of `F`:

- Golden invariant I1/I2: every `F` image ends in `0 0 1^j` (so never in `1 0`); nothing more.
- Sub-lemma 3: `W` not ending in `1 0` ⇒ `F(W) ∉ M`.
- Unified Pop Lemma: with `Q(X) := X 0 0 1 ∈ M` (`X` ends in `1` or `X ∈ M 0 0 0`),
  `Q(F(F(Y))) ⇒ Q(Y)`.
- Theorem 1 (`Φ(reduce F(W)) ≤ Φ(W)` for reduced `W`): cases on the last rule and `k`.
- Rewrites: `F(X 0 0 1 1 1) = X 0 0 1 0 0 0`, `F(u 0 0 1 0 0 0) = F(F(u)) 0 0 1 1 1`,
  `F(u 1 1 0 0 0) = u 0 0 0 1 1 1`, `F(u 1 1 1 1) = u 1 1 0 0 0`.
- Inner termination: `|F(W)| = |W| + 1` and `F(W) < W` padded-lex; the calls `F(Y)`, `F(F(Y))` are
  on words lex-below `W` of length ≤ `|W|`, so strong induction on a padded value.

All of these checked in Python on every word to length 16 (scratch `phicheck.py`): 0 failures,
59,583 reduced stepping words.

Words are `List Bool` nearest-first (the left half-tape, `A`'s cell first), so suffix patterns are
list prefixes.

## Progress

## Pitfalls seen
