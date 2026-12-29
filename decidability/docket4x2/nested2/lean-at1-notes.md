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

Decided, 2026-12-29: `Decidability.M4N2.Counters.NestedAT1.decided :
MachineDecidedBy (TM.ofCode 4 2 3746295269) decider`, axioms `[propext, Quot.sound]`, no
`sorry`, in `lake build NestedBatch` (the module builds in 1.4 s; ~1,050 lines).

The pieces, in file order:

- the rule `Run k w o` (frontier word `zs k ++ w`, nearest cell first) with `Run.det`,
  `run_total` (padded value `vN`, `Run.desc`), `Run.length`, `Run.shape` (every image is
  `1^j 0 0 …`, neon's golden invariant);
- `Run.notM` (Sub-lemma 3), `Run.pop` (Pop Lemma in the form `Q(F(F(y))) → Q(y)`), both by
  induction on `Run` with cases on `k` up to 2 (Sub-lemma 3) and 4 (Pop Lemma);
- `reduce` and `phi_le` (Theorem 1, `Φ(reduce F(W)) ≤ Φ(W)` for reduced `W`): case (b) by `k`
  up to 6, case (a) by `k` up to 6 with the Pop Lemma bounding `bb`;
- `acc_c`, `acc_d` (through `Acc` of the two-step relation), `acc_e`, `acc_f`, `acc_reduce`
  (by `reduce.induct`), `acc_of_red` (strong induction on `vN (N+1)` with `Φ ≤ N` kept),
  `acc_all`;
- the machine: walk/turn/halt/sweep/turnaround lemmas, `segw`/`ptail` for the stack of markers,
  `Run.machine` (induction on `Run`, all segments and stacks below at once), `settles_K`,
  `frontier`, then the template's decider block unchanged.

## Pitfalls seen

- `omega` closing a non-arithmetic goal (`intro _ _ _ h; omega` on `h : n < 0`) brings in
  `Classical.choice`; `absurd h (Nat.not_lt_zero _)` doesn't. `Φ_le` had the same problem
  through `unfold φ₀; split <;> omega`; casing the word and `simp [φ₀]` is clean. In the end
  no `omega_d` was needed.
- `O :: ones (k + 1) ++ X` parses as `(O :: ones (k + 1)) ++ X`: rewrite `List.cons_append`
  first.
- `nomatch h, fun …` inside an anonymous constructor parses as `nomatch` on two
  discriminants; parenthesize.
- A machine lemma named `turn` clashes with the `Run.turn` constructor inside
  `induction … with | turn k v`; the machine one is `turn_w`.
- `simp` leaves `os (0 + 1)` and `reduce (0 0 0 1 0 0 p)` unreduced inside bounds stated before
  a case split; state `Φ_le`/`reduce_length` bounds after splitting `j`, on the reduced form.

## Hand proof

Nothing in neon's proof failed. Recast on `F` (rather than the stack), I1/I2 become "images end
in `0 0 1^j`", the Pop Lemma is a short induction, and Theorem 1's case analysis closes with
`k` up to 6 in both cases. The bridge (half-tapes to `(L, R)`) went through as planned: the
turnaround config `A` on `w` with `1 0` to its right, and the stack below as segments
`0 1^{a+1}` closed by a `0`.
