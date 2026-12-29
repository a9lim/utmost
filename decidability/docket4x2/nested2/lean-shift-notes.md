# Formalizing neon's shift-rule termination (`NestedShift.lean`)

Running notes of the Lean lane for `terminates : ∀ e, Valid e → Acc Succ e`.

## Plan (2026-12-29)

- `Star e e' m`: reflexive-transitive closure of `step` counting left vanishes. Suffix isolation
  is `Star e e' m → Star (r :: g :: e) (r :: (g + 3m) :: e') 0`, by induction (structural `step`).
- Gap-2 lists as `st D = d₀ :: 1 :: d₁ :: 1 :: … :: [1]` (an extra trailing gap-1/run-1, so no
  `trim₁` is needed) and closed lists `cl D = 1 :: d₀ :: 1 :: … :: [1]`. `cl D ++ [1] = 1 :: st D`.
- `Ev D m D'` = `st D` reaches `cl D'` with `m` left vanishes; `EvG r g D m D'` from `r :: g :: cl D`.
  The F/G recursion equations become lemmas about these relations (no partial functions).
- Reduced level: `EvB Q m Q'` = for every positive `X` with `trim X = Q` (trim drops trailing
  {1,5}), `Ev X m X'` for some `X'` with `trim X' = Q'`. Lemma 3 gives `EvB [] 0 []`; Lemma 4 is
  then just the reduced recursion lemmas, no separate congruence induction.
- Measure in shifted units `sg Q = s(Q) + 2 = 3|Q| + cls Q` (`cls [] = 1`), so everything is `Nat`.

## Progress

- [lean] Part 1–2: `Star`, `Star.cons` (suffix isolation), `Star.det`, `acc_of_star`; `st`, `cl`,
  `Ev`, `EvG` and the F/G recursion lemmas (`ev_nil`, `ev_cons`, `evg_one/two/big`); Lemma 3
  (`ev_junk`, induction on the count of 5s then the list); `EvB`/`EvGB` and the reduced
  recursion lemmas (`evb_nil`, `evb_cons`, `evgb_one/two/big`); `evb_det`.
- [lean] Claim parts: `stepE` (𝓔→𝓞), `stepO` (𝓞→𝓔, using the 2-head sub-lemma `two_one`),
  `base` (𝓔 for R₀, and `s(R₀) = 3k-2 → R₀[0] = 1`), `r0_bound` (a ∈ {1,5}: `s(R₀) ≤ S - 2`),
  `next_small` (Case 3's `s ≤ 3k-4` is preserved). All hold as stated (shifted units).
- `k = 1` is folded in by putting `2 ≤ k` into 𝓞's first disjunct (for k = 1, 𝓞 then forces
  `R = [2]`, and `[] → [2] → [] …` alternates as the consult's base case says).

## Pitfalls seen

- `omega` with many implication hypotheses (each `A → B`, each `≠`) blows up exponentially and
  reports `timeout at isDefEq`. Fix: explicit case lemmas (`cases_L`: the five head shapes of an
  `InL` list; `nx1`/`nx2`: the shapes of `trim ((c + 3m) :: D)` by `m`'s residue), then
  `rcases … <;> rcases … <;> omega` on small problems.
