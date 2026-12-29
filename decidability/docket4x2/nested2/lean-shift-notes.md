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
