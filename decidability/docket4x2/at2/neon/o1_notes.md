# Notes on (O1) for AT2 (`1LA0LB_1LC0RD_0LA---_0RB1RD`)

Date: 2026-12-29. Reference implementation: `fg.py`. Verified scripts: `prove_o2.py`, `o1_funnels.py`, `reduce_o1.py`.

## Main Theorem (Exact Reduction of ALL of (O1) to a Single 11-Bit Suffix)

Let `CORE0 = 11111100000001000100111`. Define the single remaining subgoal:

> **(★)** Every word of the form `W ++ 0^5 1 00 111` reaches `E`, `H`, or `Σ* CORE0` under raw `F`.

In fact, **(★)** itself reduces unconditionally to only three narrow subcases of `W` ending in `111`:
- `(★a)` `Z 001 1111 0^5 1 00 111` (only when `F(Z)` ends in `1001` and `H^2(F^3(Y))` ends in `1`),
- `(★b)` `Z 100100 1111 0^5 1 00 111` (only when `H^2(F^3(Z 1))` ends in `1`),
- `(★c)` `Z 1 00 111 0^5 1 00 111` (only when `F^2(Z 1)` ends in `1001` and `H^2(F^2(Z 1))` hits `001` or `00`).

### 1. Unconditionally proved funnels & identities (verified in `reduce_o1.py`)

- **Auxiliary map `H(w) := G(G(w) 1)[:-2]` (length `|w|+1`, hand + verified):**
  - `H(A 0) = G(A) 0`, `H(A 11) = G(A) 00`, `H(A 001) = F^2(A)`, `H(A 101) = H`.
  - **One-way `0`-trap:** `H(w)` ends in `1` **iff** `w` ends in `1001`; once `H^k(w)` ends in `0`, `H^m(w)` ends in `0` for all `m ≥ k`.
- **Composition images (hand + verified):**
  - `G^2(X) ∈ Σ*(00 | 11)`, `G^3(X) ∈ Σ*(000 | 0011 | 111)`, `G^4(X) ∈ Σ*(000 | 111)` (and all `G^k`, `k ≥ 4`).
  - `F^2(X 0011 0011) = H(X) 0^5 1 00 111`.
  - `F^3(V 0^6 1 00 111 00 1 00 1) = F^2(G^2(F(H^3(V)))) 11 0^5 1 00 111` (lands in `00 11 0^5 1 00 111` — closed in 5 steps — whenever `H^3(V)` ends in `0`, and in `111 0^5 1 00 111` when `H^3(V)` ends in `1`).
- **Blockwise `G` and `001`-spine bounds (hand):**
  - `G(Z 0^k 1) = G(Z) 1^{k-3} 0000` (`k ≥ 3`), so `F(Z (00001)^m) = G(G(Z) 1) (10000)^{m-1} 1001`, hence `F^2(Z (00001)^5)` ends in `1^5` (universal).
  - **Spine-Depth Bound:** With `u_0 = w`, `u_{i+1} = F(Y_i)` while `u_i = Y_i 001`, we have `F(w) = F(u_d) 1^d`. Thus `d ≥ 4` (or `d = 3` with `1`-ending `u_3`) lands in `Σ*(1^5 | 00 1^4)`.
- **New proved universal funnels (`reduce_o1.py`, zero splitting needed):**
  - `1^5` closes **directly** in `abs_F` in 15 steps once `0^7 1` and `00 1^4` are closed.
  - `1^5 001` (3), `0001 0001` (1), `000001 000001` (1), `(0011001)^2` (1), `(00001)^5` (2 steps to `1^5` by hand).
  - `0^4 1 00 11` (2), `1 0^5 1 00 1 0000 1` (4), `1 00 1 0^5 1 00 111` (1), `00 11 0^5 1 00 111` (5), `1 00 1 00 1 0000 1` (6), `1000 1 00 111 00 1 00 1` (3), `100 1 00 111 00 1 00 1` (3), `000 1 00 11 00 11` (2), `000 11 00 1 00 11 00 11` (2), `1 0^5 1 00 111 00 1 00 1` (1), `11 0000 1 00 111 00 1 00 1` (3), `00 11 0^6 1 00 1 0000 1` (2).

### 2. Depth-0 reduction `(★) ==> ALL OF (O1)` (verified in `reduce_o1.py`)

Assuming **(★)** (`0^5 1 00 111` is universal):
1. **Link 1 (hand):** `F^2(X 0011 0011) = H(X) 0^5 1 00 111` (universal).
2. **Link 2 (hand):** `F(C 0000 1 00 111 00 1 00 1) = F^3(H(C) 00 1) 0011 0011` (universal).
3. **Link 3 (`abs_F`, `d=0`):** `0^4 1 00 111` closes in 7 steps.
4. **Link 4 (`abs_F`, `d=0`):** `F^2(X 00 11) = F^2(G^2(X)) 11` closes at `d = 0` (zero splitting on `X`).
5. **Link 5 (`abs_F`, `d=0`):** `F(X 00 111) = F(X) 0000 1` closes at `d = 0` (zero splitting on `X`).
6. **Link 6 (hand):** Any `1`-ending `w` has `w_1 = F(w) ∈ Σ* 00 1^r` (`r ≥ 1`). If `r ≥ 2`, `w_1` ends in `{0011, 00111, 001^4, 1^5}`. If `r = 1` (`w_1 = Y 001`), either `Y` ends in `1` so `w_2 = F^2(Y) 1 ∈ Σ* 00 1^{s+1}` (`s+1 ≥ 2`), or `Y = Z 0` so `w_2 = G^2(Z) 1 001` and `w_3 = F^2(G^2(Z) 1) 1 ∈ Σ* 00 1^{s+1}` (`s+1 ≥ 2`).

### 3. Reduction of `(★)` to `(★a)`, `(★b)`, `(★c)`

For `W ++ 0^5 1 00 111` (`|W| ≤ 5` checked exhaustively):
- `W` ends in `0`, `0011`, `1001`: already proved unconditionally. `W` ends in `101`: halts (`H`).
- `W = X 0001`: `F^2 = G^4(X) 000 1 00 111 00 1 00 1`. Since `G^4(X)` ends in `111` (`1000 1 00 111 00 1 00 1`, proved) or `000` (`V 0^6 1 00 111 00 1 00 1`, whose `F^3` lands in `00 11 0^5 1 00 111` [proved] or `111 0^5 1 00 111`).
- `W = X 10 11`: `F^2 = G^3(X 1) 000 1 00 111 00 1 00 1`, same reduction via `G^3` lemma to `111 0^5 1 00 111`.
- `W = Z 00 111`: `F = Z 001 0^6 1 00 1 0000 1` (LOCAL!), `F^2 = H^2(F^2(Z)) 00 1 00 111 00 1 00 1`.
  - If `Z = A 0`, `F^2(Z) = G^2(A) 1 00`, so `H^2(F^2(Z)) = H(G^2(A) 1) 000`, giving `1 0^5 ...` (proved) or `V 0^7 ...` with `V` `0`-ending (hence `H^3(V)` ends in `0`, closing at `k=5` in `00 11 0^5 1 00 111`!). **All `000 111 0^5 1 00 111` close unconditionally.**
  - Only `Z` `1`-ending (`(★c)`) remains.
- `W = Z 1111`: `F^2 = H(G(Z)) 0^5 1 00 111 00 1 00 1`. Writing `H(G(Z)) = V 0` (the `1`-ending case closes in 1 step), `H(V)` ends in `0` (hence `F^5` closes in `00 11 0^5 1 00 111`) whenever `Z` ends in `11` (`V = G(A) 11`), `000` (`V = G(B) 11`), `110` (`V = B 000`), or `0010` (`V = F(C) 00`). Only `Z` ending in `001` (`(★a)`) or `100100` (`(★b)`) can have `H^3(V)` end in `1`.

### 4. Concrete Witnesses & Adversarial Search (~8M C evals, L ≤ 500)

- **1-cycle recurrence IS concretely realizable (ruling out a 1-cycle proof):**
  - `101`-free witness: `1^20 0001110011111110010000100001 0011111 0^5 1 00 111` (length 66):
    `k=0: ...1111 s5` → `k=5: ...00111 s5` → `k=10: ...0^6 1 00 111` → `k=32: CORE0`.
  - `v = 37` witness (length 49): `1^16 00 11001110110010000001 0^5 1 00 111`:
    `k=0: ...0001 s5` → `k=5: ...1111 s5` → `k=10: ...0011 s5` → `k=15: ...0^6 1 00 111` → `k=37: CORE0`.
- **Adversarial SA summary (C, ~8M evaluations up to `L = 500`):**
  - General `1`-ending SA (`L ≤ 500`): max `v = 37` (never exceeded 37).
  - Pre-funnel SA (`L ≤ 500`, before `{CORE0, 1^6, 001^4, 0^7 1, 0^6 1001, 0^6 100111, 1000100111}`): max `13` (worst word hit `0^5 1 00 111` at `k = 3`, total `v = 35`).
  - Targeted SA on `W ++ 0^5 1 00 111` (`L ≤ 230`, 1.5M evals): max `15` steps to `0^6 1 00 111` (`15 + 22 = 37`).
  - Targeted SA on `Z 1 001 0011 0011`, `Z 001 00111 0011`, `Z 0000 1 00 111 00 1 00 1` (4.8M evals): max `v = 36`.
