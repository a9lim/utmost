# Complete Proof of (O1) for AT2 (`1LA0LB_1LC0RD_0LA---_0RB1RD`)

Date: 2026-12-29. Reference implementation: `fg.py`. Complete verified scripts: `prove_o1.py` (O1), `prove_o2.py` (O2).

## Main Theorem — (O1) is COMPLETELY PROVED (Uniform Bound `≤ 68` F-Visits!)

Every `1`-ending binary word `w ∈ {0,1}* 1` reaches `E`, `H`, or `Σ* CORE0` under raw `F` in **at most 68 `F`-visits** (`CORE0 = 11111100000001000100111`). Combined with `prove_o2.py` (`(O2)`), this completely closes `(∀ w, Stops w)` for AT2.

No recursion, no well-founded measure, and no loop invariant is needed for `(O1)`: the entire proof is a strictly acyclic 5-stage chain using **8 direct `abs_F` funnels**, **6 elementary algebraic identities**, and **1 six-pattern 5-bit case split** (plus 31 short words `|X| < 5`).

### Stage 0 — Elementary Invariants, Sound Abstraction, and 6 Exact Identities

- **Invariants (hand induction on `|w|`, checked on `L ≤ 14` in `prove_o2.py`):**
  - Whenever not `E`/`H`: `|G(w)| ≥ 3`, `|F(w)| ≥ 5` (`≥ 6` if `w` ends in `1`).
  - `G(w)` never ends in `10`; `G(w 1)` always ends in `00`; `G^2(w) ∈ Σ*(00 | 11)`; `G^3(w) ∈ Σ*(000 | 0011 | 111)`.
  - Lemma 1 (`F(w)` never ends in `10 1^k`, `k ≥ 0`) and Lemma 2 (`F(w)` never ends in `1000 1^k`, `k ≥ 0`) ⇒ `(abs_F, abs_G)` is sound for **all** `w ∈ {0,1}*` of all lengths.
  - Auxiliary map `H(w) := G(G(w) 1)[:-2]` (well-defined whenever not `E`/`H`, since `G(u 1)` ends in `00`): `H(A 0) = G(A) 0`, `H(A 11) = G(A) 00`, `H(A 001) = F^2(A)`, `H(A 101) = H`.
- **6 exact identities (proved by elementary rewriting, verified on ALL 8,191 words `L ≤ 12` incl. `E`/`H` in `prove_o1.py`):**
  1. `F(X 00 1^4) = X 0^7 1`.
  2. `F^2(X 0^7 1) = G^3(X) 000 1 00 111`.
  3. **Corollary B identity:** `F^3(V 0^6 1 00 111 00 1 00 1) = F^2(G^2(F(H^3(V)))) 11 0^5 1 00 111`, via the exact intermediate steps:
     - `F^1 = F(H^3(V)) 00 11 00 1 00 11 00 11`,
     - `F^2 = F(H^3(V)) 00 11 00 1 0^5 11 00 1` (local!),
     - `F^3 = F^2(G^2(F(H^3(V)))) 11 0^5 1 00 111`.
  4. **Link 1:** `F^2(X 0011 0011) = H(X) 0^5 1 00 111`.
  5. **Link 2:** `F(X 0000 1 00 111 00 1 00 1) = F^3(H(X) 00 1) 0011 0011`.
  6. **Links 4 & 5:** `F^2(X 0011) = F^2(G^2(X)) 11` and `F(X 00111) = F(X) 00001`.

### Stage 1 — Minimal 8 Direct `abs_F` Funnels + `G^3` Pair (Zero Splitting)

- **Pre-`G^3` (4 funnels):** `0^6 1 00 111` (22, ≤22), `0^6 1 00 1` (4, ≤26), `111 000 1 00 111` (15, ≤15), `1 000 1 00 111` (10, ≤27).
- **`G^3` pair (Ids 1–2):** `0^7 1` (≤29), `00 1^4` (≤30).
- **Post-`G^3` (4 funnels):** `1^5` (17, ≤43), `00 11 0^5 1 00 111` (5, ≤27), `1000 1 00 111 00 1 00 1` (3, ≤25), `1 0^5 1 00 111 00 1 00 1` (3, ≤25).

### Stage 2 — Theorem A (Universal Loop Exit, `≤ 37` Visits)

For **every** `X ∈ {0,1}*`, if `U := F^2(G^2(F(X)))` is not `E`/`H`, then `U ++ 11 ++ 0^5 1 00 111` closes in `≤ 37` visits:
- `|X| < 5`: 31 concrete words checked directly.
- `|X| ≥ 5`: exact 6-pattern suffix partition `{0, 11, 101, 0001, 01001, 11001}` of `{0,1}^5`. For each pattern `p`, every `u ∈ abs_F^2(abs_G^2(abs_F(p)))` closes `u ++ 11 ++ 0^5 1 00 111` against Stage 1 in `≤ 10` steps (`≤ 37` total).

### Stage 3 — Corollary B (`0^6 1 00 111 00 1 00 1`, `≤ 40` Visits)

Immediate from Identity 3 + Theorem A applied to `X := H^3(V)`.

### Stage 4 — Theorem C (`0^5 1 00 111`, Zero Splitting, `≤ 52` Visits)

With `0^6 1 00 111 00 1 00 1` closed, `0^5 1 00 111` closes **directly** in `abs_F` in 15 steps (zero prefix splitting!).

### Stage 5 — Theorem D (Links 1–6 ⇒ ALL of `(O1)`, `≤ 68` Visits)

- Link 1 (`0011 0011`, ≤54), Link 2 (`0000 1 00 111 00 1 00 1`, ≤55), Link 3 (`0^4 1 00 111`, 7 steps, ≤57), Link 4 (`00 11` via `FFGG`, 2+3 steps, ≤59), Link 5 (`00 111` via `F(X) 00001`, 1+8 steps, ≤65).
- Link 6 (hand, 5 lines): every `1`-ending word `w` hits `{0011, 00111, 001^4, 1^5}` in `≤ 3` steps ⇒ uniform bound **`≤ 68` `F`-visits** for EVERY `1`-ending word in `{0,1}* 1`.
