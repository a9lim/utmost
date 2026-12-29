### Headline Verdict: `(O1)` Is Completely Proved (Uniform Bound $\le 68$ `F`-Visits)

**Every `1`-ending binary word $w \in \{0,1\}^*\texttt{1}$ reaches $E$, $H$, or $\Sigma^*\mathrm{CORE}_0$ under raw $F$ in at most $68$ `F`-visits** (uniform over all word lengths). Combined with `(O2)` in [prove_o2.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/prove_o2.py), this completely proves `∀ w, Stops w` and closes AT2 (`1LA0LB_1LC0RD_0LA---_0RB1RD`).

The key breakthrough is that the loop output $F^2(G^2(F(X)))\mathbin{+\!+}\texttt{11}\texttt{0}^5\texttt{100111}$ closes **unconditionally for every $X \in \{0,1\}^*$** using only our Stage 1 funnels and a 6-pattern 5-bit suffix split of $X$ (plus 31 short words $|X| < 5$). No recursion, no well-founded measure, and no `$T$`-chain induction is needed for `(O1)` at all: once Corollary B (`0^6 1 00 111 00 1 00 1`) is closed, **`0^5 1 00 111` itself closes directly in `abs_F` with zero prefix splitting**, and Links 1–6 close all of `(O1)` in one straight acyclic pass.

Everything is verified end-to-end in the new standalone script [prove_o1.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/prove_o1.py) (< 1 s, 0 mismatches, 0 warnings) and summarized in [o1_notes.md](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/o1_notes.md). All four scripts ([prove_o1.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/prove_o1.py), [prove_o2.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/prove_o2.py), [o1_funnels.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/o1_funnels.py), [reduce_o1.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/reduce_o1.py)) pass against [fg.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/fg.py).

---

### 1. Proved by Hand (Exact Lean-Ready Architecture — Strictly Acyclic, 5 Stages)

Let $s_5 := \texttt{0}^5\texttt{100111}$, $c_B := \texttt{0}^6\texttt{100111001001}$, and $H(w) := G(G(w)\texttt{1})[:-2]$ (well-defined whenever not $E$/$H$, since $G(u\texttt{1})$ always ends in `00`).

#### Stage 0 — Elementary Invariants, Sound `abs_F`/`abs_G`, and 6 Exact Identities

- **Invariants (short structural inductions on $|w|$):**
  - Whenever not $E$/$H$: $|G(w)| \ge 3$, $|F(w)| \ge 5$ ($\ge 6$ if $w$ ends in `1`).
  - $G(w)$ never ends in `10`; $G(w\texttt{1})$ always ends in `00`; $G^2(w) \in \Sigma^*(\texttt{00}\mid\texttt{11})$; $G^3(w) \in \Sigma^*(\texttt{000}\mid\texttt{0011}\mid\texttt{111})$.
  - **Lemma 1 & Lemma 2:** $F(w)$ never ends in $\texttt{10}\texttt{1}^k$ or $\texttt{1000}\texttt{1}^k$ ($k \ge 0$). Together with the length bounds and `G`-invariants, all 6 base cases of `(abs_F, abs_G)` (`ε, 1, 01`) are sound for **all** $w \in \{0,1\}^*$ of every length (not restricted to $\mathrm{Im}(F)$).
  - **Exact `H` rules:** $H(A\texttt{0}) = G(A)\texttt{0}$, $H(A\texttt{11}) = G(A)\texttt{00}$, $H(A\texttt{001}) = F^2(A)$, $H(A\texttt{101}) = H$.
- **6 exact algebraic identities (elementary rewrites from `F`/`G` rules, holding for all $X \in \{0,1\}^*$ including $E$/$H$):**
  1. $F(X\texttt{001}^4) = X\texttt{0}^7\texttt{1}$.
  2. $F^2(X\texttt{0}^7\texttt{1}) = G^3(X)\texttt{000100111}$.
  3. **Corollary B identity:** $F^3(V\mathbin{+\!+}c_B) = F^2(G^2(F(H^3(V))))\mathbin{+\!+}\texttt{11}\mathbin{+\!+}s_5$, via the exact intermediate steps:
     - $F(V\mathbin{+\!+}c_B) = F(H^3(V))\texttt{001100100110011}$ (from Identity 5 with $X = V\texttt{00}$ and $H(V\texttt{00})\texttt{001} = G(V)\texttt{10001}$),
     - $F^2(V\mathbin{+\!+}c_B) = F(H^3(V))\texttt{00110010}^5\texttt{11001}$ (local step on the tail!),
     - $F^3(V\mathbin{+\!+}c_B) = F^2(G^2(F(H^3(V))))\mathbin{+\!+}\texttt{11}\mathbin{+\!+}s_5$.
  4. **Link 1:** $F^2(X\texttt{00110011}) = H(X)\mathbin{+\!+}s_5$ (via $F(X\texttt{00110011}) = X\texttt{0}^5\texttt{11001}$).
  5. **Link 2:** $F(X\texttt{0000100111001001}) = F^3(H(X)\texttt{001})\texttt{00110011}$ (via $F(X\texttt{00001}) = H(X)\texttt{001001}$ and Link 5).
  6. **Links 4 & 5:** $F^2(X\texttt{0011}) = F^2(G^2(X))\texttt{11}$ and $F(X\texttt{00111}) = F(X)\texttt{00001}$.

#### Stage 1 — Minimal 8 Direct `abs_F` Funnels + `G^3` Pair (Zero Prefix Splitting)

Starting from `CORE0` (0 visits), `abs_F` closes each suffix directly against prior closed suffixes:
- **Pre-$G^3$ (4 funnels):** `0^6 1 00 111` (22 steps, $\le 22$), `0^6 1 00 1` (4, $\le 26$), `111 000 1 00 111` (15, $\le 15$), `1 000 1 00 111` (10, $\le 27$).
- **$G^3$ pair (Identities 1–2):** `0^7 1` ($\le 29$, since $G^3(X)\texttt{000100111}$ ends in `0^6 1 00 111` or `1 000 1 00 111`) and `00 1^4` ($\le 30$).
- **Post-$G^3$ (4 funnels):** `1^5` (17, $\le 43$), `00 11 0^5 1 00 111` (5, $\le 27$), `1000 1 00 111 00 1 00 1` (3, $\le 25$), `1 0^5 1 00 111 00 1 00 1` (3, $\le 25$).

*(Note: even `1^6`, `0^8 1`, and `00 11 000 1 00 111` are redundant in this minimal chain.)*

#### Stage 2 — Theorem A (Universal Loop Exit, $\le 37$ Visits)

**Statement:** For every $X \in \{0,1\}^*$, if $U := F^2(G^2(F(X)))$ is not $E$/$H$, then $U\mathbin{+\!+}\texttt{11}\mathbin{+\!+}s_5$ reaches $E$, $H$, or $\Sigma^*\mathrm{CORE}_0$ in $\le 37$ visits.

**Proof:**
- $|X| < 5$: 31 concrete words, checked directly.
- $|X| \ge 5$: $\{0,1\}^5$ is partitioned into the 6 mutually exclusive suffixes `{0, 11, 101, 0001, 01001, 11001}`. For each pattern $p$ and every abstract suffix $u \in \mathrm{abs\_F}^2(\mathrm{abs\_G}^2(\mathrm{abs\_F}(p)))$, `abs_F` closes $u\mathbin{+\!+}\texttt{11}\mathbin{+\!+}s_5$ directly against Stage 1 in $\le 10$ steps ($\le 37$ total).

#### Stage 3 — Corollary B (`0^6 1 00 111 00 1 00 1`, $\le 40$ Visits)

Immediate from Identity 3 + Theorem A applied to $X := H^3(V)$.

#### Stage 4 — Theorem C (`0^5 1 00 111`, Zero Prefix Splitting, $\le 52$ Visits)

With $c_B = \texttt{0}^6\texttt{100111001001}$ closed, `abs_F` closes $s_5 = \texttt{0}^5\texttt{100111}$ **directly in 15 steps with zero prefix splitting** ($\le 52$ total).

#### Stage 5 — Theorem D (Links 1–6 $\implies$ All of `(O1)`, $\le 68$ Visits)

- **Link 1:** `0011 0011` ($\le 54$, Identity 4 + Theorem C).
- **Link 2:** `0000 1 00 111 00 1 00 1` ($\le 55$, Identity 5 + Link 1).
- **Link 3:** `0^4 1 00 111` closes directly in `abs_F` (7 steps, $\le 57$).
- **Link 4:** `00 11` closes via Identity 6 (`abs_F^2(abs_G^2(ε)) ++ 11` closes in 3 steps, $\le 59$).
- **Link 5:** `00 111` closes via Identity 6 (`abs_F(ε) ++ 00001` closes in 8 steps, $\le 65$).
- **Link 6 (hand, 5 lines):** For any `1`-ending $w$, if $w_1 = F(w) \notin \{E, H\}$ then $|w_1| \ge 6$ and $w_1$ ends in `1`, so by Lemma 1 either $w_1$ ends in `{0011, 00111, 001^4, 1^5}` or $w_1 = Y\texttt{001}$. If $Y$ ends in `1`, $w_2 = F^2(Y)\texttt{1}$ ends in `11` (hence `{0011, 00111, 001^4, 1^5}`); if $Y = Z\texttt{0}$, $w_2 = G^2(Z)\texttt{1001}$ and $w_3 = F^2(G^2(Z)\texttt{1})\texttt{1}$ ends in `11` (hence `{0011, 00111, 001^4, 1^5}`). Total: $\le 3 + 65 = 68$ `F`-visits.

---

### 2. Verified by Script ([prove_o1.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/prove_o1.py))

All checks below ran cleanly in `< 1 s` with **0 mismatches**:
- `check_invariants_and_soundness()` from [prove_o2.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/prove_o2.py): `Im(F)` invariants on all $L \le 14$, `(abs_F, abs_G)` soundness on all $L \le 13$.
- `verify_stage0_identities()`: all 6 algebraic identities (including the exact $F^1$ and $F^2$ intermediates of Corollary B) and the $G^3$ image lemma verified on **all 8,191 words $L \le 12$** (exact $E$/$H$ agreement included).
- `verify_complete_o1_proof()`:
  - Stage 1 minimal 8 direct `abs_F` funnels (max step count 22).
  - Stage 2 Theorem A: exactness of the 6-pattern partition of $\{0,1\}^5$; per-$u$ closure of all `u`-suffixes (`0`: 16, `11`: 60, `101`: 0, `0001`: 94, `01001`: 72, `11001`: 77 — every single `u` closes in $\le 10$ steps, $\le 37$ total); direct check of all 31 short words $|X| < 5$.
  - Stage 4 zero-split closure of `0^5 1 00 111` (15 steps, $\le 52$).
  - Stage 5 zero-split closure of Links 3–5 (7, 3, 8 steps $\implies$ uniform bound $\le 68$).
  - Exhaustive sanity check on all 16,383 `1`-ending words $L \le 14$ (100% stop, max observed 9 $\le 68$).

---

### 3. Open / Conjecture

**None.** No conjectures remain in either `(O1)` or `(O2)`; every step is either an elementary structural induction/rewrite on `F`/`G` or a tiny finite `abs_F`/`abs_G` certificate ready for direct Lean 4 formalization.
