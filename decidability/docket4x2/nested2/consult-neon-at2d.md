### Headline Verdict

1. **Adversarial verdict:** `(O1)` still looks **true** and the ~37-visit ceiling looks **real** (~8M C hill-climbing evaluations up to $L = 500$ never exceeded $v = 37$, and we found an exact 49-bit word realizing $v = 37$).
2. **Main proved theorem:** Using the composition-image approach (Direction 1), **all of `(O1)` reduces unconditionally — with zero prefix splitting — to a single 11-bit suffix**:
   $$(\star)\quad \text{Every } W \mathbin{+\!+} \texttt{0}^5\texttt{100111} \text{ reaches } E,\; H,\text{ or } \Sigma^*\mathrm{CORE}_0 \text{ under raw } F.$$
3. **Sharper reduction of $(\star)$:** Introducing the auxiliary map $H(w) := G(G(w)\texttt{1})[:-2]$, $(\star)$ itself reduces unconditionally to only **three narrow subcases** of $W$ ending in `111`:
   - $(\star\text{a})$ $Z\texttt{0011111}\texttt{0}^5\texttt{100111}$ (when $F(Z) = Y\texttt{001}$, $Y$ `1`-ending, and $H^2(F^3(Y))$ ends in `1`),
   - $(\star\text{b})$ $Z\texttt{1001001111}\texttt{0}^5\texttt{100111}$ (when $H^2(F^3(Z\texttt{1}))$ ends in `1`),
   - $(\star\text{c})$ $Z\texttt{100111}\texttt{0}^5\texttt{100111}$ (when $F^2(Z\texttt{1})$ ends in `1001` and $H^2(F^2(Z\texttt{1}))$ ends in `001` or `00`).
4. **Why a naive 1-cycle proof of $(\star)$ is false:** A concrete `101`-free witness of length 66 actually recurs once from $W\texttt{0}^5\texttt{100111}$ back to $W'\texttt{0}^5\texttt{100111}$ in 5 steps (`1111` $\to^5$ `00111` $\to^5$ `0^6`), and our 49-bit $v = 37$ witness recurs twice (`0001` $\to^5$ `1111` $\to^5$ `0011` $\to^5$ `0^6`, then +22 to `CORE0`). So closing $(\star)$ requires ruling out a **chained** 2-cycle of $H^3$-loops, not a single one.

All new proofs, identities, and witnesses are verified in [reduce_o1.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/reduce_o1.py) (building on [fg.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/fg.py), [prove_o2.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/prove_o2.py), [o1_funnels.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/o1_funnels.py)) and archived in [o1_notes.md](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/o1_notes.md). All three scripts pass with 0 mismatches.

---

### 1. Proved by Hand + Verified Finite-Suffix Certificates ([reduce_o1.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/reduce_o1.py))

#### A. New composition images & block/spine bounds (proved by hand, checked on 400 random words)

Define $H(w) := G(G(w)\texttt{1})[:-2]$ (well-defined of length $|w|+1$, since $G(u\texttt{1})$ always ends in `00`). By direct expansion of the `F`/`G` recursion:
- **Exact `H` rules:** $H(A\texttt{0}) = G(A)\texttt{0}$, $H(A\texttt{11}) = G(A)\texttt{00}$, $H(A\texttt{001}) = F^2(A)$, $H(A\texttt{101}) = H$.
- **One-way `0`-trap for `H`:** $H(w)$ ends in `1` **iff** $w$ ends in `1001` (since $F^2(A)$ ends in `1` iff $A$ ends in `1`). Once $H^k(w)$ ends in `0`, $H^m(w)$ ends in `0` for all $m \ge k$.
- **Iterated `G` images:** $G^2(X) \in \Sigma^*(\texttt{00} \mid \texttt{11})$; $G^3(X) \in \Sigma^*(\texttt{000} \mid \texttt{0011} \mid \texttt{111})$ (prior); $G^4(X) \in \Sigma^*(\texttt{000} \mid \texttt{111})$ (and thus all $G^k(X)$, $k \ge 4$).
- **Blockwise `G` & `(00001)^5` funnel:** For $k \ge 3$, $G(Z\texttt{0}^k\texttt{1}) = G(Z)\texttt{1}^{k-3}\texttt{0000}$. Hence $F(Z(\texttt{00001})^m) = G(G(Z)\texttt{1})(\texttt{10000})^{m-1}\texttt{1001}$ ($m \ge 1$) and $F^2(Z(\texttt{00001})^5)$ ends in `1^5` (universal).
- **Spine-Depth Bound:** Define $u_0 = w$, $u_{i+1} = F(Y_i)$ while $u_i = Y_i\texttt{001}$. Then $F(w) = F(u_d)\texttt{1}^d$, so any `001`-spine of depth $d \ge 4$ (or $d = 3$ with `1`-ending $u_3$) lands directly in $\Sigma^*(\texttt{1}^5 \mid \texttt{001}^4)$.

#### B. New unconditional universal funnels (verified in `abs_F`, zero splitting)

Once `0^7 1` and `00 1^4` are closed (from the $G^3$ lemma in [o1_funnels.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/o1_funnels.py)), `abs_F` closes **directly without any prefix splitting**:
- **`1^5`** (15 steps), `1^5 001` (3), `0001 0001` (1), `000001 000001` (1), `(0011001)^2` (1),
- **`0^5 1 00 111`-vicinity:** `0^4 1 00 11` (2), `1 0^5 1 00 1 0000 1` (4), `1 00 1 0^5 1 00 111` (1), `00 11 0^5 1 00 111` (5), `1 00 1 00 1 0000 1` (6), `1000 1 00 111 00 1 00 1` (3), `100 1 00 111 00 1 00 1` (3), `000 1 00 11 00 11` (2), `000 11 00 1 00 11 00 11` (2), `1 0^5 1 00 111 00 1 00 1` (1), `11 0000 1 00 111 00 1 00 1` (3), `00 11 0^6 1 00 1 0000 1` (2).

#### C. Depth-0 reduction $(\star) \implies \text{all of (O1)}$ (proved by hand + verified in [reduce_o1.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/reduce_o1.py))

Assume only $(\star)$ (`0^5 1 00 111` is universal):
1. **Link 1 (hand):** $F^2(X\texttt{00110011}) = H(X)\texttt{0}^5\texttt{100111} \implies$ `0011 0011` is universal.
2. **Link 2 (hand):** $F(C\texttt{0000100111001001}) = F^3(H(C)\texttt{001})\texttt{00110011} \implies$ `0000 1 00 111 00 1 00 1` is universal.
3. **Link 3 (`abs_F`, $d=0$):** `0^4 1 00 111` closes in 7 steps.
4. **Link 4 (`abs_F`, $d=0$):** $F^2(X\texttt{0011}) = F^2(G^2(X))\texttt{11}$ closes in 3 steps from `abs_F(abs_F(abs_G(abs_G(())))) ++ 11` (zero splitting on $X$).
5. **Link 5 (`abs_F`, $d=0$):** $F(X\texttt{00111}) = F(X)\texttt{00001}$ closes in 8 steps from `abs_F(()) ++ 00001` (zero splitting on $X$).
6. **Link 6 (hand, 5 lines):** For any `1`-ending $w$, $w_1 = F(w) \in \Sigma^*\texttt{001}^r$ ($r \ge 1$). If $r \ge 2$, $w_1$ ends in `{0011, 00111, 001^4, 1^5}` (all closed). If $r = 1$ ($w_1 = Y\texttt{001}$): if $Y$ ends in `1`, $w_2 = F^2(Y)\texttt{1} \in \Sigma^*\texttt{001}^{s+1}$ ($s+1 \ge 2$); if $Y = Z\texttt{0}$, $w_2 = G^2(Z)\texttt{1001}$, so $w_3 = F^2(G^2(Z)\texttt{1})\texttt{1} \in \Sigma^*\texttt{001}^{s+1}$ ($s+1 \ge 2$).

#### D. Reduction of $(\star)$ to $(\star\text{a})$–$(\star\text{c})$ (proved by hand + checked on 400 words & all $|W|\le 5$)

Key identity (hand, verified):
$$F^3(V\texttt{0}^6\texttt{100111001001}) = F^2(G^2(F(H^3(V))))\texttt{11}\texttt{0}^5\texttt{100111},$$
which lands in `00 11 0^5 1 00 111` (closed in 5 steps!) whenever $H^3(V)$ ends in `0`, and in `111 0^5 1 00 111` when $H^3(V)$ ends in `1`. Now split $W$ in $W\texttt{0}^5\texttt{100111}$:
- $W$ ends in `0`, `0011`, `1001`: already closed unconditionally. $W$ ends in `101`: halts ($H$).
- $W = X\texttt{0001}$: $F^2 = G^4(X)\texttt{000100111001001}$. By the $G^4$ lemma, either `1000 1 00 111 00 1 00 1` (closed in 3 steps) or $V\texttt{0}^6\texttt{100111001001} \xrightarrow{F^3}$ closed or `111 0^5 1 00 111`.
- $W = X\texttt{1011}$: $F^2 = G^3(X\texttt{1})\texttt{000100111001001}$; same reduction via the $G^3$ lemma to `111 0^5 1 00 111`.
- $W = Z\texttt{00111}$: $F(Z\texttt{00111}\texttt{0}^5\texttt{100111}) = Z\texttt{0010}^6\texttt{100100001}$ (**local!**) and $F^2 = H^2(F^2(Z))\texttt{00100111001001}$.
  - If $Z = A\texttt{0}$, $F^2(Z) = G^2(A)\texttt{100}$, so $H^2(F^2(Z)) = H(G^2(A)\texttt{1})\texttt{000}$. Since $G^2(A) \in \Sigma^*(\texttt{00}\mid\texttt{11})$, $H(G^2(A)\texttt{1})$ ends in `1` (`1 0^5 1 00 111 00 1 00 1`, closed in 1 step) or `00` ($V\texttt{0}^7\ldots$ with `0`-ending $V$, so $H^3(V)$ ends in `0` and $F^5$ closes in `00 11 0^5 1 00 111`). Thus **all `000 111 0^5 1 00 111` close unconditionally**; only `1`-ending $Z$ survives ($(\star\text{c})$).
- $W = Z\texttt{1111}$: $F^2 = H(G(Z))\texttt{0}^5\texttt{100111001001}$. If $H(G(Z))$ ends in `1`, closed in 1 step. Else $H(G(Z)) = V\texttt{0}$, and $H^3(V)$ ends in `0` (closing at $k=5$) whenever $Z$ ends in `11` ($V = G(A)\texttt{11}$), `000` ($V = G(B)\texttt{11}$), `110` ($V = B\texttt{000}$), or `0010` ($V = F(C)\texttt{00}$). Only $Z$ ending in `001` ($(\star\text{a})$) or `100100` ($(\star\text{b})$) can keep $H^3(V)$ `1`-ending.

---

### 2. Checked by Script (Empirical / Adversarial)

- **Concrete witnesses (verified in [reduce_o1.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/reduce_o1.py)):**
  - `101`-free 1-cycle witness (length 66): `1^20 0001110011111110010000100001 0011111 0^5 1 00 111` hits `1111 s5` ($k=0$) $\to$ `00111 s5` ($k=5$) $\to$ `0^6 1 00 111` ($k=10$) $\to$ `CORE0` ($k=32$).
  - $v = 37$ witness (length 49): `1^16 00 11001110110010000001 0^5 1 00 111` hits `0001 s5` ($k=0$) $\to$ `1111 s5` ($k=5$) $\to$ `0011 s5` ($k=10$) $\to$ `0^6 1 00 111` ($k=15$) $\to$ `CORE0` ($k=37$).
- **Adversarial C simulated annealing (~8M evaluations, $L \le 500$):**
  - General `1`-ending raw visit count ($L \le 500$): **max $v = 37$**.
  - Pre-funnel steps before `{CORE0, 1^6, 001^4, 0^7 1, 0^6 1001, 0^6 100111, 1000100111}` ($L \le 500$): max **13** (worst word already hit `0^5 1 00 111` at $k = 3$, total $v = 35$).
  - Targeted SA on $W \mathbin{+\!+} \texttt{0}^5\texttt{100111}$ ($L \le 230$, 1.5M evals): max **15** steps to `0^6 1 00 111` ($15 + 22 = 37$).
  - Targeted SA on `Z 1 001 0011 0011`, `Z 001 00111 0011`, `Z 0000 1 00 111 00 1 00 1` (4.8M evals): max $v = 36$.
  - On 50,000 random long `Z`, $F^5(Z\texttt{00111}\texttt{0}^5\texttt{100111})$ never landed in `111 0^5 1 00 111` (only `0011` or `0`-ending).

---

### 3. Open / Inferred

- **What remains to close AT2 completely:** Only proving $(\star\text{a})$–$(\star\text{c})$ — equivalently, showing that an orbit starting in `111 0^5 1 00 111` cannot loop infinitely through $H^3(V) \in \Sigma^*\texttt{1}$ (every 5-step loop requires $V, H(V), H^2(V)$ to all end in `1001`).
- **Why it is plausible (inference):** Each 5-step loop replaces $Z$ by $F^2(G^2(F(H^3(V))))$, which itself must satisfy the $H^3$-`1`-ending constraint on the next cycle. Empirically, `Z 1111 s5` can enter `00 111 s5` once (witnessed above), and `Z 00 111 s5` was never observed to re-enter `111 s5` at all. Checking whether the *output* $F^2(G^2(F(X)))$ (for `1`-ending $X$) can ever satisfy the `1001`-chain condition of $(\star\text{a})$–$(\star\text{c})$ is the natural next algebraic attack — and if it holds, AT2 closes completely with the exact same `abs_F`/composition machinery already built for Lean.
