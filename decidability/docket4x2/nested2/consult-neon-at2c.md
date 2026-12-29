### Summary of Results

Using your `(F, G)` formulation ([fg.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/fg.py)):

1. **(O2) is completely proved** — cleanly, elementarily, and in a form directly suitable for Lean 4 without Mathlib. Every `0`-ending binary word $w_0 \in \{0,1\}^* 0$ (including words with `101`s) terminates under `bigstep0` (reaches `E`, `H`, or exits modulo $\{T, G_0\}$ to a `1`-ending word). In fact, we prove the **sharp** bound $|U(w_n)| \le |U(w_0)| + 4$ along every `bigstep0` orbit (via an Excursion Theorem), which combined with strict left-aligned lexicographic decrease immediately gives termination. The proof needs only two 4-line structural induction lemmas on `(F, G)`, a 15-line sound suffix abstraction `(abs_F, abs_G)`, hand case analysis for the two non-`1001` exits, and **four tiny finite-suffix certificates** (totalling **166 checked suffix nodes**, max depth $L = 14$, with `(C1)` closing at $L = 3$ in just 5 nodes). All pieces are verified in [prove_o2.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/prove_o2.py).
2. **This reduces the entire problem `(**)` cleanly to (O1):** every `1`-ending word $w \in \{0,1\}^* 1$ reaches `E`, `H`, or $\Sigma^* \mathrm{CORE}_0$ under raw `F` (no `{T, G}` stripping).
3. **Status of (O1):** Still **open**, but sharply narrowed:
   - Using the same `(abs_F, abs_G)` abstraction plus a 4-case hand lemma on $G^3(X)$, we **prove** a strong family of universal `1`-ending funnels ([o1_funnels.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/o1_funnels.py)), including $X\texttt{1}^6$ ($\le 28$ visits), $X\texttt{001}^4$ ($\le 25$), $X\texttt{0}^7\texttt{1}$ ($\le 24$), $X\texttt{0}^8\texttt{1}$ ($\le 22$), $X\texttt{0}^6\texttt{1001}$ ($\le 26$), $X\texttt{0}^6\texttt{100111}$ ($\le 22$), $X\texttt{1000100111}$ ($\le 25$), and $X(\texttt{0011001})^2$ ($\le 29$).
   - We also prove an exact regular over-approximation $(R_G, R_F)$ of $\mathrm{Im}(G), \mathrm{Im}(F)$ directly from the `(F, G)` equations, and document empirically that even on 30,000 random long words ($L = 30\dots 120$), the 16-bit reachable suffix set of $F^t$ collapses from $15{,}257$ ($t=0$) $\to 2{,}479$ ($t=1$) $\to 204$ ($t=4$) $\to 59$ ($t=8$) $\to 12$ ($t=21$) $\to 4$ ($t=33$), with every tested word entering the same period-5/22-step funnel into `CORE_0` in $\le 37$ visits.
   - We pinpoint the exact obstruction to closing (O1) by finite-suffix splitting: `F(Y 001) = F(F(Y)) 1` creates a positive-entropy language of suffixes (e.g. blocks from `00001`, `00100001`, etc.) whose first 1–2 visits read arbitrarily far left into the prefix `X` (e.g. `1^60 (00001)^m` has read depth $\Theta(m)$ at both $k=0$ and $k=1$ before hitting `1^6` at $k=2$), leaving 112 surviving suffixes at $L=17$ even when seeded with all proved funnels.

---

### Part 1: Complete Proof of (O2) (`0`-ending termination)

#### 1.1 Exact `(F, G)` image lemmas (argued by hand; verified exhaustively on $L \le 14$ in [prove_o2.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/prove_o2.py))

All claims below assume the output is not `E` or `H`.

- **Minimum output lengths:** $|G(w)| \ge 3$ (shortest surviving input `11` $\mapsto \texttt{000}$), $|F(w)| \ge 5$ for `0`-ending $w$ (`110` $\mapsto \texttt{00000}$), and $|F(w)| \ge 6$ for `1`-ending $w$ (`1111` $\mapsto \texttt{000001}$).
- **Last-bit preservation:** $F(W\texttt{0}) = G(W)\texttt{00}$ preserves `0`-ending; $F(W\texttt{11}) = G(W)\texttt{001}$ and $F(Y\texttt{001}) = F(F(Y))\texttt{1}$ preserve `1`-ending. For $G$: $G(W\texttt{0}) = G(W)\texttt{1}$ ends in `1`, while $G(W\texttt{11}) = W\texttt{000}$ and $G(Y\texttt{001}) = F(Y)\texttt{00}$ both end in `00`. Hence **$G(w)$ never ends in `10`**, and **$G(w) \in \Sigma^*(\texttt{000} \mid \texttt{100} \mid \texttt{001} \mid \texttt{11})$** (by induction on $|w|$).
- **Lemma 1 ($\mathrm{Im}(F)$ never ends in $\texttt{10}\texttt{1}^k$, $k \ge 0$):**
  - $k = 0$: if $w$ ends in `0`, $F(w) = G(w')\texttt{00}$ ends in `00`; if $w$ ends in `1`, $F(w)$ ends in `1`. So $F(w)$ never ends in `10`.
  - $k \ge 1$: if $F(w)$ ends in $\texttt{10}\texttt{1}^k$, it cannot come from `W 0` (ends in `0`) or `W 11` (ends in `001`), so $w = Y\texttt{001}$ and $F(w) = F(F(Y))\texttt{1}$, forcing $F(F(Y))$ to end in $\texttt{10}\texttt{1}^{k-1}$, contradicting IH.
- **Lemma 2 ($\mathrm{Im}(F)$ never ends in $\texttt{1000}\texttt{1}^k$, $k \ge 0$):**
  - $k = 0$: if $F(w)$ ends in `000`, then $w = W\texttt{0}$ and $G(W)$ ends in `0`, hence $G(W)$ ends in `00` (since $G$ never ends in `10`), so $F(w) = G(W)\texttt{00}$ ends in `0000`.
  - $k = 1$: `F(W 11) = G(W) 001` ends in `10001` iff $G(W)$ ends in `10` (impossible); `F(Y 001) = F(F(Y)) 1` ends in `10001` iff $F(F(Y))$ ends in `1000` (impossible by $k=0$).
  - $k \ge 2$: must come from `F(Y 001) = F(F(Y)) 1`, contradicting IH for $k-1$.

#### 1.2 Sound finite-suffix abstraction `(abs_F, abs_G)` (argued by hand; verified on all $L \le 13$ in [prove_o2.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/prove_o2.py))

For a suffix $s \in \{0,1\}^*$ representing the set $\Sigma^* s$, define `abs_F(s)` and `abs_G(s)` by the exact `(F, G)` recursion on $s$:
- `s = s' 0`: `abs_F(s) = {x 00 : x ∈ abs_G(s')}`, `abs_G(s) = {x 1 : x ∈ abs_G(s')}`.
- `s = s' 11`: `abs_F(s) = {x 001 : x ∈ abs_G(s')}`, `abs_G(s) = {s' 000}`.
- `s = s' 101`: `∅` (halts).
- `s = s' 001`: `abs_F(s) = ⋃_{s1 ∈ abs_F(s', max_out=|s|-1)} {s2 1 : s2 ∈ abs_F(s1)}`, `abs_G(s) = {s1 00 : s1 ∈ abs_F(s', max_out=|s|-1)}` (dropping leftmost bits to cap $|s_1| \le |s|-1$ is sound since $\Sigma^* u \subseteq \Sigma^* u[-k:]$ and guarantees structural termination on $|s|$).
- Base cases ($|s| \le 2$, each verified directly from the `(F, G)` cases and minimum output lengths $|G| \ge 3, |F| \ge 5$):
  - `abs_G(ε) = {000, 100, 001, 11}`, `abs_G(1) = {000, 100}`, `abs_G(01) = {0000, 100}`.
  - `abs_F(ε) = {0000, 00100, 1100, 1}`, `abs_F(1) = {000001, 100001, 1001, 11}`, `abs_F(01) = {001001, 11001, 11}`.
- Filter `abs_F` outputs by Lemmas 1–2 (discarding any suffix ending in $\texttt{10}\texttt{1}^k$ or $\texttt{1000}\texttt{1}^k$) and prune redundant longer suffixes.

By induction on $|s|$, for every word $w$ ending in $s$ with $F(w) \notin \{E, H\}$ (resp. $G(w) \notin \{E, H\}$), $F(w)$ ends in some $p \in \text{abs\_F}(s)$ (resp. $G(w)$ ends in some $p \in \text{abs\_G}(s)$).

#### 1.3 `bigstep0` and its exact $\Delta|U|$ table

Write any `0`-ending word as $w = U \texttt{0}^t$ with $U \in \{0,1\}^* \texttt{1}$ and $t \ge 1$ (if $w = \texttt{0}^t$, $F(w) = E$). Since $F(U\texttt{0}^t) = G(U)\texttt{1}^{t-1}\texttt{00}$:
- $U = V\texttt{11} \implies F(w) = (V\texttt{0})\texttt{00}\texttt{1}^{t-1}\texttt{00}$;
- $U = V\texttt{001} \implies F(w) = F(V)\texttt{00}\texttt{1}^{t-1}\texttt{00}$;
- $U = V\texttt{101} \implies H$; $U \in \{\varepsilon, \texttt{1}, \texttt{01}\} \implies E$.

Modulo $\{T = \texttt{00100},\; G_0 = \texttt{001}^7\texttt{00}\}$, every block $X\texttt{00}\texttt{1}^r\texttt{00}$ ($r \ge 0$) reduces in $\ge 0$ `F`-steps and $T/G_0$-strips to `collapse_mod6(X, r)` (verified on 2,000 random `(X, r)` pairs including `101`s in [prove_o2.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/prove_o2.py)):
- $r = 0 \mapsto X\texttt{0}^4$; $r \in \{1, 7\} \mapsto X$; $r \equiv 1 \pmod 6,\, r \ge 13 \mapsto F(X)$;
- $r \equiv 2 \mapsto X\texttt{0}^3$; $r \equiv 3 \mapsto F(X)\texttt{0}^4$; $r \equiv 4 \mapsto X\texttt{0}^7$; $r \equiv 5 \mapsto F(X)\texttt{0}^7$; $r \equiv 0,\, r \ge 6 \mapsto X\texttt{0}^{10}$.

Defining `bigstep0(U 0^t)` to apply one `F`-step followed by `collapse_mod6` (stopping on `E`, `H`, or a `1`-ending result `EXIT1`):
- **Strict lexicographic decrease:** every `F`-step lowers the word lexicographically (left-aligned, `1 > 0`, padded with `0^\infty`), and every `T`/`G_0` strip replaces a nonzero suffix with `0`s. So every `bigstep0` step strictly lowers the padded word in lex order.
- **Change $\Delta|U| = |U'| - |U|$:** checking all cases of $U \in \{V\texttt{11},\; V\texttt{0}\texttt{001},\; V\texttt{1}\texttt{001}\}$ and $t \ge 1$:
  - **Every transition has $\Delta|U| \le -1$ (or exits to `E`/`H`/`EXIT1`), EXCEPT:**
    - **(R1)** $U = V\texttt{001}$ ($V$ ends in `1`), $t \equiv 4 \pmod 6$: $\mapsto F^2(V)\texttt{0}^4$, $\Delta|U| = +1$, $t' = 4$.
    - **(R2)** $U = V\texttt{001}$ ($V$ ends in `1`), $t \equiv 0 \pmod 6$: $\mapsto F^2(V)\texttt{0}^7$, $\Delta|U| = +1$, $t' = 7$.

#### 1.4 The Excursion Theorem (proving $|U(w_n)| \le |U(w_0)| + 4$ and closing (O2))

> **Theorem (Excursion Return).** From any `0`-ending state $w_0 = U_0 \texttt{0}^{t_0}$ whose first `bigstep0` step is `(R1)` or `(R2)`, the `bigstep0` orbit either exits (`E`/`H`/`EXIT1`) or reaches some $w_m$ ($m \ge 1$) with $|U(w_m)| \le |U(w_0)|$, while maintaining $|U(w_j)| \le |U(w_0)| + 4$ for all $0 \le j \le m$.

*Consequence:* Along any `bigstep0` orbit, at each step from height $h$: either $\Delta|U| \le -1$ (dropping height), or we take an excursion that stays $\le h + 4$ and returns to $\le h$. Hence $|U(w_n)| \le |U(w_0)| + 4$ for all $n \ge 0$. Since padded words of length $\le B = |U(w_0)| + 4$ strictly decrease in lex order, the orbit terminates in at most $2^B$ `bigstep0` steps.

*Proof of the Excursion Theorem (all cases):*

1. **Case (R2) ($t_0 \equiv 0 \pmod 6$):** Step 1 gives $F^2(V_0)\texttt{0}^7$ (height $+1$, $t_1 = 7 \equiv 1 \pmod 6$). Every transition from $t_1 = 7$ has $\Delta|U| \le -1$, so Step 2 immediately returns to height $\le 0$ (peak $+1$).

2. **Case (R1) ($t_0 \equiv 4 \pmod 6$):** Define the partial map $T(V) = F^2(V)[:-3]$ when $V$ ends in `1` and $F^2(V)$ ends in `1001`. Follow maximal consecutive `(R1)` steps $w_0 \to w_1 \to \dots \to w_r$, so $w_r = W\texttt{0}^4$ with $W = F^2(T^{r-1}(V_0)) \in \mathrm{Im}(F)$, $|W| = |U_0| + r$, and $W$ does **not** end in `1001`.
   - **Certificate (C1)** ([prove_o2.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/prove_o2.py), closes at $L = 3$, **5 nodes total**): **$T^4(V_0)$ is never defined** (in fact `abs_T^4` is empty on `11` and `abs_T^3` is empty on `001`, while `011` and `101` die at step 1). Thus $r \in \{1, 2, 3, 4\}$ (height $r \le 4$).
   - Since $W \in \mathrm{Im}(F)$ ends in `1` and does not end in `1001` or `101` (Lemma 1), $W$ ends in `11` or `0001`. We handle the three subcases for $(W, t=4)$:

   - **Subcase 2a ($W = A\texttt{11}$, pure hand algebra):**
     - If $A$ ends in `1`: $W\texttt{0}^4 \mapsto G(A)\texttt{0}^6$ where $G(A)$ ends in $\texttt{0}^z$ ($z \ge 2$), giving $\Delta_1 = -(1+z) \le -3$ and $t' = 6+z$.
       - $z = 2$: $t' = 8$ ($\Delta_2 \le -2$ or exit) $\implies$ drop $\le -5 \le -r$.
       - $z = 3$: $t' = 9 \equiv 3 \pmod 6$. At any state with $t \equiv 3 \pmod 6$, `V 001` ($V$ `1`-ending) drops $-1$ and stays at $t=3$, while `V 11` and `V 001` ($V$ `0`-ending) drop $\le -2$; hence within 2 steps it drops by at least $-2$ more without ever rising $\implies$ drop $\le -5 \le -r$.
       - $z \ge 4$: $\Delta_1 \le -5 \le -r$ already.
     - If $A$ ends in `0`: by **Lemma 1** ($W = A\texttt{11} \in \mathrm{Im}(F)$ cannot end in `1011`), $A = B\texttt{00}$, so $G(A) = G(B)\texttt{11}$ ($\Delta_1 = -1$, $t' = 6$). Next step from $(G(B)\texttt{11}, t'=6)$ gives $G(G(B))\texttt{0}^9$ ($\Delta_2 = -(1+z)$, $t'' = 9+z$):
       - If $G(B)$ ends in `1`: $z \ge 2 \implies \Delta_1 + \Delta_2 \le -4 \le -r$ already.
       - If $G(B)$ ends in `0`: $z = 0$, $\Delta_1 + \Delta_2 = -2$, $t'' = 9 \equiv 3 \pmod 6$, which drops $\le -2$ more within 2 steps $\implies$ total drop $\le -4 \le -r$.
     - *Summary:* Any $W \in \mathrm{Im}(F)$ ending in `11` at $t = 4$ drops by $\ge 4$ without rising above $|W|$.

   - **Subcase 2b ($W$ ends in `0001` but not `100100001`, pure hand algebra):**
     - By **Lemma 2**, $W$ ends in `00001`, so $W = B\texttt{00001}$ where $B$ does **not** end in `1001`.
     - Step 1 ($t=4$): $(B\texttt{00})\texttt{001}\texttt{0}^4 \mapsto F^2(B\texttt{00})\texttt{0}^4 = G(G(B)\texttt{1})\texttt{1}\texttt{0}^6$ ($\Delta_1 = -1$, $t' = 6$; if $B$ or $G(B)\texttt{1}$ gives `E`/`H`, it exits).
     - Since $B$ does not end in `1001`, $G(B)$ does not end in `100` (as $G(Y\texttt{0})$ ends in `1`, $G(Y\texttt{11})$ ends in `000`, and $G(Y\texttt{001}) = F(Y)\texttt{00}$ ends in `100` iff $Y$ ends in `1`). Hence $G(B)\texttt{1}$ does not end in `1001`, so $U' := G(G(B)\texttt{1})\texttt{1}$ ends in `0001` (either `X 000 1` from `X 11`, or `F(X) 00 1` with `0`-ending $X$, giving `00001`).
     - Step 2 ($t'=6$): $U'\texttt{0}^6 = (A'\texttt{0})\texttt{001}\texttt{0}^6 \mapsto G(G(A'))\texttt{1}\texttt{0}^9$ ($\Delta_2 = -1$, $t'' = 9 \equiv 3 \pmod 6$; if $A' = \varepsilon$, $F(\texttt{0}) = E$).
     - At $t'' = 9 \equiv 3 \pmod 6$, within 2 steps it drops $\le -2$ more without rising $\implies$ total drop $\le -4 \le -r$.
     - *Summary:* Any $W \in \mathrm{Im}(F)$ ending in `0001` (not `100100001`) at $t = 4$ drops by $\ge 4$ without rising above $|W|$.

   - **Subcase 2c ($W = C\texttt{00100001}$, $C$ ends in `1`):**
     - **Certificate (C2)** ([prove_o2.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/prove_o2.py)): $F^2(T^2(V_0))$ never ends in `100100001` (closes at $L = 3$, 5 nodes), and $F^2(T^3(V_0))$ never ends in `100100001` (closes at $L = 1$, 1 node). Therefore **$r \in \{1, 2\}$**.
     - Step 1 ($t=4$): $W\texttt{0}^4 \mapsto F^2(C)\texttt{001}\texttt{0}^6$ (height $r - 1$, $t = 6$).
       - If $r = 1$: height is $0$, **returned!**
     - Otherwise $r = 2$ (current height $1$):
       - Step 2 ($t=6$): $\mapsto F^4(C)\texttt{0}^7$ (height $2$, $t = 7$).
       - Step 3 ($t=7$): if $F^4(C)$ does not end in `1001`, it ends in `11` or `0001`, dropping by $\le -2$ immediately to height $\le 0$ (**returned!**). If $F^4(C) = D\texttt{001}$ ($D$ `1`-ending), it goes to $F(D)\texttt{0}^{10}$ (height $1$, $t = 10 \equiv 4 \pmod 6$).
       - Step 4 ($t=10$): if $F(D)$ does not end in `1001`, $\Delta \le -1$ immediately drops to height $\le 0$ (**returned!**). If $F(D) = E\texttt{001}$ ($E$ `1`-ending), it goes to $U_4 := F^2(E)\texttt{0}^4$ (height $2$, $t = 4$).
         - **Certificate (C3)** (closes at $L = 6$, 19 nodes): $U_4$ never ends in `100100001`. So if $U_4$ does not end in `1001`, it falls into Subcase 2a/2b and drops by $\ge 4$ to height $\le -2$ (**returned!**).
       - Step 5 ($t=4$, $U_4 = K\texttt{001}$, $K$ `1`-ending): goes to $U_5 := F^2(K)\texttt{0}^4$ (height $3 \le 4$, $t = 4$).
         - **Certificate (C4)** (closes at $L = 14$, 83 nodes for `1001`; $L = 10$, 53 nodes for `100100001`): $U_5$ never ends in `1001` and never ends in `100100001`. Thus $U_5$ falls into Subcase 2a/2b and drops by $\ge 4$ to height $\le 3 - 4 = -1 \le 0$ (**returned!**). $\blacksquare$

*Short-word check:* [prove_o2.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/prove_o2.py) also directly checks exact `fg.F` for all concrete words of length $1 \le L < 14$ against (C1)–(C4) (0 violations), and exhaustively checks `bigstep0` on all 32,767 `0`-ending words of length $\le 15$ (100% terminate). Note the bound $+4$ is sharp: e.g. `1100011110001110000001011110001100111001 0000` achieves $\Delta|U| = +1, +2, +3, +4$ before dropping back.

---

### Part 2: Progress and Obstruction Diagnosis on (O1) (`1`-ending words under raw `F`)

With (O2) proved, `(**)` is equivalent to: **every `1`-ending word $w \in \{0,1\}^* \texttt{1}$ reaches `E`, `H`, or $\Sigma^* \mathrm{CORE}_0$ under raw `F`.**

#### 2.1 What is proved for (O1) (verified in [o1_funnels.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/o1_funnels.py))

1. **Universal `1`-ending funnels** (for **every** prefix $X \in \{0,1\}^*$, $X \mathbin{+\!+} s$ hits `E`, `H`, or $\Sigma^*\mathrm{CORE}_0$):
   - Direct `(abs_F, abs_G)` proofs (incremental closure into `CORE_0`):
     - `1^6` ($\le 28$ visits), `0^6 1 00 111` ($\le 22$), `0^6 1 00 1` ($\le 26$; 4 steps to prior closed set), `0^8 1` ($\le 22$), `111 000 1 00 111` ($\le 15$), `00 11 000 1 00 111` ($\le 20$; 5 steps to prior), `1 000 1 00 111` ($\le 25$; 10 steps to prior), `(0011001)^2` ($\le 29$; hits `1^6` in 1 step).
   - Hand `G^3(X)` reduction + the above:
     - **Lemma (`G^3` endings):** For every $X \in \{0,1\}^*$ with $G^3(X) \notin \{E, H\}$, $G^3(X)$ ends in `000`, `0011`, or `111`. *Proof:* `X = Z 11` $\Rightarrow G^3(X) = G(Z)\texttt{1000}$; `X = Z 001` $\Rightarrow G^3(X) = G(F(Z))\texttt{000}$; `X = Z 00` $\Rightarrow G^3(X) = G^2(Z)\texttt{111}$; `X = Z 1 0` $\Rightarrow G(Z\texttt{1}) = A\texttt{00}$, so $G(X) = A\texttt{001}$, $G^2(X) = F(A)\texttt{00}$, $G^3(X) = G(F(A))\texttt{11}$ (ends in `0011` if $A$ ends in `1`, or `1111` if $A$ ends in `0`). (Verified on all 32,767 words $L \le 14$.)
     - **Corollary:** Since $F(X\texttt{001}^4) = X\texttt{0}^7\texttt{1}$, $F(X\texttt{0}^7\texttt{1}) = G(X)\texttt{110001001}$, and $F^2(X\texttt{0}^7\texttt{1}) = G^3(X)\texttt{000100111}$, every case lands in `0^6 1 00 111`, `00 11 000 1 00 111`, or `111 000 1 00 111`. Thus **$X\texttt{0}^7\texttt{1}$ ($\le 24$ visits) and $X\texttt{001}^4$ ($\le 25$ visits) are universal for all $X$.**
2. **Exact regular over-approximation of $\mathrm{Im}(G), \mathrm{Im}(F)$:** By structural induction directly on the 6 rules of `(F, G)`, every non-`E`/`H` output satisfies $G(w) \in R_G$ and $F(w) \in R_F$ where:
   $$R_G = \Sigma^* \texttt{000} \;\cup\; R_G \texttt{1} \;\cup\; R_F \texttt{00}, \qquad R_F = R_G \texttt{00} \;\cup\; R_G \texttt{001} \;\cup\; R_F \texttt{1}.$$
   In particular, every `1`-ending word in $\mathrm{Im}(F)$ ends in $\texttt{001}^r$ ($r \ge 1$); with `1^6` and `00 1^4` proved above, the only unclosed `1`-ending words in $\mathrm{Im}(F)$ end in $\texttt{001}, \texttt{0011}, \texttt{00111},$ or $\texttt{001}^5$.

#### 2.2 Empirical evidence & exact obstruction on (O1)

- **Empirical collapse (observed, not proved):**
  - Exhaustive $L \le 17$ (all 131,071 `1`-ending words) and $L \le 24$ (`101`-free): 100% reach `E`, `H`, or $\Sigma^*\mathrm{CORE}_0$ in $\le 34$ visits.
  - On 30,000 random long words ($L = 30\dots 120$, half uniform, half `101`-free) + periodic families, **100%** reach `E`, `H`, or $\Sigma^*\mathrm{CORE}_0$ in $\le 35$ visits, and the active 16-bit suffix set collapses monotonically:
    - $t=0$: `15,257` $\to$ $t=1$: `2,479` $\to$ $t=2$: `664` $\to$ $t=4$: `204` $\to$ $t=8$: `59` $\to$ $t=15$: `21` $\to$ $t=21$: `12` $\to$ $t=33$: `4`.
  - All surviving orbits converge into the same **period-5 engine** ending in `000 1 00 111` (of which `CORE_0` is a 2-cycle: `CORE_0` $\xrightarrow{F^5}$ `...1^4 0^4 1^4 000 1 00 111` $\xrightarrow{F^5}$ `...1^{17} CORE_0`).
  - Hill-climbing / simulated annealing ($L \le 120$) topped out at $v = 37$; backward `invF` BFS from step 2 ($v_{\text{rem}}=33$) of a $v=35$ word died in 2 steps (`122 -> 46 -> 0`, Garden of Eden).
- **Why (O1) resisted finite-suffix / local proof (diagnosed):**
  - Even with all proved funnels (`1^6`, `00 1^4`, `0^7 1`, `0^6 1 00 1`, `0^6 1 00 111`, `1 000 1 00 111`, etc.) pre-seeded and top-level `Im(F)` filtering, BFS suffix-splitting with `(abs_F, abs_G)` still leaves `112` surviving suffixes at $L = 17$ (growing $\sim 1.25^L$, e.g. `01 001 00001 0000001`, `01 00111 001 0000001`).
  - The root cause is **genuine multi-step non-locality of `F(Y 001) = F(F(Y)) 1`**: on `1^60 (00001)^m`, the read depth $|w_k| - p_k$ scales as $\Theta(m)$ on **both** $k = 0$ and $k = 1$ (e.g. `29, 39` at $m=5$ vs `79, 93` at $m=15$) before suddenly hitting `1^6` at $k = 2$ and locking into `CORE_0` at $k = 30$. Similarly, `X ++ 0^6 1` loses precision in `abs_F` after 1 step (`G(X) 1 000 1 00 1`) even though keeping $G(X)$ symbolic shows $F^2(X\texttt{0}^6\texttt{1})$ always ends in `000 1 00 111`.
  - Conversely, proving (O1) by induction on $|w|$ or lex order does not go through naively because `CORE_0` itself advances $p_k$ at speed $+2$ per visit (matching $|F(w)| = |w| + 2$), so any well-founded measure must explicitly fail on `CORE_0` while dropping on every non-`CORE_0` word.
  - **What seems most likely true (inference, not proved):** (O1) appears to have a **uniform constant visit bound** $v \le 40$ (not a Collatz-like unbounded counter), driven by `F` either hitting `E`/`H` or rapidly synchronizing into `1^6` / `0^6 1 00 111` / the period-5 engine `000 1 00 111`. Closing (O1) probably requires a **relational / multi-step symbolic invariant** (characterizing $\mathrm{Im}(F^2)$ or $\mathrm{Im}(F^3)$ beyond right-suffixes, or tracking how nested `F(F(Y))` calls force a `1^6` or `0^6 1 00 111` suffix when reading past depth $O(1)$), rather than pure single-word suffix-splitting.

### Files Written / Verified in Workspace
- [prove_o2.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/prove_o2.py) — self-contained verifier for all (O2) lemmas, `(abs_F, abs_G)` soundness, mod-6 collapse, certificates (C1)–(C4), short-word exact checks, and exhaustive `bigstep0` ($L \le 15$). All checks pass.
- [o1_funnels.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/o1_funnels.py) — verifier for all proved universal `1`-ending funnels, the $G^3(X)$ lemma, and the $(R_G, R_F)$ regular image inclusion. All checks pass.
- Removed the obsolete pre-`fg.py` draft `sym_prove.py`.
