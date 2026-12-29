**Verdict: Every valid state $e$ terminates in finitely many steps.** Below is a complete, elementary proof.

### Overview of the proof

The difficulty noted in your write-up—odd merges chaining (`2 -> 5 -> 8 -> 11`) while neutral `1`s and log `5`s proliferate—disappears once we make two exact structural reductions:

1. **Suffix Isolation (exact big-step recursion `(F, G)`):** In any split $e = P \mathbin{+\!+} [g] \mathbin{+\!+} S$ with $|P|, |S|$ odd, the suffix $S$ evolves **identically** to its standalone run until it stops; its sole effect on $P \mathbin{+\!+} [g]$ is adding $3 M(S)$ to $g$, where $M(S)$ counts left-vanish steps ($p_S = 0, S_0 = 2$). This reduces termination of all states $e$ to termination of a clean recursion $(F, G)$ on gap-1 lists $D \in \mathbb{Z}_{\ge 1}^*$.
2. **Exact quotient by trailing `{1, 5}`:** The set $\{1, 5\}^*$ is closed under $F$ with $M = 0$ (preserving the number of `5`s), and forms a congruence ideal: stripping trailing entries in $\{1, 5\}$ gives a reduced recursion $(\overline{F}, \overline{G})$ on lists $Q \in \mathcal{L}$ (whose last entry, if nonempty, is not in $\{1, 5\}$).
3. **Well-founded induction on $\nu(Q) = (s(Q), Q[0])$ (order type $\omega^2$):** Define $s(()) = -1$, and for nonempty $Q \in \mathcal{L}$ let $b(Q)$ be the first entry of $Q$ outside $\{1, 5\}$ and set
   $$s(Q) = \begin{cases} 3|Q| - 2 & b(Q) \equiv 2 \pmod 4, \\ 3|Q| - 1 & b(Q) \equiv 0 \pmod 4, \\ 3|Q| & b(Q) \text{ odd.} \end{cases}$$
   Every recursive call of $\overline{F}(Q)$ strictly decreases $\nu(Q)$, and $\overline{F}(Q)$ always drops $s$ by at least $2$ (with stronger drops for even heads and $m \ge 2, 3$), maintained by an even/odd-step parity invariant $(\mathcal{E}_k, \mathcal{O}_k)$ inside $\overline{G}$.

This also explains why the mod-4 residue of dormant values governs the dynamics and why local potentials on raw $e$ fail while the quotiented length $s(Q)$ cannot grow.

---

### §1. Suffix Isolation and reduction to $(F, G)$

Call a step of `estep` on $S$ a **left-vanish** if $p = 0$ and $S_0 = 2$ (so $S \mapsto S[1..] \mathbin{+\!+} [1]$). When a standalone run of $S$ terminates in `'C'` (all runs $= 1$, all gaps $\ge 1$), let $M(S) \in \mathbb{N}$ be its number of left-vanish steps and $S^*$ its final closed state.

**Lemma 1 (Suffix Isolation).** Let $e = P \mathbin{+\!+} [g] \mathbin{+\!+} S$ with $|P|, |S|$ odd and $g \ge 0$. Until $S$ stops standalone, `estep` on $e$ evolves $S$ identically to standalone $S$:
- Since $|P| + 1$ is even, the runs (even indices) of $S$ are runs of $e$, so while $S$ has an active slot $p_S$, the rightmost active slot of $e$ is $p = |P| + 1 + p_S$, and odd indices right of $p$ in $e$ coincide with odd indices right of $p_S$ in $S$.
- If $p_S > 0$ or $S_{p_S} > 2$: $\mathrm{estep}(P \mathbin{+\!+} [g] \mathbin{+\!+} S) = P \mathbin{+\!+} [g] \mathbin{+\!+} \mathrm{estep}(S)$.
- If $p_S = 0$ and $S_0 = 2$: in $e$, $p = |P| + 1 > 0$ and $x = 0$, so $\mathrm{estep}(P \mathbin{+\!+} [g] \mathbin{+\!+} S) = P \mathbin{+\!+} [g + 3] \mathbin{+\!+} (S[1..] \mathbin{+\!+} [1]) = P \mathbin{+\!+} [g + 3] \mathbin{+\!+} \mathrm{estep}(S)$, preserving the odd length of $S$.
- When $S$ has no active slot: if $S$ has a gap $0$, both $S$ and $e$ halt (`'H'`); if $S$ closes to $S^*$, then $e$ reaches $P \mathbin{+\!+} [g + 3 M(S)] \mathbin{+\!+} S^*$ in the same number of steps. $\square$

**Lemma 2 (Trailing `[1, 1]`).** For every valid state $e$, $\mathrm{estep}(e \mathbin{+\!+} [1, 1])$ has the same status, $p$, and left-vanish flag as $\mathrm{estep}(e)$, and equals $\mathrm{estep}(e) \mathbin{+\!+} [1, 1]$ (because the appended run is $1 < 2$, the appended gap is $1 \neq 0$, and `[1, 1] ++ [1] = [1] ++ [1, 1]`). $\square$

For $D = (d_0, \dots, d_{m-1}) \in \mathbb{Z}_{\ge 1}^*$, define the gap-1 state and closed state:
$$\mathrm{state}(()) = [1], \quad \mathrm{state}(D) = [d_0, 1, d_1, 1, \dots, 1, d_{m-1}],$$
$$\mathrm{closed}(()) = [1], \quad \mathrm{closed}(D) = [1, d_0, 1, d_1, 1, \dots, d_{m-1}, 1].$$
Every entry of $\mathrm{state}(D)$ is $\ge 1$, and `estep` never creates a `0`, so $\mathrm{state}(D)$ can never halt (`'H'`). Write $\mathrm{trim}_1(D)$ for $D$ with trailing `1`s removed. By Lemmas 1–2:
- $\mathrm{state}(a :: D) = [a, 1] \mathbin{+\!+} \mathrm{state}(D)$ (modulo trailing `[1, 1]` when $D = ()$).
- $[g] \mathbin{+\!+} \mathrm{closed}(D) \mathbin{+\!+} [1] = \mathrm{state}(g :: D) \mathbin{+\!+} [1, 1]$.
- From $[r, g] \mathbin{+\!+} \mathrm{closed}(D)$ with $r, g \ge 1$:
  - $r = 1$: already closed, $M = 0$, gaps $\mathrm{trim}_1(g :: D)$.
  - $r = 2$: left-vanish ($+1$ to $M$) to $[g] \mathbin{+\!+} \mathrm{closed}(D) \mathbin{+\!+} [1] \equiv \mathrm{state}(g :: D)$.
  - $r \ge 3$: steps to $[r - 2, 2] \mathbin{+\!+} \mathrm{state}(g :: D) \mathbin{+\!+} [1, 1]$; by Lemma 1, if $\mathrm{state}(g :: D)$ closes with $(m, D')$, we reach $[r - 2, 2 + 3m] \mathbin{+\!+} \mathrm{closed}(D')$.

Hence the partial function $F(D) = (M(\mathrm{state}(D)),\, \mathrm{trim}_1(\text{gaps of }\mathrm{state}(D)^*))$ satisfies the exact recursion (where $G(r, g, D)$ evaluates $[r, g] \mathbin{+\!+} \mathrm{closed}(D)$):
$$\begin{aligned}
F(()) &= (0, ()), \\
F(a :: D) &= G(a,\; 1 + 3m,\; D') \quad \text{where } (m, D') = F(D), \\
G(1, g, D) &= (0,\; \mathrm{trim}_1(g :: D)), \\
G(2, g, D) &= (1 + m,\; D') \quad \text{where } (m, D') = F(g :: D), \\
G(r, g, D) &= G(r - 2,\; 2 + 3m,\; D') \quad \text{where } (m, D') = F(g :: D) \quad (r \ge 3).
\end{aligned}$$
Every recursive call of $F, G$ corresponds to a disjoint finite segment of steps of `estep`, so `estep` terminates on $\mathrm{state}(D)$ iff $F(D)$ terminates.

**Proposition 1.** If $F(D)$ terminates for every $D \in \mathbb{Z}_{\ge 1}^*$, then `estep` terminates from every valid state $e$.

*Proof.* By induction on $|e|$ (odd). For $|e| = 1$, $e = [r] = \mathrm{state}([r])$. For $|e| \ge 3$, write $e = [r, g] \mathbin{+\!+} T$ with $|T| = |e| - 2$. By Lemma 1 and IH on $T$, either $T$ halts (so $e$ halts) or $e$ reaches $[r, g'] \mathbin{+\!+} \mathrm{closed}(D)$ with $g' = g + 3 M(T)$. If $g' = 0$ it halts; if $r = 1$ it closes; if $r = 2$ it steps to $\mathrm{state}(g' :: D) \mathbin{+\!+} [1, 1]$ (terminates by hypothesis); if $r \ge 3$ it steps to $[r - 2, 2] \mathbin{+\!+} \mathrm{state}(g' :: D) \mathbin{+\!+} [1, 1]$, where $\mathrm{state}(g' :: D)$ terminates by hypothesis, reducing $r$ by $2$ at each round until $r \in \{1, 2\}$. $\square$

---

### §2. The $\{1, 5\}$ congruence ideal and reduced recursion $(\overline{F}, \overline{G})$

Let $c_5(T)$ denote the number of entries equal to `5` in $T \in \{1, 5\}^*$.

**Lemma 3 ($\{1, 5\}$-ideal).** For every $T \in \{1, 5\}^*$, $F(T)$ terminates with $(0, T')$ where $T' \in \{1, 5\}^*$ and $c_5(T') = c_5(T)$.

*Proof.* By induction on $(c_5(T), |T|)$ lexicographically.
- $T = ()$: $F(()) = (0, ())$.
- $T = 1 :: U$: $c_5(U) = c_5(T)$ and $|U| < |T|$. By IH, $F(U) = (0, U')$ with $U' \in \{1, 5\}^*$, $c_5(U') = c_5(U)$. Then $F(1 :: U) = G(1, 1, U') = (0, \mathrm{trim}_1(1 :: U'))$, still in $\{1, 5\}^*$ with the same $c_5$.
- $T = 5 :: U$: $c_5(U) = c_5(T) - 1 < c_5(T)$. By outer IH:
  1. $F(U) = (0, U_0)$, with $U_0 \in \{1, 5\}^*$ and $c_5(U_0) = c_5(U)$.
  2. $G(5, 1, U_0)$ calls $F(1 :: U_0)$; since $c_5(1 :: U_0) = c_5(U) < c_5(T)$, outer IH gives $F(1 :: U_0) = (0, U_1)$ with $c_5(U_1) = c_5(U)$.
  3. Next $G(3, 2, U_1)$ calls $F(2 :: U_1)$. Evaluating $F(2 :: U_1)$: by outer IH $F(U_1) = (0, U_2)$, and then $G(2, 1, U_2)$ calls $F(1 :: U_2) = (0, U_3)$ (since $c_5(1 :: U_2) = c_5(U) < c_5(T)$), giving $F(2 :: U_1) = (1, U_3)$ with $U_3 \in \{1, 5\}^*$ and $c_5(U_3) = c_5(U)$.
  4. Finally $G(1, 2 + 3 \cdot 1, U_3) = G(1, 5, U_3) = (0, 5 :: U_3)$, with $5 :: U_3 \in \{1, 5\}^*$ and $c_5(5 :: U_3) = 1 + c_5(U) = c_5(T)$. $\square$

Let $\mathcal{L} = \{ Q \in \mathbb{Z}_{\ge 1}^* : Q = () \text{ or } Q[-1] \notin \{1, 5\} \}$, and let $\mathrm{trim}_{15}(D) \in \mathcal{L}$ remove all trailing entries in $\{1, 5\}$. Define the reduced recursion on $\mathcal{L}$:
$$\begin{aligned}
\overline{F}(()) &= (0, ()), \\
\overline{F}(a :: P) &= \overline{G}(a,\; 1 + 3m,\; P') \quad \text{where } (m, P') = \overline{F}(P), \\
\overline{G}(1, g, P) &= (0,\; \mathrm{trim}_{15}(g :: P)), \\
\overline{G}(2, g, P) &= (1 + m,\; P') \quad \text{where } (m, P') = \overline{F}(\mathrm{trim}_{15}(g :: P)), \\
\overline{G}(r, g, P) &= \overline{G}(r - 2,\; 2 + 3m,\; P') \quad \text{where } (m, P') = \overline{F}(\mathrm{trim}_{15}(g :: P)) \quad (r \ge 3).
\end{aligned}$$

**Lemma 4 (Congruence).** For every $P \in \mathcal{L}$ and $T \in \{1, 5\}^*$, if $\overline{F}(P)$ terminates with $(m, P')$, then $F(P \mathbin{+\!+} T)$ terminates with $(m, P' \mathbin{+\!+} T')$ for some $T' \in \{1, 5\}^*$ (and analogously for $\overline{G}(r, g, P)$ vs $G(r, g, P \mathbin{+\!+} T)$).

*Proof.* Immediate structural induction on the terminating call tree of $\overline{F}(P)$ and $\overline{G}(r, g, P)$: the base case $P = ()$ is Lemma 3; at $\overline{G}(1, g, P)$ and at the argument $g :: P \mathbin{+\!+} T = \mathrm{trim}_{15}(g :: P) \mathbin{+\!+} T_1$ (where $T_1 = g :: T \in \{1, 5\}^*$ if $P = ()$ and $g \in \{1, 5\}$, else $T_1 = T$), trailing $\{1, 5\}$ entries stay in $\{1, 5\}^*$ and $m$ is unchanged at every step. $\square$

Thus termination of $\overline{F}(Q)$ for all $Q \in \mathcal{L}$ implies termination of $F(D)$ for all $D \in \mathbb{Z}_{\ge 1}^*$, hence termination of `estep` for all $e$.

---

### §3. Well-founded induction proving termination of $\overline{F}$

For $Q \in \mathcal{L}$, define $s(Q) \in \{-1, 1, 2, 3, \dots\}$ as in the overview: $s(()) = -1$, and for $Q \neq ()$, letting $b(Q)$ be the first entry of $Q$ not in $\{1, 5\}$,
$$s(Q) = \begin{cases} 3|Q| - 2 & b(Q) \equiv 2 \pmod 4, \\ 3|Q| - 1 & b(Q) \equiv 0 \pmod 4, \\ 3|Q| & b(Q) \text{ odd.} \end{cases}$$
Note that for **all** $Q \in \mathcal{L}$ (including $Q = ()$), $|Q| = \lfloor (s(Q) + 2)/3 \rfloor$. This yields the exact **Prepend Bounds** for $R = \mathrm{trim}_{15}(g :: D)$ ($D \in \mathcal{L}, g \ge 1$):
1. $g \in \{1, 5\}$: $s(R) = -1$ if $D = ()$, and $s(R) = s(D) + 3$ if $D \neq ()$. (Always $s(R) \le s(D) + 3$.)
2. $g \equiv 2 \pmod 4$: $s(R) = 3|D| + 1$.
3. $g \equiv 0 \pmod 4$: $s(R) = 3|D| + 2$.
4. $g \notin \{1, 5\}$ odd: $s(R) = 3|D| + 3$.
(In particular, for any $g \ge 1$, $s(R) \le 3|D| + 3$; and if $g$ is even, $s(R) \le 3|D| + 2$.)

Order $\mathcal{L}$ by the well-founded lexicographic measure
$$\nu(()) = (-1, 0), \qquad \nu(Q) = (s(Q),\; Q[0]) \quad (Q \neq ()).$$

**Theorem.** For every $Q \in \mathcal{L}$, the following property $\mathrm{IH}(Q)$ holds:
1. $\overline{F}(Q)$ terminates with output $(m, Q') \in \mathbb{N} \times \mathcal{L}$.
2. If $Q \neq ()$, letting $k = |Q| \ge 1$ and $S = s(Q)$:
   - **(a) Odd head ($Q[0]$ odd):** $m = 0$ and $s(Q') \le S - 2$.
   - **(b) Even head ($Q[0]$ even):** $m \ge 1$ and $s(Q') \le 3k - 4$ (i.e., $s(Q') \le S - 2$ when $Q[0] \equiv 2 \pmod 4$, and $s(Q') \le S - 3$ when $Q[0] \equiv 0 \pmod 4$). Moreover, if $m \ge 3$, or if $Q[0] \equiv 2 \pmod 4$ and $m \ge 2$, then $s(Q') \le 3k - 7$.

*Proof.* By well-founded induction on $\nu(Q)$.

**Base case $Q = ()$:** $\overline{F}(()) = (0, ())$.

**Base case $|Q| = 1$ ($Q = [a]$, $a \notin \{1, 5\}$):** Here $P = ()$, $\overline{F}(()) = (0, ())$, $g_0 = 1$, $R_0 = ()$. Trace $\overline{G}(a, 1, ())$:
- $a = 2$: calls $R_0 = ()$ ($\nu(()) < \nu([2])$), returns $(1, ())$; $s(()) = -1 \le 3(1) - 4$.
- $a = 3$: calls $R_0 = ()$, returns $\overline{G}(1, 2, ()) = (0, [2])$; $s([2]) = 1 \le 3 - 2$.
- $a = 4$: calls $R_0 = ()$ then $R_1 = [2]$ ($\nu([2]) = (1, 2) < (2, 4) = \nu([4])$), returns $(2, ())$; $s(()) = -1 \le -1$.
- $a \ge 6$: $R_i$ alternates $R_i = ()$ ($i$ even, returning $(0, ())$, next $g = 2$) and $R_i = [2]$ ($i$ odd, returning $(1, ())$, next $g = 5$, trimmed back to $()$); every call has $\nu < \nu([a])$ since $s([a]) \ge 1$ and $2 < 6 \le a$. The result is $(0, ())$ for $a \equiv 1 \pmod 4$, $(1, ())$ for $a \equiv 2 \pmod 4$, $(0, [2])$ for $a \equiv 3 \pmod 4$, and $(2, ())$ for $a \equiv 0 \pmod 4$, all satisfying (a)–(b).

**Inductive step $k = |Q| \ge 2$:** Write $Q = a :: P$ with $|P| = k - 1 \ge 1$ and $S = s(Q) \in \{3k - 2, 3k - 1, 3k\}$. Since $s(P) \le 3(k - 1) = 3k - 3 < 3k - 2 \le S$, we have $\nu(P) < \nu(Q)$, so $\mathrm{IH}(P)$ applies to $(m_0, P_0) = \overline{F}(P)$. Let $g_0 = 1 + 3 m_0$ and $R_0 = \mathrm{trim}_{15}(g_0 :: P_0)$.

First, **handle $a = 1$** (no calls inside $\overline{G}(1, g_0, P_0) = (0, R_0)$):
- Since $a = 1$, $s(P) = S - 3$.
- If $m_0 = 0$: $g_0 = 1$, $s(P_0) \le s(P) - 2 = S - 5$, so $s(R_0) \le (S - 5) + 3 = S - 2$.
- If $m_0 \ge 1$: by $\mathrm{IH}(P)$(a), $P[0]$ is even, so $S \in \{3k - 2, 3k - 1\}$.
  - If $S = 3k - 1$ ($P[0] \equiv 0 \pmod 4$): $\mathrm{IH}(P)$(b) gives $s(P_0) \le 3(k - 1) - 4 = 3k - 7 \implies |P_0| \le k - 2 \implies s(R_0) \le 3(k - 2) + 3 = 3k - 3 = S - 2$.
  - If $S = 3k - 2$ ($P[0] \equiv 2 \pmod 4$): if $m_0 = 1$, then $g_0 = 4 \equiv 0 \pmod 4$ and $|P_0| \le k - 2$, so $s(R_0) = 3|P_0| + 2 \le 3k - 4 = S - 2$; if $m_0 \ge 2$, $\mathrm{IH}(P)$(b) gives $s(P_0) \le 3(k - 1) - 7 = 3k - 10 \implies |P_0| \le k - 3 \implies s(R_0) \le 3(k - 3) + 3 = 3k - 6 < S - 2$.
Thus $m = 0$ and $s(R_0) \le S - 2$, proving $\mathrm{IH}(Q)$ for $a = 1$.

Now assume **$a \ge 2$**. Let $R_0, R_1, \dots$ be the sequence $R_i = \mathrm{trim}_{15}(g_i :: D_i)$ generated by $\overline{G}(a, g_0, P_0)$, where $(m_i, D_{i+1}) = \overline{F}(R_i)$ and $g_{i+1} = 2 + 3 m_i$.

**Sub-lemma (2-head bound).** Suppose $R = 2 :: D \in \mathcal{L}$ has $s(R) = 3k - 2$, $s(D) \le 3k - 4$, and $\nu(R) < \nu(Q)$ (so $\mathrm{IH}$ holds for all lists with $\nu < \nu(Q)$). Let $(m, D') = \overline{F}(R)$. Then $s(\mathrm{trim}_{15}(5 :: D')) \le 3k - 2$.

*Proof.* Unroll $\overline{F}(2 :: D)$: let $(m_a, D_a) = \overline{F}(D)$, $g_a = 1 + 3 m_a$, $R_a = \mathrm{trim}_{15}(g_a :: D_a)$, and $(m_b, D') = \overline{F}(R_a)$. Since $|D| = k - 1 \ge 1$, $s(D) \le 3k - 4 < s(R)$.
- If $m_a = 0$: $s(D_a) \le s(D) - 2 \le 3k - 6$ and $g_a = 1$, so $s(R_a) \le (3k - 6) + 3 = 3k - 3$.
- If $m_a \ge 1$: $D[0]$ is even, so $\mathrm{IH}(D)$(b) gives $s(D_a) \le 3(k - 1) - 4 = 3k - 7 \implies |D_a| \le k - 2 \implies s(R_a) \le 3(k - 2) + 3 = 3k - 3$.
In either case $s(R_a) \le 3k - 3 < S$. If $R_a = ()$, then $D' = ()$ and $s(\mathrm{trim}_{15}(5 :: ())) = -1 \le 3k - 2$; otherwise $\mathrm{IH}(R_a)$ gives $s(D') \le s(R_a) - 2 \le 3k - 5$, so $s(\mathrm{trim}_{15}(5 :: D')) \le (3k - 5) + 3 = 3k - 2$. $\square$

Define the **even/odd step invariants** for $R \in \mathcal{L}$ (recall $k \ge 2$):
$$\begin{aligned}
\mathcal{E}_k(R) &\iff s(R) \le 3k - 2, \text{ and if } R \neq () \text{ with } R[0] \text{ even then } s(R) \le 3k - 4, \\
\mathcal{O}_k(R) &\iff s(R) \le 3k - 4, \text{ or } \bigl(s(R) = 3k - 2,\; R[0] = 2,\; s(R[1:]) \le 3k - 4\bigr).
\end{aligned}$$
Notice that in $\mathcal{E}_k(R)$, if $s(R) = 3k - 2$ then $R[0]$ is odd, and since $s(R) \equiv 1 \pmod 3$, $b(R) \equiv 2 \pmod 4$ is even, which forces $R[0] \in \{1, 5\}$.

**Claim (Invariant preservation).**
1. **Base ($i = 0$):** $\mathcal{E}_k(R_0)$ holds; moreover, if $s(R_0) = 3k - 2$ then $R_0[0] = 1$.
2. **Even $\to$ Odd:** If $\mathcal{E}_k(R_i)$ holds and $\nu(R_i) < \nu(Q)$, then $\mathcal{O}_k(R_{i+1})$ holds.
3. **Odd $\to$ Even:** If $\mathcal{O}_k(R_i)$ holds and $\nu(R_i) < \nu(Q)$, then $\mathcal{E}_k(R_{i+1})$ holds.

*Proof of Claim.*
1. For $R_0 = \mathrm{trim}_{15}((1 + 3 m_0) :: P_0)$:
   - If $m_0 = 0$: $g_0 = 1$, $s(P_0) \le s(P) - 2 \le 3k - 5$, so $s(R_0) \le 3k - 2$, and if $R_0 \neq ()$ then $R_0[0] = 1$ (odd).
   - If $m_0 \ge 1$: $P[0]$ is even, so $\mathrm{IH}(P)$(b) gives $s(P_0) \le 3(k - 1) - 4 = 3k - 7 \implies |P_0| \le k - 2$. Thus $s(R_0) \le 3(k - 2) + 2 = 3k - 4$ if $g_0$ is even, and $s(R_0) \le 3(k - 2) + 3 = 3k - 3$ if $g_0$ is odd.
   In both cases $\mathcal{E}_k(R_0)$ holds, and $s(R_0) = 3k - 2$ requires $m_0 = 0$, hence $R_0[0] = 1$.

2. Assume $\mathcal{E}_k(R_i)$ and $\nu(R_i) < \nu(Q)$, so $\mathrm{IH}(R_i)$ applies to $(m_i, D_{i+1}) = \overline{F}(R_i)$:
   - $m_i = 0$ ($g_{i+1} = 2$): If $R_i = ()$, then $R_{i+1} = [2]$ has $s([2]) = 1 \le 3k - 4$ (as $k \ge 2$). If $R_i \neq ()$, then $s(D_{i+1}) \le s(R_i) - 2 \le 3k - 4$, so $|D_{i+1}| \le k - 1$ and $s(R_{i+1}) = 3|D_{i+1}| + 1$: either $|D_{i+1}| \le k - 2$ (giving $s(R_{i+1}) \le 3k - 5 < 3k - 4$) or $|D_{i+1}| = k - 1$ (giving $s(R_{i+1}) = 3k - 2$ with $R_{i+1} = 2 :: D_{i+1}$ and $s(D_{i+1}) \le 3k - 4$). Thus $\mathcal{O}_k(R_{i+1})$.
   - $m_i \ge 1$: Then $R_i[0]$ is even, so $\mathcal{E}_k(R_i)$ gives $s(R_i) \le 3k - 4$, hence $|R_i| \le k - 1$.
     - If $m_i = 1$ ($g_{i+1} = 5$): $\mathrm{IH}(R_i)$(b) gives $s(D_{i+1}) \le 3(k - 1) - 4 = 3k - 7$, so $s(R_{i+1}) \le (3k - 7) + 3 = 3k - 4$.
     - If $m_i = 2$ ($g_{i+1} = 8 \equiv 0 \pmod 4$): $s(D_{i+1}) \le 3k - 7 \implies |D_{i+1}| \le k - 2 \implies s(R_{i+1}) = 3|D_{i+1}| + 2 \le 3k - 4$.
     - If $m_i \ge 3$: $\mathrm{IH}(R_i)$(b) gives $s(D_{i+1}) \le 3(k - 1) - 7 = 3k - 10 \implies |D_{i+1}| \le k - 3 \implies s(R_{i+1}) \le 3(k - 3) + 3 = 3k - 6 < 3k - 4$.
     Thus $\mathcal{O}_k(R_{i+1})$.

3. Assume $\mathcal{O}_k(R_i)$ and $\nu(R_i) < \nu(Q)$, so $\mathrm{IH}(R_i)$ applies:
   - $m_i = 0$ ($g_{i+1} = 2$): By $\mathrm{IH}(R_i)$(b), $R_i[0]$ cannot be even, so $\mathcal{O}_k(R_i)$ forces $s(R_i) \le 3k - 4$. If $R_i = ()$, then $s(R_{i+1}) = s([2]) = 1 \le 3k - 4$ (as $k \ge 2$). If $R_i \neq ()$, then $s(D_{i+1}) \le 3k - 6 \implies |D_{i+1}| \le k - 2 \implies s(R_{i+1}) = 3|D_{i+1}| + 1 \le 3k - 5 < 3k - 4$. Thus $\mathcal{E}_k(R_{i+1})$.
   - $m_i = 1$ ($g_{i+1} = 5$): If $s(R_i) \le 3k - 4$, then $|R_i| \le k - 1$ and $R_i[0]$ is even, so $s(D_{i+1}) \le 3k - 7 \implies s(R_{i+1}) \le 3k - 4$. If $s(R_i) = 3k - 2$, then $R_i = 2 :: D_i$ with $s(D_i) \le 3k - 4$; the Sub-lemma gives $s(R_{i+1}) \le 3k - 2$, and if $R_{i+1} \neq ()$ then $R_{i+1}[0] = 5$ (odd). Thus $\mathcal{E}_k(R_{i+1})$.
   - $m_i = 2$ ($g_{i+1} = 8 \equiv 0 \pmod 4$): If $s(R_i) \le 3k - 4$ then $|R_i| \le k - 1$, so $\mathrm{IH}(R_i)$(b) gives $s(D_{i+1}) \le 3k - 7$; if $s(R_i) = 3k - 2$ then $R_i[0] = 2 \equiv 2 \pmod 4$ and $m_i \ge 2$, so $\mathrm{IH}(R_i)$(b) again gives $s(D_{i+1}) \le 3k - 7$. In both cases $|D_{i+1}| \le k - 2$, so $s(R_{i+1}) = 3|D_{i+1}| + 2 \le 3k - 4$. Thus $\mathcal{E}_k(R_{i+1})$.
   - $m_i \ge 3$: Since $|R_i| \le k$ and $R_i[0]$ is even, $\mathrm{IH}(R_i)$(b) gives $s(D_{i+1}) \le 3k - 7 \implies |D_{i+1}| \le k - 2$. Hence $s(R_{i+1}) \le 3(k - 2) + 2 = 3k - 4$ if $g_{i+1}$ is even, and $s(R_{i+1}) \le 3(k - 2) + 3 = 3k - 3$ if $g_{i+1}$ is odd. Thus $\mathcal{E}_k(R_{i+1})$. $\square$

Now verify **$\nu(R_i) < \nu(Q)$ for every call $R_i$** and the **postconditions of $\mathrm{IH}(Q)$** in each case for $a \ge 2$:

- **Case 1: $a$ is odd, $S = 3k$.**
  By the Claim, every $R_i$ has $s(R_i) \le 3k - 2 < 3k = S$, so $\nu(R_i) < \nu(Q)$ at every call. Since $a$ is odd, $\overline{G}$ terminates at $(0, R_t)$ with $s(R_t) \le 3k - 2 = S - 2$.

- **Case 2: $a = 5$ and $S = 3k - 1$** (so $s(P) = 3k - 4$).
  Here $\overline{G}(5, g_0, P_0)$ makes two calls $R_0, R_1$ and returns $(0, R_2)$. By the Claim, $s(R_0), s(R_1) \le 3k - 2 < 3k - 1 = S$, so both calls have $\nu < \nu(Q)$. It remains to show $s(R_2) \le S - 2 = 3k - 3$.
  - First, the same calculation as for $a = 1$ with $S = 3k - 1$ shows **$s(R_0) \le 3k - 3$**.
  - If $s(R_1) \le 3k - 4$, then $|R_1| \le k - 1$:
    - if $m_1' = 0$: either $R_1 = ()$ (so $s(R_2) = s([2]) = 1 \le 3k - 3$) or $s(D_2) \le 3k - 6 \implies |D_2| \le k - 2 \implies s(R_2) = 3|D_2| + 1 \le 3k - 5 < 3k - 3$;
    - if $m_1' \ge 1$: $R_1[0]$ is even, so $\mathrm{IH}(R_1)$(b) gives $s(D_2) \le 3k - 7 \implies |D_2| \le k - 2 \implies s(R_2) \le 3(k - 2) + 3 = 3k - 3$.
  - If $s(R_1) > 3k - 4$, then by $\mathcal{O}_k(R_1)$ we have $s(R_1) = 3k - 2$ and $R_1 = 2 :: D_1$. Since $s(R_0) \le 3k - 3$: if $m_0' \ge 1$ then $R_0[0]$ is even so $s(R_0) \le 3k - 4$ and Case 2 of the Claim gives $s(R_1) \le 3k - 4$, contradiction; also $R_0 \neq ()$ (else $s(R_1) = 1 \le 3k - 4$). Thus $m_0' = 0$ and $\mathrm{IH}(R_0)$ gives **$s(D_1) \le s(R_0) - 2 \le 3k - 5$**. Now for $(m_1', D_2) = \overline{F}(2 :: D_1)$:
    - if $m_1' \ge 2$: $\mathrm{IH}(R_1)$(b) ($R_1[0] = 2 \equiv 2 \pmod 4$) gives $s(D_2) \le 3k - 7 \implies |D_2| \le k - 2 \implies s(R_2) \le 3k - 3$;
    - if $m_1' = 1$ ($g_2 = 5$): unroll $\overline{F}(2 :: D_1)$ as $(m_a, D_a) = \overline{F}(D_1)$, $R_a = \mathrm{trim}_{15}((1 + 3 m_a) :: D_a)$, $(m_b, D_2) = \overline{F}(R_a)$ with $m_b = 0$. If $m_a = 0$, $s(D_a) \le s(D_1) - 2 \le 3k - 7$ and $g_a = 1 \implies s(R_a) \le 3k - 4$. If $m_a \ge 1$, then $D_1[0]$ is even, and since $|D_1| = k - 1$ and $s(D_1) \le 3k - 5$ we have $D_1[0] \equiv 2 \pmod 4$; $m_a = 1$ is impossible (it gives $g_a = 4$ even, forcing $m_b \ge 1$, contradicting $m_1' = 1$), so $m_a \ge 2$, and $\mathrm{IH}(D_1)$(b) gives $s(D_a) \le 3(k - 1) - 7 = 3k - 10 \implies |D_a| \le k - 3 \implies s(R_a) \le 3k - 6 < 3k - 4$. Thus $s(R_a) \le 3k - 4$ in all cases; if $R_a = ()$ then $R_2 = ()$, else $s(D_2) \le 3k - 6$ and $s(R_2) \le (3k - 6) + 3 = 3k - 3$.

- **Case 3: $a = 5$ and $S = 3k - 2$** (so $s(P) = 3k - 5$).
  The same calculation as for $a = 1$ with $S = 3k - 2$ gives $s(R_0) \le 3k - 4 < S$. Whenever any $R$ has $s(R) \le 3k - 4$ (so $|R| \le k - 1$):
  - if $m = 0$: either $R = ()$ (next is $[2]$ with $s = 1 \le 3k - 5$) or $s(D') \le 3k - 6 \implies |D'| \le k - 2 \implies s(R') = 3|D'| + 1 \le 3k - 5$;
  - if $m = 1$: $R[0]$ is even, so $s(D') \le 3k - 7 \implies s(R') \le (3k - 7) + 3 = 3k - 4$;
  - if $m = 2$: $s(D') \le 3k - 7 \implies |D'| \le k - 2 \implies s(R') = 3|D'| + 2 \le 3k - 4$;
  - if $m \ge 3$: $s(D') \le 3(k - 1) - 7 = 3k - 10 \implies |D'| \le k - 3 \implies s(R') \le 3k - 6$.
  Applying this twice gives $s(R_0) \le 3k - 4 < S$, $s(R_1) \le 3k - 4 < S$, and $s(R_2) \le 3k - 4 = S - 2$.

- **Case 4: $a = 2t \ge 2$ is even.**
  The calls in $\overline{G}(a, g_0, P_0)$ are $R_0, \dots, R_{t-1}$, and the output is $(m, Q') = (1 + m_{t-1}, D_t)$ where $(m_{t-1}, D_t) = \overline{F}(R_{t-1})$.
  - **Strict decrease $\nu(R_i) < \nu(Q)$:** By the Claim, $s(R_i) \le 3k - 2$.
    - If $a \equiv 0 \pmod 4$: $S = 3k - 1 > 3k - 2 \ge s(R_i)$, so $\nu(R_i) < \nu(Q)$.
    - If $a \equiv 2 \pmod 4$: $S = 3k - 2 \ge s(R_i)$. Whenever $s(R_i) = 3k - 2$, $\mathcal{E}_k / \mathcal{O}_k$ forces $R_i[0] \in \{1, 2, 5\}$. For $a \ge 6$, $R_i[0] \le 5 < 6 \le a$, so $\nu(R_i) < \nu(Q)$. For $a = 2$, $t = 1$ so only $i = 0$ is called, and by part 1 of the Claim, $s(R_0) = 3k - 2$ implies $R_0[0] = 1 < 2 = a$, so $\nu(R_0) < \nu(Q)$.
  - **Postconditions:** Clearly $m = 1 + m_{t-1} \ge 1$. Since $s(R_{t-1}) \le 3k - 2$, either $R_{t-1} = ()$ (so $s(Q') = -1 \le 3k - 4$) or $\mathrm{IH}(R_{t-1})$ gives $s(Q') \le s(R_{t-1}) - 2 \le 3k - 4$.
    - If $a \equiv 2 \pmod 4$ and $m \ge 2$ (i.e., $m_{t-1} \ge 1$): then $t = a/2$ is odd, so **$t - 1$ is even**, hence $\mathcal{E}_k(R_{t-1})$ holds. Since $m_{t-1} \ge 1$, $R_{t-1}[0]$ is even, so $\mathcal{E}_k(R_{t-1})$ forces $s(R_{t-1}) \le 3k - 4$, hence $|R_{t-1}| \le k - 1$, and $\mathrm{IH}(R_{t-1})$(b) gives $s(Q') \le 3(k - 1) - 4 = 3k - 7$.
    - If $a \equiv 0 \pmod 4$ and $m \ge 3$ (i.e., $m_{t-1} \ge 2$): then $t = a/2$ is even, so **$t - 1$ is odd**, hence $\mathcal{O}_k(R_{t-1})$ holds. Since $m_{t-1} \ge 2$, $R_{t-1}[0]$ is even, so by $\mathcal{O}_k(R_{t-1})$ either $s(R_{t-1}) \le 3k - 4$ (so $|R_{t-1}| \le k - 1$ and $\mathrm{IH}(R_{t-1})$(b) gives $s(Q') \le 3k - 7$) or $s(R_{t-1}) = 3k - 2$ with $R_{t-1}[0] = 2 \equiv 2 \pmod 4$ (and since $m_{t-1} \ge 2$, $\mathrm{IH}(R_{t-1})$(b) again gives $s(Q') \le 3k - 7$).

This completes the induction and proves termination of `estep` from every valid state $e$. $\blacksquare$

---

### §4. Notes for formalization / step-by-step measure

- **For Lean / formalization:** Proving termination directly in the structure above (Suffix Isolation $\to$ $\{1, 5\}$-ideal $\to$ Congruence $\to$ well-founded recursion of $\overline{F}$ on $\nu(Q) = (s(Q), Q[0])$) is likely much shorter than constructing a raw step-by-step potential on $e$, because it avoids tracking the exponential proliferation of neutral `1`s and log `5`s.
- **If you want a step-by-step well-founded measure:** Because every `estep` transition advances through the finite call tree of the big-step evaluator (Proposition 1 + Lemma 4 + Theorem), the execution stack of active frames—ordered lexicographically by frame measures $(\text{outer } |e|, r)$ and $(\nu(Q), r)$ and $(c_5(T), |T|)$—strictly decreases at every single `estep` transition (bounding the proof-theoretic ordinal well below $\omega^3$).

---

### Verification summary (what was checked by hand vs. by code)

- **Checked by hand:** Every lemma, base case, Prepend Bound, even/odd invariant transition ($\mathcal{E}_k \leftrightarrow \mathcal{O}_k$), 2-head sub-lemma, and postcondition in §§1–3 above.
- **Verified by running Python code:**
  - Confirmed `F` agrees identically with raw `estep` on 100 random gap-1 states (len $\le 3$, values $\le 4$), and confirmed the general evaluator built on `F̄` (Proposition 1 + Lemma 4) agrees identically with raw `estep` on 438 random general states (including 0-gaps, halts `'H'`, and closures `'C'`).
  - Instrumented `F̄` to assert every single claim in §3 ($\nu(P) < \nu(Q)$, $\nu(R_i) < \nu(Q)$, $\mathcal{E}_k(R_i)$ at even $i$, $\mathcal{O}_k(R_i)$ at odd $i$, all postconditions of $\mathrm{IH}(Q)$(a)–(b), and the 2-head sub-lemma) and ran it with **0 failures** across:
    - an **exhaustive** check of all $Q \in \mathcal{L}$ of length $1 \le k \le 4$ with entries in $\{1, \dots, 8\}$ (301,212 recursive calls);
    - **30,000** random stress-test lists $Q \in \mathcal{L}$ of length $\le 10$ with entries up to $25$ biased heavily toward $\{1, 2, 4, 5\}$ (9,696,004 total recursive calls).
- **Nothing in the proof is a guess or relies on unproved conjectures.**
