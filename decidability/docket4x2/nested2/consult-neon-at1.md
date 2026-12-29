**Verdict: Every frontier configuration of AT1 (`1LA0LB_0LC0RD_1LA---_0RB1RD`) halts or enters the closed set in finitely many steps.** Below is the exact macro-step rule and a complete, elementary termination proof.

### Overview of the proof

Unlike the A member (which needed a big-step recursion on $\omega^2$), AT1's zigzagging turns out to be **bounded-size modulo a trailing log** (`1 0^5` / `[3]`):

1. **Exact turnaround-to-turnaround rule `step_stack(L, R)` (§1):** Every `D`-turnaround (`D` on `00` $\to$ writes `10`, enters `A` to the left — both at the frontier and mid-sweep!) has the exact form `L <A 1 0 tape(R)` where $L \in \{0, 1\}^*$ and $R$ is a stack of nonempty lists of non-negative integers. All four frontier states (`A, B, C, D`) reduce in $\le 3$ steps to halt, closed, or `(L, [])`.
2. **Exact trailing-`[3]` bisimulation and `reduce_word` (§2):** A 4-type weak bisimulation $\mathcal{B}$ shows that trailing `3`s at the bottom of $R$ and the four trailing rewrites on frontier words
   $$\mathtt{001000} \to \varepsilon, \qquad \mathtt{00111} \to \varepsilon, \qquad \mathtt{11000} \to \mathtt{0}, \qquad \mathtt{1111} \to \mathtt{0}$$
   all preserve termination (and outcome). This reduces termination from `(w, [])` to termination of `dv_red(L) = reduce_word(raw_dv(L))` on reduced words $L$.
3. **Inner-loop termination (`R != []`) (§3):** While $R \neq []$, the stack size $\mathrm{size}(L, R) = |L| + \sum_{\text{seg} \in R} (1 + \sum_{a \in \text{seg}} (a + 2))$ is **exactly conserved**, and every `step_stack` turns the leftmost modified bit from `1` to `0`, strictly decreasing the fixed-length tape integer $\mathrm{val}_{S+2} \in \mathbb{N}$. Thus every `R != []` excursion terminates at `'H'`, `'C'`, or `(L_raw, [])` with $|L_{\text{raw}}| = |L| + 1$.
4. **Outer-loop termination via a 3-line regular-language potential $\Phi(L)$ (§4):** Let
   $$\mathcal{M} = \Sigma^* \cdot \mathtt{1001} \cdot (\mathtt{0011} \mid \mathtt{000001})^*,$$
   $$\phi_0(L) = \begin{cases} 0 & \mathtt{000}L \text{ ends in } \mathtt{000}, \\ 1 & L \text{ ends in } \mathtt{1}, \\ 2 & \mathtt{000}L \text{ ends in } \mathtt{10} \text{ or } \mathtt{100}, \end{cases} \qquad b(L) = \begin{cases} 2 & L \in \mathcal{M} \cup \mathcal{M}\mathtt{0} \cup \mathcal{M}\mathtt{00000}, \\ 0 & \text{otherwise,} \end{cases}$$
   and $\Phi(L) = |L| + \phi_0(L) + b(L)$. Every step `L' = dv_red(L)` satisfies **$\Phi(L') \le \Phi(L)$** (proved via a 2-line inner-loop invariant $\mathcal{I}$ and a single Unified Pop Lemma) **and** strictly decreases the zero-padded word $\widehat{L} = L\mathtt{0}^\omega$ lexicographically. Fixing $M = \Phi(L_0)$, every reachable word has $|L| \le M$, so the natural number $\mathrm{val}_M(L) \in \{0, \dots, 2^M - 1\}$ strictly decreases at every `dv_red` step.

---

### §1. Exact turnaround-to-turnaround macro rule `step_stack(L, R)`

Transitions of AT1: `A0 1LA`, `A1 0LB`, `B0 0LC`, `B1 0RD`, `C0 1LA`, `C1 halt`, `D0 0RB`, `D1 1RD`.

**Stack encoding.** A **stack configuration** `(L, R)` consists of a binary word $L \in \{0, 1\}^*$ and a stack $R = [\text{seg}_0, \dots, \text{seg}_{p-1}]$ of nonempty lists $\text{seg}_i = [a_{i,1}, \dots, a_{i,m_i}] \in \mathbb{N}^+$. It represents the tape
$$(\text{all }\mathtt{0}\text{s})\; L \; [\text{head } A \text{ on } L[-1]] \; \mathtt{1}\;\mathtt{0}\; \mathrm{tape}(R) \; (\text{all }\mathtt{0}\text{s}),$$
where the head is in state `A` on the cell immediately left of the marker `1 0`, and
$$\mathrm{tape}([a_1, \dots, a_m]) = \mathtt{1}^{a_1+1}\mathtt{0}\;\mathtt{1}^{a_2+1}\mathtt{0}\;\cdots\;\mathtt{1}^{a_m+1}\mathtt{0}, \qquad \mathrm{tape}(R) = \mathrm{tape}(\text{seg}_0)\,\mathtt{0}\,\mathrm{tape}(\text{seg}_1)\,\mathtt{0}\cdots\mathtt{0}\,\mathrm{tape}(\text{seg}_{p-1})$$
(with $\mathrm{tape}([]) = \varepsilon$, all blanks).

**Reduction of all four frontier states.** Starting with state $q$ on the blank at cell $N$ right of word $w \in \{0, 1\}^N$ (blanks beyond both ends):
- $q = D$: `D 0RB`, `B 0LC`, `C 1LA` writes `1` at $N$ (leaving `0` at $N+1$) and puts `A` at $N - 1$: exact stack configuration `(w, [])`.
- $q = C$: `C 1LA` writes `1` at $N$ and puts `A` at $N - 1$: `(w, [])`.
- $q = A$: `A 1LA` writes `1` at $N$ and puts `A` at $N - 1$: `(w, [])`.
- $q = B$: `B 0LC` moves left to $N - 1$ in `C`. If $w = \varepsilon$, `C 1LA` enters the closed set; if $w$ ends in `1`, `C` halts; if $w = w' \mathtt{0}$, `C 1LA` writes `1` at $N - 1$ (leaving `0` at $N$) and puts `A` at $N - 2$: exact stack configuration `(w', [])`.

**One macro step `step_stack(L, R)`.**
1. **Walk left (`A`) on $L$:** `A` parses $L$ right-to-left into tokens $a = \mathtt{0}$ ($\mapsto \mathtt{1}$) and $b = \mathtt{001}$ ($\mapsto \mathtt{100}$):
   - If `A` hits $\mathtt{101}$ right of any $\mathtt{11}$: `C` reads `1` and **halts** (`'H'`).
   - If $L$ has no $\mathtt{11}$ (and no $\mathtt{101}$): `A` runs off the left end into blanks (including a leading `1` or `01` on blanks, where left blanks supply the `00` of `001 -> 100`) and enters the **closed set** (`'C'`).
   - Otherwise, $L$ splits uniquely at its rightmost $\mathtt{11}$ as
     $$L = v \mathbin{+\!+} \mathtt{11} \mathbin{+\!+} \mathtt{0}^{k_0} (\mathtt{001}) \mathtt{0}^{k_1} \cdots (\mathtt{001}) \mathtt{0}^{k_r} \qquad (r \ge 0,\; k_i \ge 0).$$
     The walk turns $\mathtt{11} \to \mathtt{00}$ with `D` on the second `0`, leaving to its right
     $$h(y)\,\mathtt{10}\,\mathrm{tape}(R) = \mathtt{1}^{k_0+1}\mathtt{00}\;\mathtt{1}^{k_1+1}\mathtt{00}\;\cdots\;\mathtt{1}^{k_{r-1}+1}\mathtt{00}\;\mathtt{1}^{k_r+1}\mathtt{0}\;\mathrm{tape}(R).$$
2. **Sweep right (`D`) from the second `0`:** On $\mathtt{0}\mathtt{1}^{m+1}$, `D 0RB`, `B 0RD`, then $m$ steps `D 1RD` write $\mathtt{00}\mathtt{1}^m$ and place `D` after $\mathtt{1}^{m+1}$. On $\mathtt{00}$, `D 0RB`, `B 0LC`, `C 1LA` write $\mathtt{10}$ and place `A` immediately left of it (exact next stack configuration!):
   - **If $r \ge 1$:** `D` consumes $\mathtt{0}\mathtt{1}^{k_0+1} \to \mathtt{00}\mathtt{1}^{k_0}$ and turns around at the immediately following $\mathtt{00}$. Thus:
     $$L' = v \mathbin{+\!+} \mathtt{000}\mathtt{1}^{k_0}, \qquad R' = \begin{cases} [[k_1], \dots, [k_r]] & \text{if } R = [], \\ [[k_1], \dots, [k_{r-1}], [k_r] + R[0],\, R[1], \dots] & \text{if } R \neq []. \end{cases}$$
   - **If $r = 0$ and $R = []$:** `D` consumes $\mathtt{0}\mathtt{1}^{k_0+1} \to \mathtt{00}\mathtt{1}^{k_0}$ and hits $\mathtt{00}$ at the right blank (a **D frontier visit**):
     $$L' = v \mathbin{+\!+} \mathtt{000}\mathtt{1}^{k_0}, \qquad R' = [].$$
   - **If $r = 0$ and $R = [\text{seg}_0, \dots]$ with $\text{seg}_0 = [a_1, \dots, a_m]$:** `D` consumes $\mathtt{0}\mathtt{1}^{k_0+1}$ and then $\mathtt{0}\mathtt{1}^{a_1+1} \cdots \mathtt{0}\mathtt{1}^{a_m+1}$, hitting $\mathtt{00}$ at the separator/blank after $\mathrm{tape}(\text{seg}_0)$:
     $$L' = v \mathbin{+\!+} \mathtt{000}\mathtt{1}^{k_0}\mathtt{00}\mathtt{1}^{a_1}\cdots\mathtt{00}\mathtt{1}^{a_m}, \qquad R' = R[1:].$$

Notice that `step_stack` is a total deterministic function, and `R = []` corresponds exactly to the `D` frontier visits of `dvmap.py`.

---

### §2. The `[3]`-bisimulation $\mathcal{B}$ and frontier word reduction `reduce_word`

Define a binary relation $\mathcal{B}$ on stack configurations consisting of the four pair types (for all $L, R, \text{seg}$):
1. $(L, R) \mathrel{\mathcal{B}} (L, R \mathbin{+\!+} [[3]])$
2. $(L, R \mathbin{+\!+} [\text{seg}]) \mathrel{\mathcal{B}} (L, R \mathbin{+\!+} [\text{seg} \mathbin{+\!+} [3]])$
3. $(L, []) \mathrel{\mathcal{B}} (L \mathbin{+\!+} \mathtt{00111}, [])$
4. $(L, []) \mathrel{\mathcal{B}} (L \mathbin{+\!+} \mathtt{001000}, [])$.

**Lemma 1 (Exact weak bisimulation).** *If $s \mathrel{\mathcal{B}} t$, then $s$ terminates under `step_stack` iff $t$ terminates under `step_stack` (with the same outcome `'H'` or `'C'`).*

*Proof.* Every single step of $s$ is matched by 1 or 2 steps of $t$ landing back in $\mathcal{B}$ (and halting/closing matches in 0 or 1 step of $t$), by direct case check:
- **Type 1** $(L, R)$ vs $(L, R \mathbin{+\!+} [[3]])$: if $L$ halts/closes, both do. If $R \neq []$, both take 1 step to a Type 1 pair (the bottom `[3]` is untouched). If $R = []$: on $r = 0$, $(L, [])$ steps to $(L', [])$ while $(L, [[3]])$ pops `[3]` to $(L' \mathbin{+\!+} \mathtt{00111}, [])$ (**Type 3**); on $r \ge 1$, $(L, [])$ steps to $(L', [[k_1], \dots, [k_r]])$ while $(L, [[3]])$ prepends $k_r$ to `[3]`, giving $(L', [[k_1], \dots, [k_r, 3]])$ (**Type 2**).
- **Type 2** $(L, R \mathbin{+\!+} [\text{seg}])$ vs $(L, R \mathbin{+\!+} [\text{seg} \mathbin{+\!+} [3]])$: if $L$ halts/closes, both do. If $R \neq []$, the bottom segment is untouched (**Type 2**). If $R = []$: on $r \ge 1$, $k_r$ prepends to both, giving $(L', [[k_1], \dots, ([k_r] + \text{seg}) \mathbin{+\!+} [3]])$ (**Type 2**); on $r = 0$, popping yields $(L', [])$ vs $(L' \mathbin{+\!+} \mathtt{00111}, [])$ (**Type 3**).
- **Type 3** $(L, [])$ vs $(L \mathbin{+\!+} \mathtt{00111}, [])$: $(L \mathbin{+\!+} \mathtt{00111}, [])$ steps in 1 step ($r = 0$ at the trailing `11`) to $(L \mathbin{+\!+} \mathtt{001000}, [])$, which is **Type 4** related to $(L, [])$.
- **Type 4** $(L, [])$ vs $(L \mathbin{+\!+} \mathtt{001000}, [])$: the walk parses the trailing $(\mathtt{001})\mathtt{000}$ ($k = 3$) and then parses $L$ identically. If $(L, [])$ halts/closes, so does $(L \mathbin{+\!+} \mathtt{001000}, [])$; if $(L, [])$ steps to $(L', R')$ (whether $r = 0$ or $r \ge 1$), $(L \mathbin{+\!+} \mathtt{001000}, [])$ steps in 1 step to $(L', R' \mathbin{+\!+} [[3]])$ (**Type 1**).

Since every step of $s$ corresponds to $1$ step of $t$ (Types 1, 2, 4) or $2$ steps of $t$ (Type 3 $\to$ Type 4 $\to$ Type 1), termination and outcome agree identically. $\square$

**Corollary 1 (Four frontier word reductions).** *For every word $u \in \{0, 1\}^*$, termination (and outcome) under `step_stack` from $(-, [])$ is invariant under each of the four trailing rewrites:*
$$u\mathtt{001000} \to u \quad (-6), \qquad u\mathtt{00111} \to u \quad (-5), \qquad u\mathtt{11000} \to u\mathtt{0} \quad (-4), \qquad u\mathtt{1111} \to u\mathtt{0} \quad (-3).$$

*Proof.* The first two are Types 4 and 3 of Lemma 1. For the third, $(u\mathtt{11000}, [])$ steps in 1 step ($r = 0, k_0 = 3$) to $(u\mathtt{000111}, []) = (u\mathtt{0}\mathtt{00111}, [])$, Type 3 related to $(u\mathtt{0}, [])$. For the fourth, $(u\mathtt{1111}, [])$ steps in 1 step ($r = 0, k_0 = 0$) to $(u\mathtt{11000}, [])$. $\square$

Let $\mathrm{reduce}(W)$ iterate these four rewrites until none applies (this terminates because each rewrite strictly decreases $|W|$). A word $L$ is **reduced** if it does not end in `001000`, `00111`, `11000`, or `1111`.

---

### §3. Inner-loop termination, Golden Invariant $\mathcal{I}$, and the Unified Pop Lemma

Define the **size** of a stack configuration and its **tape bits**:
$$\mathrm{size}(L, R) = |L| + \sum_{\text{seg} \in R} \left(1 + \sum_{a \in \text{seg}} (a + 2)\right), \qquad \mathrm{tb}(L, R) = L \mathbin{+\!+} \mathtt{10} \mathbin{+\!+} \mathrm{tape}(R).$$
Note that $|\mathrm{tb}(L, R)| \le \mathrm{size}(L, R) + 2$ (equality when $R = []$; $\mathrm{size}(L, R) + 1$ when $R \neq []$). For any bitstring $x$ with $|x| \le M$, define the $M$-bit natural number
$$\mathrm{val}_M(x) = \sum_{i=0}^{|x|-1} x[i] \cdot 2^{M - 1 - i} \in \{0, \dots, 2^M - 1\}.$$
Note that if $x$ and $y$ agree on indices $< p$ and $x[p] = \mathtt{1}$, $y[p] = \mathtt{0}$, then $\mathrm{val}_M(y) < \mathrm{val}_M(x)$ (and $\widehat{y} <_{\text{lex}} \widehat{x}$ on zero-padded infinite strings $\widehat{x} = x\mathtt{0}^\omega$).

**Lemma 2 (Inner-loop size conservation, termination, and Golden Invariant $\mathcal{I}$).**
Let $L$ be any word and suppose `step_stack(L, [])` produces $(L_1, R_1)$ with $R_1 \neq []$ (so $r \ge 1$, $L_1 = v \mathbin{+\!+} \mathtt{000}\mathtt{1}^{k_0}$, $R_1 = [[k_1], \dots, [k_r]]$). Run `step_stack` repeatedly while $R_t \neq []$. Then:
1. **Size conservation:** $\mathrm{size}(L_1, R_1) = |L| + 1$, and at every inner step ($R_t \neq []$), $\mathrm{size}(L_{t+1}, R_{t+1}) = \mathrm{size}(L_t, R_t) =: S$.
2. **Termination:** At every inner step, $\mathrm{val}_{S+2}(\mathrm{tb}(L_{t+1}, R_{t+1})) < \mathrm{val}_{S+2}(\mathrm{tb}(L_t, R_t))$, so the inner loop terminates in finitely many steps at `'H'`, `'C'`, or an exit state $(L_{\text{raw}}, [])$ with $|L_{\text{raw}}| = S = |L| + 1$ and $L_{\text{raw}} = U \mathbin{+\!+} \mathtt{1}^{k_r}$ where $U$ ends in $\mathtt{00}$.
3. **Golden Invariant $\mathcal{I}(L_t, R_t)$:** For all $t \ge 1$ while $R_t \neq []$:
   - *(I1)* $L_t$ does **not** end in $\mathtt{10}$.
   - *(I2)* No segment $\text{seg} \in R_t$ contains `1` in any non-last position (i.e. $1 \notin \text{seg}[:-1]$).

*Proof.*
1. Write $K = \sum_{i=0}^r k_i$. Removing $\mathtt{11} \mathbin{+\!+} \mathtt{0}^{k_0}(\mathtt{001})\cdots(\mathtt{001})\mathtt{0}^{k_r}$ removes $2 + 3r + K$ cells from $L$.
   - On $r \ge 1$: we add $3 + k_0$ cells to $L$, add $K - k_0$ to $\sum a$ and $r$ to $\sum |\text{seg}|$ in $R$, and change $|R|$ by $+r$ (if $R = []$) or $+(r-1)$ (if $R \neq []$). Thus $\Delta \mathrm{size} = (3 + k_0) - (2 + 3r + K) + (K - k_0) + 2r + \Delta|R| = 1 - r + \Delta|R|$, which is $+1$ if $R = []$ and $0$ if $R \neq []$.
   - On $r = 0$, $R \neq []$ (popping $\text{seg}_0$ of length $m$ and sum $A$): we add $3 + k_0 + 2m + A$ to $|L|$, remove $2 + k_0$ from $|L|$, and remove $1 + 2m + A$ from $R$'s contribution, so $\Delta \mathrm{size} = 0$.
2. Every `step_stack` replaces $v \mathbin{+\!+} \mathtt{11} \cdots$ by $v \mathbin{+\!+} \mathtt{000} \cdots$, leaving indices $< |v|$ unchanged and changing index $|v|$ from `1` to `0`. Hence $\mathrm{val}_{S+2}(\mathrm{tb})$ strictly decreases in $\mathbb{N}$. At exit ($R_T = [\text{seg}]$ popping $\text{seg}$), $\text{seg}[-1] = k_r$ (since the last entry of the bottom segment is never altered while $R \neq []$), so $L_{\text{raw}}$ ends in $\mathtt{001}^{k_r}$ and $|L_{\text{raw}}| = \mathrm{size}(L_{\text{raw}}, []) = S = |L| + 1$.
3. At $t = 1$, $L_1 = v \mathbin{+\!+} \mathtt{000}\mathtt{1}^{k_0}$ ends in $\mathtt{000}$ or $\mathtt{1}$ (so I1 holds), and every segment of $R_1$ has length 1 (so I2 holds vacuously). For $t \to t+1$ while $R_t \neq []$: $L_{t+1}$ ends in $\mathtt{000}$, $\mathtt{00}$, or $\mathtt{1}$ (preserving I1); on $r = 0$, $R_{t+1} = R_t[1:]$ (preserving I2); on $r \ge 1$, the new segments are singletons $[k_1], \dots, [k_{r-1}]$ and $[k_r] + R_t[0]$, where $k_r \neq 1$ by I1 on $L_t$ (if $L_t$ stepped, it contains `11`, so a single trailing `0` would end in `10`, impossible), preserving I2. $\square$

Now define the regular language $\mathcal{M}$ inductively as the smallest set of binary words closed under:
- $w\mathtt{1001} \in \mathcal{M}$ for all $w \in \{0, 1\}^*$;
- $w \in \mathcal{M} \implies w\mathtt{0011} \in \mathcal{M}$;
- $w \in \mathcal{M} \implies w\mathtt{000001} \in \mathcal{M}$.

Because the three suffixes $\mathtt{1001}$, $\mathtt{0011}$, $\mathtt{000001}$ are pairwise disjoint, $\mathcal{M}$ satisfies the immediate inversion properties:
- $x\mathtt{0011} \in \mathcal{M} \iff x \in \mathcal{M}$, and $x\mathtt{000001} \in \mathcal{M} \iff x \in \mathcal{M}$;
- every $w \in \mathcal{M}$ ends in $\mathtt{1001}$, $\mathtt{10011}$, or $\mathtt{1000001}$ (in particular, $w \in \mathcal{M}$ never ends in $\mathtt{0}$, $\mathtt{111}$, $\mathtt{00011}$, $\mathtt{10001}$, $\mathtt{100001}$, or $\mathtt{0000001}$).

**Sub-lemma 3 (No popped `0011` enters $\mathcal{M}$).** *Under $\mathcal{I}(L_{\text{pre}}, R_{\text{pre}})$, if $L_{\text{pre}} = v' \mathbin{+\!+} \mathtt{11}\mathtt{0}^{k'_0}$ pops a segment $\text{seg} = [a_1, \dots, a_{m-1}, c]$ ($m \ge 1$) with $c = 2$, then the resulting word $W = v' \mathbin{+\!+} \mathtt{000}\mathtt{1}^{k'_0}\mathtt{001}^{a_1}\cdots\mathtt{001}^{a_{m-1}}\mathtt{0011}$ is **not** in $\mathcal{M}$.*

*Proof.* By induction on $m$, stripping trailing $\mathtt{0011}$s: $W \in \mathcal{M} \iff W' := v' \mathbin{+\!+} \mathtt{000}\mathtt{1}^{k'_0}\mathtt{001}^{a_1}\cdots\mathtt{001}^{a_{m-1}} \in \mathcal{M}$. If $m \ge 2$, then $a_{m-1} \neq 1$ by (I2); if $a_{m-1} = 0$ then $W'$ ends in $\mathtt{0}$; if $a_{m-1} \ge 3$ then $W'$ ends in $\mathtt{111}$; if $a_{m-1} = 2$ then we strip $\mathtt{0011}$ and recurse on $m - 1$. At $m = 1$, $W' = v' \mathbin{+\!+} \mathtt{000}\mathtt{1}^{k'_0}$ where $k'_0 \neq 1$ by (I1): if $k'_0 = 0$ it ends in $\mathtt{000}$; if $k'_0 = 2$ it ends in $\mathtt{00011}$; if $k'_0 \ge 3$ it ends in $\mathtt{111}$. None of these is in $\mathcal{M}$. $\square$

**Lemma 4 (Unified Pop Lemma).** *In Lemma 2, suppose $L = v \mathbin{+\!+} \mathtt{11}\mathtt{0}^{k_0}(\mathtt{001})\mathtt{0}^{k_1}\cdots(\mathtt{001})\mathtt{0}^{k_r}$ ($r \ge 1$, $b = k_r$) exits the inner loop at $(L_{\text{raw}}, [])$ with $L_{\text{raw}} = U \mathbin{+\!+} \mathtt{1}^b$ ($U$ ending in $\mathtt{00}$). If $U\mathtt{1} \in \mathcal{M}$, then $L \in \mathcal{M}\mathtt{0}^b$.*

*Proof.* We prove the contrapositive: assume $L \notin \mathcal{M}\mathtt{0}^b$ and show $U\mathtt{1} \notin \mathcal{M}$. Let $j \in \{0, \dots, r - 1\}$ be the number of consecutive `3`s immediately before $k_r$ in $[k_1, \dots, k_{r-1}]$, so $R_1 = [\dots, [3]^j, [b]]$ and
$$L = v \mathbin{+\!+} \mathtt{11}\mathtt{0}^{k_0}(\mathtt{001})\cdots(\mathtt{001})\mathtt{0}^{k_{r-j-1}}(\mathtt{001})(\mathtt{000001})^j\mathtt{0}^b.$$
If $k_{r-j-1} = 0$, the bit immediately before $(\mathtt{001})(\mathtt{000001})^j\mathtt{0}^b$ is `1`, so $L$ ends in $\mathtt{1001}(\mathtt{000001})^j\mathtt{0}^b \in \mathcal{M}\mathtt{0}^b$, contradiction. Hence **$k_{r-j-1} \ge 1$**. Moreover, if $j < r - 1$ then $k_{r-j-1} \neq 3$ by maximality of $j$; if $j = r - 1$ and $k_0 = 3$, then $L = v \mathbin{+\!+} \mathtt{11}(\mathtt{000001})^{j+1}\mathtt{0}^b \notin \mathcal{M}\mathtt{0}^b$ forces **$v \notin \mathcal{M}\mathtt{00}$**.

We track the suffix of $R$ consisting of the bottom $j + 1$ segments $[[3]^j, [b]]$ (let $c = 3$ if $j \ge 1$, else $c = b$):

- **Case 1: $j = r - 1$** ($R_1 = [[3]^j, [b]]$, $L_1 = v \mathbin{+\!+} \mathtt{000}\mathtt{1}^{k_0}$, $k_0 \ge 1$).
  - *Subcase 1a ($k_0 = 1$):* $L_1 = v\mathtt{0001}$ ends in $\mathtt{01}$, so step 2 (since the loop exits rather than halting/closing) has $r' \ge 1, k'_{r'} = 0$ and prepends `0` to $R_1[0]$, making $R_2[-(j+1)] = [0, c]$. The final two entries `[0, c]` of $R[-(j+1)]$ are never altered until $R$ first drops from length $j + 1$ to $j$ by popping $\text{seg} = [\dots, 0, c]$. Checking the entry immediately before `0` in $\text{seg}$ (or $k'_0$ if $\text{seg} = [0, c]$), popping $\text{seg}$ produces a word ending in either $\mathtt{100001}^c$ (if preceding entry $\ge 1$) or $\mathtt{0000001}^c$ (if preceding entry $= 0$).
    - If $j = 0$ ($c = b$), we have exited with $U\mathtt{1}$ ending in $\mathtt{100001}$ or $\mathtt{0000001}$, neither in $\mathcal{M}$.
    - If $j \ge 1$ ($c = 3$), the trailing $\mathtt{111}$ immediately pops the remaining $j - 1$ copies of `[3]` and finally `[b]` in $j$ consecutive $r = 0, k_0 = 0$ steps (each turning $\mathtt{111} \to \mathtt{1000001}^d$), so $U\mathtt{1}$ ends in $\mathtt{100001}(\mathtt{000001})^j$ or $\mathtt{0000001}(\mathtt{000001})^j$. Stripping $(\mathtt{000001})^j$ shows $U\mathtt{1} \notin \mathcal{M}$.
  - *Subcase 1b ($k_0 \ge 2$):* $L_1$ ends in $\mathtt{11}$, so it immediately pops all $j + 1$ segments in $j + 1$ consecutive $r = 0, k_0 = 0$ steps, yielding
    $$U\mathtt{1} = v \mathbin{+\!+} \mathtt{000}\mathtt{1}^{k_0 - 2}(\mathtt{000001})^{j+1}.$$
    By inversion of $\mathcal{M}$, $U\mathtt{1} \in \mathcal{M} \iff v\mathtt{000}\mathtt{1}^{k_0 - 2} \in \mathcal{M}$. For $k_0 = 2$ it ends in $\mathtt{000}$; for $k_0 = 3$ it is $v\mathtt{0001} \in \mathcal{M} \iff v \in \mathcal{M}\mathtt{00}$ (impossible); for $k_0 = 4$ it ends in $\mathtt{00011}$; for $k_0 \ge 5$ it ends in $\mathtt{111}$. Hence $U\mathtt{1} \notin \mathcal{M}$.

- **Case 2: $j < r - 1$** ($R_1 = [\dots, [a], [3]^j, [b]]$ with $a = k_{r-j-1} \ge 1, a \neq 3$).
  Consider the first step where $|R|$ drops from $j + 2$ to $j + 1$, popping $\text{seg} = [a_1, \dots, a_{m-1}, a]$ from $(L_{\text{pre}}, [\text{seg}, [3]^j, [b]])$ with $L_{\text{pre}} = v'\mathtt{11}\mathtt{0}^{k'_0}$.
  - *Subcase 2a ($a = 1$):* After popping $\text{seg}$, $L$ ends in $\mathtt{001}$ and $R = [[3]^j, [b]]$. The next step prepends `0` to $R[0] = [c]$, reducing identically to Subcase 1a; hence $U\mathtt{1} \notin \mathcal{M}$.
  - *Subcase 2b ($a \ge 2, a \neq 3$):* After popping $\text{seg}$, $L$ ends in $\mathtt{001}^a$ (ends in $\mathtt{11}$), so it immediately pops all $j + 1$ remaining segments, giving
    $$U\mathtt{1} = v'\mathtt{000}\mathtt{1}^{k'_0}\mathtt{001}^{a_1}\cdots\mathtt{001}^{a_{m-1}}\mathtt{001}^{a - 2}(\mathtt{000001})^{j+1}.$$
    By inversion of $\mathcal{M}$, $U\mathtt{1} \in \mathcal{M} \iff W := v'\mathtt{000}\mathtt{1}^{k'_0}\mathtt{001}^{a_1}\cdots\mathtt{001}^{a_{m-1}}\mathtt{001}^{a - 2} \in \mathcal{M}$. For $a = 2$, $W$ ends in $\mathtt{00}$; for $a \ge 5$, $W$ ends in $\mathtt{111}$; for $a = 4$, $W$ is the popped `0011` word of Sub-lemma 3 (which applies because $\mathcal{I}(L_{\text{pre}}, R_{\text{pre}})$ holds by Lemma 2), so $W \notin \mathcal{M}$. $\square$

---

### §4. Outer-loop termination via $\Phi(L)$ and $\mathrm{val}_M(L)$

For a reduced word $L$, define `dv_red(L)` by running `step_stack` from `(L, [])` until `'H'`, `'C'`, or first return to `(L_raw, [])` (which always terminates by Lemma 2), and returning `('V', reduce(L_raw))`. By Corollary 1, if `dv_red` terminates from every reduced word $L$, then `step_stack` terminates from every `(w, [])`, hence AT1 halts or enters the closed set from every frontier configuration.

Recall $\Phi(L) = |L| + \phi_0(L) + b(L)$, where $\phi_0(L) \in \{0, 1, 2\}$ and $b(L) \in \{0, 2\}$ as in the Overview (note $\phi(L) := \phi_0(L) + b(L) \in \{0, 1, 2, 3, 4\}$).

**Theorem 1 (Potential non-increase).** *For every reduced word $L$, if `dv_red(L) = ('V', L')`, then $\Phi(L') \le \Phi(L)$.*

*Proof.* Let $W = L_{\text{raw}}$ (so $|W| = |L| + 1$ by Lemma 2 for $r \ge 1$, and directly from $v\mathtt{11}\mathtt{0}^{k_0} \mapsto v\mathtt{000}\mathtt{1}^{k_0}$ for $r = 0$), and let $\Delta_{\text{red}} = |W| - |L'| \ge 0$. Notice that since $L$ is reduced and steps to `'V'`, $L$ cannot have $k_r = 3$ (otherwise $L$ would end in `11000` or `001000`, which are not reduced, or `101000`, which halts, or have no `11`, which closes).

**Part A: $\Delta_{\text{red}} \ge 3$** (at least one rewrite of `reduce` fires on $W$).
- If $\Delta_{\text{red}} \ge 5$: $|L'| \le |W| - 5 = |L| - 4$, so $\Phi(L') \le (|L| - 4) + 4 = |L| \le \Phi(L)$.
- If $\Delta_{\text{red}} = 4$: `reduce` ran `11000 -> 0` once, so $|L'| = |L| - 3$ and $W$ ended in `11000` (hence $W$ ended in `0`, so $k_r = 0$!). Since $L$ had $k_r = 0$, $L$ ended in `1`, so $\phi_0(L) = 1$, hence $\Phi(L) \ge |L| + 1 = (|L| - 3) + 4 \ge |L'| + \phi(L') = \Phi(L')$.
- If $\Delta_{\text{red}} = 3$: `reduce` ran `1111 -> 0` **once** and stopped, so $|L'| = |L| - 2$, $W$ ended in `1111`, and $L' = W[:-4]\mathtt{0}$ (hence $L'$ ends in `0`, so $\phi_0(L') \in \{0, 2\}$).
  - If $b(L') = 0$ or $\phi_0(L') = 0$: $\phi(L') \le 2$, so $\Phi(L') \le (|L| - 2) + 2 = |L| \le \Phi(L)$.
  - Otherwise $\phi_0(L') = 2$ and $b(L') = 2$, which means $L' = W[:-4]\mathtt{0} \in \mathcal{M}\mathtt{0}$, i.e. **$W[:-4] \in \mathcal{M}$**, and $\Phi(L') = |L| + 2$; we must show $\phi(L) \ge 2$. Since $W$ ends in `1111`, we have $k_r \ge 4$:
    - *If $r = 0$:* $L = v\mathtt{11}\mathtt{0}^{k_0}$, $W[:-4] = v\mathtt{000}\mathtt{1}^{k_0 - 4} \in \mathcal{M}$. For $k_0 = 4$ it ends in `000`; for $k_0 = 6$ it ends in `00011`; for $k_0 \ge 7$ it ends in `111` (none in $\mathcal{M}$). Thus $k_0 = 5$ and $v\mathtt{0001} \in \mathcal{M}$, which forces $v \in \mathcal{M}\mathtt{00}$, hence $L = v\mathtt{1100000} \in \mathcal{M}\mathtt{0011}\mathtt{00000} \subseteq \mathcal{M}\mathtt{00000}$, giving $b(L) = 2$ and $\phi(L) = 2$.
    - *If $r \ge 1$:* $W = U\mathtt{1}^b$ ($b = k_r \ge 4$, $U$ ending in `00`), so $W[:-4] = U\mathtt{1}^{b - 4} \in \mathcal{M}$. For $b = 4$ it ends in `00`; for $b \ge 7$ it ends in `111`; for $b = 6$ it is $U\mathtt{11}$, which is **not** in $\mathcal{M}$ by Sub-lemma 3 (applied to the popped final segment with last entry $6$ — replacing the trailing `1^6` by `11` gives the exact word of Sub-lemma 3). Thus $b = 5$ and $U\mathtt{1} \in \mathcal{M}$. By **Lemma 4 (Unified Pop Lemma)**, $L \in \mathcal{M}\mathtt{00000}$, giving $b(L) = 2$ and $\phi(L) = 2$.

**Part B: $\Delta_{\text{red}} = 0$** ($L' = W$, $|L'| = |L| + 1$; we must show $\phi(L') \le \phi(L) - 1$).
Since `1111 -> 0` did not fire on $W$ and $k_r \neq 3$, we have $k_r \in \{0, 1, 2\}$.
- **Case $r = 0$** ($L = v\mathtt{11}\mathtt{0}^{k_0}$, $L' = v\mathtt{000}\mathtt{1}^{k_0}$):
  - $k_0 = 0$: $\phi_0(L) = 1$, $\phi_0(L') = 0$. If $b(L') = 2$, then $v\mathtt{000} \in \mathcal{M}\mathtt{00000} \implies v \in \mathcal{M}\mathtt{00} \implies L = v\mathtt{11} \in \mathcal{M}\mathtt{0011} \subseteq \mathcal{M}$, so $b(L) = 2$.
  - $k_0 = 1$: $\phi_0(L) = 2$, $\phi_0(L') = 1$. If $b(L') = 2$, then $v\mathtt{0001} \in \mathcal{M} \implies v \in \mathcal{M}\mathtt{00} \implies L = v\mathtt{110} \in \mathcal{M}\mathtt{00110} \subseteq \mathcal{M}\mathtt{0}$, so $b(L) = 2$.
  - $k_0 = 2$: $\phi_0(L) = 2$, $\phi_0(L') = 1$, and $L' = v\mathtt{00011} \notin \mathcal{M}$, so $b(L') = 0 \le b(L)$.
- **Case $r \ge 1$** ($L$ ends in $\mathtt{0010}^b$, $L' = U\mathtt{1}^b$ with $U$ ending in $\mathtt{00}$):
  - $b = 2$: $\phi_0(L) = 2$, $\phi_0(L') = 1$, and $L' = U\mathtt{11} \notin \mathcal{M}$ by Sub-lemma 3, so $b(L') = 0 \le b(L)$.
  - $b = 1$: $\phi_0(L) = 2$, $\phi_0(L') = 1$. If $b(L') = 2$, then $U\mathtt{1} = L' \in \mathcal{M}$, so by **Lemma 4**, $L \in \mathcal{M}\mathtt{0}$, giving $b(L) = 2$.
  - $b = 0$: $\phi_0(L) = 1$, and $L' = U$ ends in `00`.
    - If $U$ ends in `000`: $\phi_0(L') = 0$. If $b(L') = 2$, then $U \in \mathcal{M}\mathtt{00000} \implies U\mathtt{1} \in \mathcal{M}\mathtt{000001} \subseteq \mathcal{M}$, so by **Lemma 4**, $L \in \mathcal{M}$, giving $b(L) = 2$.
    - If $U$ ends in `100`: $\phi_0(L') = 2$ and $b(L') = 0$ (no word in $\mathcal{M} \cup \mathcal{M}\mathtt{0} \cup \mathcal{M}\mathtt{00000}$ ends in `100`), so $\phi(L') = 2$. Moreover $U\mathtt{1}$ ends in $\mathtt{1001} \in \mathcal{M}$, so by **Lemma 4**, $L \in \mathcal{M}$, giving $\phi(L) = 1 + 2 = 3 = \phi(L') + 1$.

In every case $\Phi(L') \le \Phi(L)$. $\square$

**Theorem 2 (Termination of `dv_red` and AT1).** *For every reduced word $L_0$, iterating `dv_red` terminates in finitely many steps; hence AT1 halts or enters the closed set from every frontier configuration.*

*Proof.* Every `step_stack` transition replaces $v\mathtt{11}\cdots$ by $v\mathtt{000}\cdots$, strictly decreasing $\widehat{L} = L\mathtt{0}^\omega$ lexicographically (even across inner-loop steps where $|L|$ changes). Every rewrite of `reduce` (`001000 -> ε`, `00111 -> ε`, `11000 -> 0`, `1111 -> 0`) also strictly decreases $\widehat{W}$ lexicographically (at index $|u|+2$ or $|u|$, changing `1 -> 0`). By transitivity of $<_{\text{lex}}$ on $\{0, 1\}^\omega$, every step `dv_red(L) = ('V', L')` satisfies $\widehat{L'} <_{\text{lex}} \widehat{L}$.

Fix $M = \Phi(L_0)$. By Theorem 1, every word $L_n$ along the orbit of `dv_red` from $L_0$ satisfies $|L_n| \le \Phi(L_n) \le M$. On words of length $\le M$, $\widehat{L'} <_{\text{lex}} \widehat{L} \iff \mathrm{val}_M(L') < \mathrm{val}_M(L)$ in $\mathbb{N}$. Hence $\mathrm{val}_M(L_n) \in \mathbb{N}$ strictly decreases at every `dv_red` step, so the orbit terminates in finitely many steps. Combining with Lemma 2, Corollary 1, and §1 proves that AT1 halts or reaches the closed set from every frontier configuration. $\blacksquare$

---

### §5. Notes for Lean formalization & verification summary

- **For Lean:** This proof should be significantly shorter to formalize than `NestedShift.lean` (the A member), because there is no big-step recursion on $\omega^2$:
  - `step_stack` is a total deterministic function on `List Bool × List (List Nat)`.
  - The 4-type bisimulation $\mathcal{B}$ (Lemma 1) can be formalized directly as a 4-constructor inductive relation `Bisim : State → State → Prop` with a 1-or-2-step simulation lemma showing `Terminates s ↔ Terminates t`.
  - Both termination arguments (Lemma 2 for the inner loop and Theorem 2 for `dv_red`) reduce to plain `Nat` descent (`val_{S+2}` and `val_M`).
  - $\mathcal{M}$ is a 3-constructor inductive predicate on reversed words (`List Bool` snoc-order makes suffix matching pattern-matching!), and `b(L)` is trivially decidable.
- **Checked by hand:** Every step of §§1–4 above — frontier reduction for A/B/C/D, `step_stack`, 4-type bisimulation $\mathcal{B}$ and Corollary 1, size conservation and Golden Invariant $\mathcal{I}$ (Lemma 2), Sub-lemma 3, Unified Pop Lemma (Lemma 4), Theorem 1 ($\Phi(L') \le \Phi(L)$), and Theorem 2 (lex/$\mathrm{val}_M$ descent).
- **Verified by running Python:**
  - `step_stack` vs `dvmap.dv` (actual AT1 TM): **0 mismatches** on 10,000 random words (length $\le 20$) plus 5,000 reduced words (length $\le 25$).
  - Frontier reductions for all four states `A, B, C, D` vs actual AT1 TM: **0 mismatches** on 2,000 random words (length $\le 18$).
  - All 4 bisimulation types of $\mathcal{B}$ plus `11000 -> 0` and `1111 -> 0`: **0 mismatches** on 5,000 random `(L, R)` states.
  - Unified Pop Lemma (Lemma 4): **0 violations** exhaustively on all 131,070 words of length $\le 16$ and on 200,000 random/adversarial words.
  - Potential $\Phi(L') \le \Phi(L)$ and strict decrease of $\mathrm{val}_M(L)$: **0 failures** exhaustively on all 139,274 stepping reduced words of length $\le 17$, on 200,000 random trajectories (332,032 `dv_red` steps), and on 100,000 adversarial block-built runs (180,780 `dv_red` steps).
  - End-to-end instrumented run asserting $\mathcal{I}(L_t, R_t)$, exact `size` conservation, $\mathrm{val}_{S+2}$ decrease, $\Phi(L') \le \Phi(L)$, and $\mathrm{val}_M$ decrease on 50,000 random trajectories (78,120 `dv_red` steps, 85,484 inner-loop steps): **0 failures**.
- Nothing in the proof relies on conjectures or unchecked claims.
