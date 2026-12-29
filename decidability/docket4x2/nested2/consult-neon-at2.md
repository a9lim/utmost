**Verdict: Counterexample — the target claim ("every frontier configuration halts or reaches `A:[0].*`") is false for AT2 (`1LA0LB_1LC0RD_0LA---_0RB1RD`).**

AT2 has a 23-cell self-contained **translated cycler** (`CORE`) reached from frontier words as short as length 14 (state D) / length 13 (state A) — just past your 12-cell exhaustive bound. Worse for naive translated-cycler detection, AT2 also has two exact right-tail commutators ($T = \texttt{00100}$ and the 6-visit clock-divider $G = \texttt{00111111100}$), which generate both an infinite family of translated cyclers ($\mathrm{CORE}\cdot T^k$) and **non-translated-cycler, two-sided linearly growing** divergent orbits ($\mathrm{CORE}\cdot G^d$, quadratic step time).

However, there is a clean silver lining for deciding AT2: the union $\mathcal{R}_{\mathrm{loop}} = \texttt{D:}.*\,\mathrm{CORE}\,(T \mid G)^*\texttt{[0]}$ is a **regular** set of provably non-halting configurations, and empirically (over $1.2\times 10^6$ words, including exhaustive $L \le 20$) the $\{T, G\}$-stripped frontier map **always** reaches `H`, `C`, or `.* CORE` quickly — suggesting AT2 is still decidable once $\mathcal{R}_{\mathrm{loop}}$ is added to the closed set.

---

### 1. Explicit Counterexample (Translated Cycler)

Let
$$\mathrm{CORE} = \texttt{11111100000001000100111} = 1^6\,0^7\,1\,0^3\,1\,0^2\,1^3 \quad (\text{length } 23).$$

**Proposition 1 (Translated Cycler) [verified by exact simulation].** Starting from state `D` on the blank immediately right of $u \mathbin{+\!+} \mathrm{CORE}$ (for *any* finite prefix $u \in \{0,1\}^*$, blanks left of $u$ and right of $\mathrm{CORE}$):
- In **976 steps** (**10** `D` frontier visits), the head never halts, never enters `A:[0].*`, and **never reads any cell left of $\mathrm{CORE}[0]$** (`min_pos_read == 0`).
- After 976 steps, the machine is back in state `D` on the blank immediately right of
  $$u \mathbin{+\!+} \texttt{00011111111111111111} \mathbin{+\!+} \mathrm{CORE} = u \mathbin{+\!+} 0^3\,1^{17} \mathbin{+\!+} \mathrm{CORE},$$
  with all blanks to its right (spatial shift $+20$).

By induction on $k \ge 0$, after $976k$ steps the tape is $u \mathbin{+\!+} (0^3 1^{17})^k \mathbin{+\!+} \mathrm{CORE}$ with `D` on its right blank, so the run never halts and never enters `A:[0].*`.

The 10 frontier visits of one cycle (from `CORE` at cell $0..22$, showing `(steps, mid-turns)` per visit and the run-length word right of $u$):
1. `(64, 2)`: `14 03 12 03 15 02 11 04 11`
2. `(78, 3)`: `14 013 11 02 11 02 11 02 11`
3. `(204, 11)`: `12 03 12 03 11 07 17 02 12`
4. `(20, 1)`: `12 03 12 03 11 07 15 03 12 02 11`
5. `(116, 5)`: `12 010 14 04 14 03 11 02 13`
6. `(46, 2)`: `12 010 14 07 14 02 11 04 11`
7. `(84, 3)`: `12 010 12 03 17 03 11 02 11 02 11 02 11`
8. `(200, 11)`: `12 026 11 02 14 02 12`
9. `(20, 1)`: `12 026 11 02 12 03 12 02 11`
10. `(144, 5)`: `03 123 07 11 03 11 02 13` $= 0^3 1^{17} \mathbin{+\!+} \mathrm{CORE}$.

Notice the mechanism: `CORE` consumes 6 leading `1`s (`1^6` over visits 1, 3, 10) while mid-turns synthesize a gap `0^{26}` (visit 8), which visit 10 walks into `1^{23}` — a net gain of $+17$ ones per 10 visits.

**Shortest frontier inputs reaching `CORE` [ran, exhaustive]:**
- **State `D`:** All words of length $\le 13$ halt or close (exhaustively checked in Python/C). At **length 14**, exactly **2** words diverge:
  - `11111100000011` and `11111100110001` (both reach `1^9 0^7 1 0^3 1 0^2 1^3 = 1^3 ++ CORE` at D-visit 9, and enter the exact 976-step cycle from there).
  - Counts of diverging `D`-words by length $L$ (leading `1`): $L=13: 0$; $L=14: 2$; $L=15: 16$; $L=16: 106$; $L=17: 397$; $L=18: 1256$.
- **State `A`:** Length **13**: `1111110001100` (reaches `CORE` at step 683) and `1111110011110` (step 689); all $L \le 12$ terminate.
- **State `C`:** Length **14**: `11111100011000` and `11111100111100`.
- **State `B`:** Length **15**: `111111000000110` (step 673) and `111111001100010` (step 681); `B` on $w \mathbin{+\!+} 0$ reduces in 2 steps (`B0->1LC, C0->0LA`) to the exact walk-start of `D` on $w$.

*(For completeness, on the blank tape all four starting states A/B/C/D enter `A:[0].*` in 1–3 steps.)*

---

### 2. Walk-to-Walk Macro Rule and Exact Right-Tail Commutators

#### A. Exact walk-to-walk (D-turn to D-turn) rule [hand, checked against `dvmap.py`]

Every `D` turn (`D0->0RB, B0->1LC, C0->0LA`) rewrites `0 0 -> 0 1` and places `A` on the cell immediately left of `0 1`, whether at the frontier or mid-tape. Represent a D-turn configuration by $(L, R)$ where `A` is on the last cell of $L$ (blanks left of $L$) and $R$ starts with `0 1` (blanks right of $R$). Starting from `D` on the right blank of $w$ gives $(L, R) = (w, \texttt{01})$.

One walk-to-walk step $(L, R) \mapsto (L', R')$:
1. **Walk left (`A`):** Parse $L$ right-to-left into tokens $a = \texttt{0}$ ($\mapsto \texttt{1}$) and $b = \texttt{001}$ ($\mapsto \texttt{010}$).
   - First `1 0 1` $\implies$ **`H`** (halt).
   - Running off the left end into blanks $\implies$ **`C`** (closed).
   - First `1 1` $\implies$ $L = V \mathbin{+\!+} \texttt{11} \mathbin{+\!+} Y$, rewritten to $V \mathbin{+\!+} \texttt{00} \mathbin{+\!+} W(Y)$ with `D` on the second `0` of `00`, where $W(a) = \texttt{1}$ and $W(b) = \texttt{010}$.
2. **Sweep right (`D`):** Scan $B = \texttt{0} \mathbin{+\!+} W(Y) \mathbin{+\!+} R \mathbin{+\!+} \texttt{00}$ from index $j = 0$:
   - `1` $\mapsto$ `1`, $j \mathrel{+}= 1$;
   - `0 1` $\mapsto$ `0 0`, $j \mathrel{+}= 2$;
   - `0 0` $\mapsto$ `0 1`, **stop**: $L' = V \mathbin{+\!+} \texttt{0} \mathbin{+\!+} B[0..j)$, $R' = B[j..]$ (trailing `0`s trimmed past `01`).

Iterating this rule from $(w, \texttt{01})$ until $R' = \texttt{01}$ computes `dv(AT2, w)`. Checked in Python against `dvmap.py` on **3,000** random words (lengths $0..20$): **0 mismatches**.

#### B. The `00 1 0^m` Commutation Lemma [hand, checked against `dvmap.py`]

**Lemma 1 (General right-tail commutation).** For every word $w \in \{0,1\}^*$ (including empty and trailing-zero words) and every integer $m \ge 2$, running `dv` from $w \mathbin{+\!+} \texttt{001}0^m$ has the exact same status (`H`, `C`, or `V`) as `dv` from $w$; when `'V'`, the resulting word is
$$\mathrm{dv}(w \mathbin{+\!+} \texttt{001}0^m) = \mathrm{dv}(w) \mathbin{+\!+} \texttt{00}\,1^{m-1}\,\texttt{00}$$
(modulo leading blanks) and takes exactly $2m + 6$ more machine steps.

*Proof.* Put $w$ on cells $0 \dots n-1$.
- **Run 1** (`D` at $n$ on $w$): frontier turn writes `0 1` at $(n, n+1)$ in 3 steps, putting `A` at $n-1$ with $[n, \infty) = \texttt{01000}\dots$.
- **Run 2** (`D` at $n+m+3$ on $w \mathbin{+\!+} \texttt{001}0^m$): frontier turn writes `0 1` (3 steps), then `A` walks left across $0^m$ ($\to 1^m$, $m$ steps) and `001` ($\to \texttt{010}$, 3 steps), putting `A` at $n-1$ in $m+6$ steps (difference $+(m+3)$) with $[n, \infty) = \texttt{010}1^m\texttt{01000}\dots$.

While the head remains on $(-\infty, n-1]$, both runs are identical (so halts and closures match identically). The only right-moving transitions are `B1 -> 0RD`, `D0 -> 0RB`, `D1 -> 1RD`, so the head can enter cell $n$ from $n-1$ only in state `D` or `B`:
1. **First entry to $n$ is in `D`:** Since `tape[n..n+1] = 01` in both runs, Run 1 sweeps `01 -> 00` to the frontier at $n+2$ (2 steps). Run 2 sweeps `01 -> 00`, `01 -> 00`, skips $1^{m-1}$, sweeps `01 -> 00` to the frontier at $n+m+5$ ($m+5$ steps, difference $+(m+3)$), leaving $\texttt{00} \mathbin{+\!+} \texttt{00}\,1^{m-1}\,\texttt{00}$ on $[n, n+m+5)$.
2. **First entry to $n$ is in `B`** (from `D0 -> 0RB` at $n-1$): `B` reads `0` at $n$, writes `1`, and moves left to $n-1$ in `C` (`C0 -> 0LA` to $n-2$) **without reading $n+1$**. Now $[n, \infty)$ is $\texttt{11000}\dots$ (Run 1) vs $\texttt{110}1^m\texttt{01000}\dots$ (Run 2). On the next crossing into $n$:
   - If in `B`: `B1 -> 0RD` writes `0` at $n$ and enters $n+1$ in `D`.
   - If in `D`: `D1 -> 1RD` leaves `1` at $n$ and enters $n+1$ in `D`.
   In both cases, from `D` at $n+1$ (`tape[n+1] = 1`), Run 1 reads `1` to reach the frontier at $n+2$ (1 step), whereas Run 2 reads `1`, sweeps `01 -> 00`, skips $1^{m-1}$, and sweeps `01 -> 00` to reach the frontier at $n+m+5$ ($m+4$ steps, difference $+(m+3)$), appending $\texttt{00}\,1^{m-1}\,\texttt{00}$ right of $(n, n+1)$.

Total step difference on `'V'`: $(m+3) + (m+3) = 2m + 6$. $\square$

*Verified in Python:* 0 mismatches for all $m \in \{2,\dots,10\}$ across 207 words each (including `[]`, `[0]`, `[1]`, `[0,0]`, `[1,0]`, `[1,1]`, `[1,0,1]`), and exhaustively on all 2,047 words of length $0 \dots 10$ for $T$ and $G$ below.

#### C. Consequences: $T$, $G$, the $6^{n/6}$ counter, and non-TC divergent orbits [hand + verified]

Let $T = \texttt{00100}$ and $G = \texttt{00111111100} = \texttt{00}\,1^7\,\texttt{00}$.

1. **Neutral tail $T$ ($m = 2$ in Lemma 1):**
   $$\mathrm{dv}(w \mathbin{+\!+} T) = \mathrm{dv}(w) \mathbin{+\!+} T \quad (+10\text{ steps, same H/C status}).$$
   Hence for every $k \ge 0$ and $u \in \{0,1\}^*$, $u \mathbin{+\!+} \mathrm{CORE} \mathbin{+\!+} T^k$ is a translated cycler of visit period $10$, spatial shift $+20$, and step period $976 + 100k$.

2. **6-visit clock-divider $G$ ($m = 8$ in Lemma 1):**
   Starting from $w \mathbin{+\!+} G$, the first 5 visits stay strictly inside the 11-cell suffix $G$ (never touching $w$, never halting or closing):
   $$G = \texttt{00}1^7\texttt{00} \to \texttt{00}1^5\texttt{0}T \to \texttt{00}1^3 0^5 T \to \texttt{00}1 0^3 1^4 0^2 T \to \texttt{00}1 0^3 1^2 0 T^2 \to \texttt{00}1 0^8 T^2.$$
   By Lemma 1 ($m=8$) and $T$-commutation, the 6th visit gives (with exact same H/C status as $\mathrm{dv}(w)$):
   $$\mathrm{dv}^6(w \mathbin{+\!+} G) = \mathrm{dv}(w) \mathbin{+\!+} G \mathbin{+\!+} T^2.$$

   Two immediate corollaries:
   - **Why `1^n 00` takes $\sim 6^{n/6}$ visits:** Each block of 6 ones in `1^n 00` spawns another layer of $G$ (e.g., `00 1^7 00` divides by 6; `00 1^{13} 00` divides by 36 and leaves `G T^2 G`). Stripping trailing $\{T, G\}$ collapses `1^n 00` from $6^{n/6}$ visits to $\approx \frac{5}{6} n$ visits (`n=60` takes 50 stripped visits).
   - **Non-translated-cycler divergent orbits:** For any $d \ge 1$, starting from $u \mathbin{+\!+} \mathrm{CORE} \mathbin{+\!+} G^d$ produces a divergent orbit of visit period $10 \cdot 6^d$ that grows linearly in $d + 1$ separated zones simultaneously (so its step time per cycle grows linearly and total time is quadratic — no finite translated-cycler rule can match it). For $d = 1$:
     $$u \mathbin{+\!+} \mathrm{CORE} \mathbin{+\!+} G \mathbin{+\!+} T^m \;\xrightarrow{60\text{ visits}}\; u \mathbin{+\!+} 0^3 1^{17} \mathbin{+\!+} \mathrm{CORE} \mathbin{+\!+} G \mathbin{+\!+} T^{m + 20}.$$
     Verified on `CORE ++ G` through 180 visits (3 cycles), and seen naturally from e.g. `1111110000001100111111100` (length 25) and the random word `101101110111111000011110110010000` (length 33).

---

### 3. Path Forward for Deciding AT2

Although `A:[0].*` alone misses AT2's non-halting runs, the regular set
$$\mathcal{R}_{\mathrm{loop}} = \texttt{D:}\;.*\;\texttt{11111100000001000100111}\;(\texttt{00100} \mid \texttt{00111111100})^*\;\texttt{[0]}$$
is **provably non-halting** (by a 3-line structural induction on the tail $S \in (T \mid G)^*$ combining Proposition 1 with the $T$ and $G$ commutation lemmas; every configuration in $\mathcal{R}_{\mathrm{loop}}$ visits $\mathcal{R}_{\mathrm{loop}}$ infinitely often and never halts or enters `A:[0].*`).

Moreover, stripping trailing $T$ and $G$ after each `dv` step is an **exact orbit-equivalence** (preserving `H`, `C`, and divergence), and **no other non-terminating attractor appeared anywhere in large-scale testing** [ran in C]:
- **Exhaustive $L = 1 \dots 20$** (1,048,575 words with leading `1`, checked directly at $L=14..20$ plus your $L \le 12$ and my $L=13$): **0** exceptions; every word reaches `H`, `C`, or `.* CORE` under $\{T, G\}$-stripping.
- **200,000 random words** of lengths $14 \dots 98$ across 4 distributions (uniform, $p=0.25$, $p=0.75$, and run-heavy no-`101`): `H=127295`, `C=39620`, `CORE=33085`, **`CAP=0`** (max 247 stripped visits to H/C, max 182 to `CORE`).
- **14,400 grid words** $1^a 0^b 1^c 0^d$ ($a \le 20, 2 \le b \le 10, c \le 16, d \le 4$): `C=12052`, `CORE=2348`, **`CAP=0`** (max 98 stripped visits).
- **Hill-climbing at $L = 40$** (50 restarts $\times$ 400 bit-flip mutations maximizing stripped visits): **`CAP=0`**, max 136 stripped visits.
- **All 276 1- and 2-bit mutations of `CORE`**: `H=132`, `C=87`, `CORE=57`, **`CAP=0`**.

**Conjecture (open — not yet proved):** Under the $\{T, G\}$-stripped frontier map, every finite word $w$ reaches `H`, `C`, or `.* CORE` in finitely many steps. If true, AT2 is decided by augmenting the closed set with $\mathcal{R}_{\mathrm{loop}}$.

*(One structural observation if you pursue that termination proof: `B1 -> 0RD` is the unique left-to-right transition in AT2, so just like the A member, any infinite non-closed run has a global minimum cell $m \ge 0$ visited **exactly once** — turning `1 -> 0` and leaving `D` at $m+1$ forever after — giving an exact left-record/suffix-isolation property. The reason `CORE` escapes termination is that mid-turns allow a suffix to emit `0^3 1^{17}` to its own left while consuming only `1^6`.)*

---

### Summary of What Was Proved by Hand vs. Verified by Code

- **Proved by hand:**
  - Walk-to-walk macro step rule (§2A).
  - Lemma 1 (`dv(w ++ 0010^m) = dv(w) ++ 00 1^{m-1} 00`, $+2m+6$ steps) for all $w$ and $m \ge 2$, and its corollaries for $T$ and $G$ (§2B–C).
  - Every configuration in $\mathcal{R}_{\mathrm{loop}} = \texttt{D:}.*\,\mathrm{CORE}\,(T\mid G)^*\texttt{[0]}$ diverges without halting or closing (given the finite 976-step check on `CORE` and the 5-visit trace on $G$).
  - Global left-minimum cell $m \ge 0$ is visited at most once in any infinite run (§3).
- **Verified by code (Python & C):**
  - Exact 976-step, 10-visit, `min_pos_read == 0` translated cycler on `CORE`, all 10 phases, and `CORE ++ T^k` ($k=0..3$) and `CORE ++ G` (180 visits).
  - Exhaustive check of all D-words up to $L=13$ (all terminate), $L=14..17$ (all diverging words enter `CORE`), and $\{T, G\}$-stripped exhaustive check for $L=14..20$ (`CAP=0`).
  - Walk-to-walk macro rule vs. `dvmap.py` (3,000 random words, 0 mismatches); Lemma 1 for $m=2..10$ (0 mismatches); $T$ and $G$ commutation exhaustively on all 2,047 words of length $0..10$ (0 mismatches).
  - Stress tests of the $\{T, G\}$-stripped conjecture (200k random words up to $L=98$, 14.4k grid words, 20k hill-climb mutations, 276 `CORE` mutations: 0 exceptions).
