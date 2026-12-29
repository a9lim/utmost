# Consult with neon (Gemini) on AT2, follow-up: the 101-free world (2026-12-29)

Prompt: `prompt2.md` in the session scratchpad (the learnt set is "no 1 0 1 left of the head"; the floor reduction; conjecture (**)). Reply verbatim below; its scripts are in `../at2/neon/`.

**Summary of findings:**

1. **Part (a) is solved explicitly.** The frontier language $\mathcal{F}_{\mathrm{loop}} = \Sigma^* \cdot \mathcal{C} \cdot (T \mid G_0 \mid \dots \mid G_5)^*$ (where $\mathcal{C}$ is the 10 frontier phases of `CORE` and $G_0, \dots, G_5$ are the 6 frontier phases of $G$) is **exactly forward-closed under `dv`** (220-state minimal frontier DFA), and its **single-step TM closure** is an explicit, exhaustively verified, halt-free Mitm (549 L-states $\times$ 304 R-states, 4,430 marked classes, `dL[0][0] = dR[0][0] = 0`) holding `D: u CORE (T|G)* [0]` for *arbitrary* `u` including `101`s — built and verified in [build_mitm.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/build_mitm.py).
2. **Part (b) — exact decomposition + sharp isolation of what's proved vs. open.** The last bit of $w$ is an **exact invariant** of `dv` (`0`-ending $\to$ `...00`, `1`-ending $\to$ `...1`), which splits `101`-free dynamics cleanly into two worlds:
   - **`0`-ending world [proved by hand, verified in [macro_101free.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/macro_101free.py)]:** `dv` is completely governed by 4 exact rules (including Lemma 1 extended down to **$m = 1$**: `dv(w ++ 0010) = dv(w) ++ 0000`) plus an exact mod-6 collapse table for `X ++ 00 1^r 00` modulo `{T, G}`. Under the induced big-step map `bigstep_0end`, the stripped-zeros prefix length $|U(w)|$ **strictly decreases** in *every* case except one (`V 00 1 0^t` with $V$ ending in `1` and $t \equiv 4, 0 \pmod 6$, where $|U|$ rises by $+1$). In particular, the entire sub-world $\mathcal{S}_3$ (all gaps $\ge 3$, ending in `0`) is **proved to reach the edge** in 10 lines by induction on $|U(w)|$.
   - **What remains open for a full proof of (**):** No counterexample was found; the entire gap narrows to two concrete, empirically ultra-tight claims about `1`-ending `101`-free words:
     - **(O1 — `1`-ending world, raw `dv`, zero `{T, G}` stripping):** Every `1`-ending `101`-free word reaches `E` or `.* CORE`. Empirically it seems to happen in a **uniformly bounded** number of visits ($\le 37$ across $>10^6$ words, exhaustive $L \le 24$ gives `max_E = 24`, `max_CORE = 34`), yet a single `dv` visit is *not* finite-state (`1^10 (0011001)^k` takes $\Theta(k^2)$ steps in one visit).
     - **(O2 — the single $+1$ subcase of `bigstep_0end`):** In `V 00 1 0^t -> dv^2(V) 0^{4 or 7}` ($V$ ending in `1`), $|U|$ never grows unboundedly (empirically $\max(|U(w_k)| - |U(w_0)|) \le 4$ and at most 4 consecutive $+1$ steps across 250,000 hill-climb mutations up to $L=100$).

---

### 1. Part (a): Exact Forward-Closed Regular Set (Frontier DFA + Single-Step Mitm)

Let:
- $\mathcal{C} = \{\mathrm{CORE}_0, \dots, \mathrm{CORE}_9\}$ be the 10 frontier words of the 976-step cycle starting from $\mathrm{CORE}_0 = \texttt{11111100000001000100111}$ (lengths 23..41).
- $T = \texttt{00100}$, and $G_0, \dots, G_5$ be the 6 frontier phases of $G$:
  $$G_0 = \texttt{00}1^7\texttt{00},\; G_1 = \texttt{00}1^5\texttt{0},\; G_2 = \texttt{00}1^3 0^5,\; G_3 = \texttt{00}1 0^3 1^4 0^2,\; G_4 = \texttt{00}1 0^3 1^2\texttt{0},\; G_5 = \texttt{00}1 0^8.$$

**Proposition 1 (Frontier closure) [proved by hand, checked in [macro_101free.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/macro_101free.py)].**
The regular language
$$\mathcal{F}_{\mathrm{loop}} = \Sigma^* \cdot \mathcal{C} \cdot (T \mid G_0 \mid G_1 \mid G_2 \mid G_3 \mid G_4 \mid G_5)^*$$
(minimal DFA: **220 states**) is **exact forward-closed under `dv`**, never halts, and never touches any cell left of $\mathcal{C}$.

*Proof.* By induction on the number of tail blocks in $(T \mid G_0 \mid \dots \mid G_5)^*$:
- Empty tail: $\mathrm{dv}(u\,\mathrm{CORE}_i) = u'\,\mathrm{CORE}_{(i+1)\bmod 10}$ (finite 976-step check; `min_pos_read == 0`).
- Trailing $T$: $\mathrm{dv}(v\,T) = \mathrm{dv}(v)\,T$ (Lemma 1, $m=2$).
- Trailing $G_j$ ($j \in \{0..4\}$): $\mathrm{dv}(v\,G_0) = v\,G_1\,T$, $\mathrm{dv}(v\,G_1) = v\,G_2$, $\mathrm{dv}(v\,G_2) = v\,G_3$, $\mathrm{dv}(v\,G_3) = v\,G_4\,T$, $\mathrm{dv}(v\,G_4) = v\,G_5$ (finite checks; none reads left of $G_j[0]$).
- Trailing $G_5 = \texttt{00}1 0^8$: $\mathrm{dv}(v\,G_5) = \mathrm{dv}(v)\,G_0$ (Lemma 1, $m=8$). $\square$

**Proposition 2 (Single-step Mitm closure) [constructed & exhaustively verified in [build_mitm.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/build_mitm.py)].**
Running queue-based greatest fixed point + forward reachability from $\mathcal{F}_{\mathrm{loop}}$ + alternating Moore minimization produces a Mitm `(mdL, mdR, mreach)` in the exact format of [sim.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/sim.py):
- **549** L-DFA states (`dL[0][0] == 0`), **304** R-DFA states (`dR[0][0] == 0`), **4,430** marked classes (out of $1{,}335{,}168$).
- Independently verified exhaustively over all 4,430 marked classes: **0** halting (`C1`) classes marked, **100%** closed under single TM transitions (both L and R moves over all predecessor DFA states), and marks `D: u ph tail [0]` for arbitrary left context `u` (including `101`, `10101`, `110100101`) and all `ph` $\in \mathcal{C}$, `tail` $\in \{T, G_0, \dots, G_5\}^*$.

*(Note: if you only need a Mitm for `u ++ CORE` to cover the floor reduction, the frontier-level closure Proposition 1 is even simpler to prove directly in Lean without the 549$\times$304 table.)*

---

### 2. Macro Structure of the 101-Free Dynamics

#### A. Exact Last-Bit Invariant [proved by hand; 0/3,000 mismatches in [macro_101free.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/macro_101free.py)]

For *every* word $w$ (whenever `dv(w)` returns `'V'`):
- **If $w$ ends in `0`:** the initial walk flips $w[n-1] = 0 \to 1$, so `D` never hits `0 0` at $(n-1, n)$; the sweep enters cell $n$ in state `D` on `0 1`, rewriting it to `0 0`. Thus **`dv(w)` ends in `00`**.
- **If $w$ ends in `1`:** the initial walk writes `0` at $n-1$, so the first right sweep to $n-1$ hits `0 0` at $(n-1, n)$ and writes `1` at $n$, making `[n, n+1] = 1 1`; the final exit to $n+2$ must read `1` at $n+1$ in state `D` and leave it `1`. Thus **`dv(w)` ends in `1`**.

Consequently, **`1`-ending words never end in `T` or `G`**, so `{T, G}`-stripping is the identity on the `1`-ending world.

#### B. Complete 4-Rule Specification of `dv` on `0`-Ending 101-Free Words [proved by hand; 0/3,000 mismatches]

Lemma 1 extends down to **$m = 1$** (`dv(w ++ 0010) = dv(w) ++ 0000`, $+8$ steps on `'V'`, $+4$ steps on `'E'`; verified exhaustively on all 2,047 words of length $0 \dots 10$, 0 mismatches).

Every `0`-ending `101`-free word has the form $w = U\,0^t$ ($t \ge 1$, $U$ empty or ending in `1`), and `dv(w)` is completely specified by four exhaustive cases:
1. $U = \varepsilon$ (`0^t`), $U = \texttt{1}$ (`1 0^t`), or $U = \texttt{01}$ (`0 1 0^t`): reaches the edge `'E'` in states `A`, `B`, `C` respectively. *(Minor note on the floor reduction: if `x` is allowed to have a leading `0`, `0 1 0^t` hits cell `-1` in state `C`, which in `u 101 x` reads the floor's right `1` and halts.)*
2. $U = V\,\texttt{11}$:
   $$\mathrm{dv}(V\,\texttt{11}\,0^t) = V\,0^3\,1^{t-1}\,0^2 = (V\,0) \mathbin{+\!+} \texttt{00}\,1^{t-1}\,\texttt{00} \qquad (t \ge 1).$$
3. $U = V\,\texttt{001}$ (forced whenever $|U| \ge 3$ and $U$ ends in `01`, by `101`-freeness):
   $$\mathrm{dv}(V\,\texttt{001}\,0^t) = \mathrm{dv}(V) \mathbin{+\!+} \texttt{00}\,1^{t-1}\,\texttt{00} \qquad (t \ge 1).$$

#### C. Exact Mod-6 Collapse of Right Blocks `X ++ 00 1^r 00` Modulo `{T, G}` [proved by hand; 0/1,050 mismatches]

For *every* prefix $X \in \{0,1\}^*$ and every $s \ge 6$, five `{T, G}`-stripped visits (never reading $X$) reduce $s$ by 6:
$$X\,1^s\,0 \;\xrightarrow{1}\; X\,1^{s-2}\,0^5 \;\xrightarrow{1}\; X\,1^{s-4}\,0^3\,1^4\,0^2 \;\xrightarrow{1}\; X\,1^{s-4}\,0^3\,1^2\,0\;[T] \;\xrightarrow{1}\; X\,1^{s-4}\,0^8 \;\xrightarrow{1}\; X\,1^{s-6}\,0\;[G].$$
Starting from $X \mathbin{+\!+} \texttt{00}\,1^r\,\texttt{00}$ ($r \ge 2$ gives $X\,\texttt{00}\,1^{r-2}\,0\;[T]$ in 1 visit) and evaluating the 6 residues $s \in \{0..5\}$ yields an **exact table** for every $r \ge 0$ (in at most $5\lfloor r/6 \rfloor + 6$ stripped visits, never reading $X$ except on the final delegation):

| $r$ | `{T, G}`-stripped result of $X \mathbin{+\!+} \texttt{00}\,1^r\,\texttt{00}$ |
|---|---|
| $r = 0$ | $X\,0^4$ |
| $r \in \{1, 7\}$ | $X$ (immediate strip of $T$ / $G$) |
| $r \equiv 1 \pmod 6,\; r \ge 13$ | $\mathrm{dv}(X)$ (delegates via $0010^8$, strips $G$) |
| $r \equiv 2 \pmod 6$ | $X\,0^3$ |
| $r \equiv 3 \pmod 6$ | $\mathrm{dv}(X)\,0^4$ |
| $r \equiv 4 \pmod 6$ | $X\,0^7$ |
| $r \equiv 5 \pmod 6$ | $\mathrm{dv}(X)\,0^7$ |
| $r \equiv 0 \pmod 6,\; r \ge 6$ | $X\,0^{10}$ |

#### D. The Induced Big-Step Recursion `bigstep_0end` and $|U(w)|$ Bounds [proved by hand; 0/1,000 orbit mismatches]

Combining §§2B–C gives `bigstep_0end(w)` on `0`-ending `101`-free words $w = U\,0^t$ ($t \ge 1$, leading `0`s and trailing `{T, G}` stripped). Crucially, for *every* `0`-ending `101`-free word $w'$, $|\mathrm{dv}(w')| = |w'| + 2$ and $\mathrm{dv}(w')$ ends in `00`, so
$$|U(\mathrm{dv}(w'))| \le |w'|,$$
whereas for `1`-ending $V$, $|U(\mathrm{dv}(V))| = |\mathrm{dv}(V)| = |V| + 2$.

Checking every case of `bigstep_0end(U 0^t)` (where $|U|$ is the length of $U$, i.e. $w$ with trailing zeros stripped):

1. **$U = V\,\texttt{11}$** ($|U| = |V| + 2$): applies the table to $(X, r) = (V\,0,\; t-1)$.
   - $t$ odd or $t \in \{2, 8\}$: output $V\,0^{t'}$, so **$|U'| \le |V| = |U| - 2$**.
   - $t$ even, $t \notin \{2, 8\}$: output $\mathrm{dv}(V\,0)\,0^c$ ($c \in \{0, 4, 7\}$), so **$|U'| \le |V\,0| = |U| - 1$**.
2. **$U = V\,\texttt{001}$ with $V$ ending in `0`** (gap $\ge 3$; $|V| = |U| - 3$):
   - $t = 2$: strips $T$ to $V$, so **$|U'| \le |U| - 4$**.
   - $t = 8$ or $t$ odd: output $\mathrm{dv}(V)\,0^c$, so **$|U'| \le |V| = |U| - 3$**.
   - $t$ even, $t \notin \{2, 8\}$: output $\mathrm{dv}^2(V)\,0^c$, so **$|U'| \le |\mathrm{dv}(V)| = |V| + 2 = |U| - 1$**.
3. **$U = V\,\texttt{001}$ with $V$ ending in `1`** (gap $= 2$; $|V| = |U| - 3$):
   - $t \equiv 2 \pmod 6$: exits **permanently** to the `1`-ending world ($V$ for $t=2$, $\mathrm{dv}(V)$ for $t=8$, $\mathrm{dv}^2(V)$ for $t \ge 14$).
   - $t$ odd: output $\mathrm{dv}(V)\,0^c$, so **$|U'| = |V| + 2 = |U| - 1$**.
   - **$t \equiv 4, 0 \pmod 6$ (Subcase 5d — the *sole* non-decreasing case):** output $\mathrm{dv}^2(V)\,0^c$ ($c = 4$ if $t \equiv 4$, $c = 7$ if $t \equiv 0$), where **$|U'| = |V| + 4 = |U| + 1$**.

**Immediate Theorem ($\mathcal{S}_3$ terminates) [proved by hand, checked on 20,970 big steps].**
Let $\mathcal{S}_3$ be the set of `0`-ending `101`-free words whose gaps are all $\ge 3$. Cases 1–2 preserve $\mathcal{S}_3$ (Rule 2 creates `0^3`, and in Case 2 `dv(V)` ends in `00` so `dv(V) ++ 00` creates `0^4`) and strictly decrease $|U(w)|$ at every big step. Hence every $w \in \mathcal{S}_3$ reaches `'E'` in at most $|U(w)|$ big steps. $\square$

---

### 3. Status of (**) — What Remains Open, Why It's Subtle, and Empirical Evidence

The conjecture (**) reduces cleanly to two remaining lemmas:

- **(O1) The `1`-ending world (raw `dv`, no `{T, G}` stripping):** *Every `1`-ending `101`-free word reaches `'E'` or `.* CORE`.*
- **(O2) Subcase 5d of `bigstep_0end`:** *Iterating `bigstep_0end` from a `0`-ending `101`-free word cannot stay in `0`-ending forever (i.e., Subcase 5d's $+1$ cannot compensate for the drops in Cases 1–3 indefinitely).*

#### What we observed about (O1) [ran in Python/C]
- **Strong synchronization into `CORE`'s 10-phase tail:** Across all 5,842 exhaustive $L=18$ `1`-ending `101`-free words, the number of distinct surviving 14-bit tails drops monotonically: 398 ($v=1$) $\to$ 125 ($v=2$) $\to$ 34 ($v=4$) $\to$ 11 ($v=10$) $\to$ 7 ($v=14$, all phases of `CORE`) $\to$ 0 ($v=31$). Across 20,000 random words, by $v=25$ only 8 tails survive (all phases of `CORE`), and by $v=33$ only 1 tail survives (`11 02 12 03 12 02 11`, phase 9 of `CORE`, which on the next visit must either hit `E` or hit `.* CORE`).
- **Exhaustive $L = 1 \dots 24$** (~400,000 `1`-ending `101`-free words): **0** caps; `max_E = 24` (flat from $L=17$ to $L=24$), `max_CORE = 34` (flat from $L=19$ to $L=24$).
- **200,000 random `1`-ending `101`-free words** ($L \le 200$): `E=24,592`, `CORE=175,408`, `CAP=0`, `max_E=24`, `max_CORE=34`.
- **2,000 random periodic words $P^k S$** ($k=8$ vs $k=16$): **0** words grew with $k$ or reached $v \ge 35$.
- **Simulated annealing** (300 restarts $\times$ 1,500 flip/insert/delete mutations up to $L=120$): reached at most **$v = 37$** (`L=118`, a 1-step preimage of the $v=36$ transient into the same 22-visit funnel to `CORE`).
- **Why (O1) is not trivial to prove by a finite transducer:** A single `dv` visit on `1`-ending words is **not** a finite-state transducer — `1^10 (0011001)^k` takes $\Theta(k^2)$ steps in its *first* `dv` visit (160 visits to a single cell at $k=20$) and produces `12 03 12 03 (11 03)^{k-2} 13 03 11 02 1^{3k+1}`, which then hits `CORE` in 28 more visits (29 total for all $k \ge 2$). Note also `1^n` ($n \ge 16$) hits `CORE` in 28 visits; `1^2 0^h 1` ($h \ge 17$) hits `CORE` in 7 visits (`V' 1^2 0^h 1 -> V' 0^3 1^{h-5} 0^3 1 0^2 1`, exact by hand for $h \ge 5$).

#### What we observed about (O2) [ran in Python/C]
- Across **500 restarts $\times$ 500 mutations** (250,000 hill-climb evaluations at $L = 40 \dots 100$) specifically maximizing $\max_k(|U(w_k)| - |U(w_0)|)$ in `bigstep_0end`:
  - **Max $|U|$ gain above start = `4`**, **max consecutive $+1$ steps = `4`** (`CAP = 0`).
- Testing the pure Subcase-5d chain operator $V \mapsto \mathrm{dv}^2(V)[:-3]$ (while $\mathrm{dv}^2(V)$ ends in `001`) on 30,000 random `1`-ending words gave max chain length **3** (and $\le 3$ across all 10 phases of `CORE`), and when the chain breaks at `... 00 1^3 0^4`, the next big step produces `dv(V') 0^8`, whose `0^8` then either strips to `1`-ending or drops $|U|$ by $\ge 2$.
- Overall `{T, G}`-stripped visits on `0`-ending `101`-free words scale linearly in $L$: hill-climbing at $L = 20, 30, 40, 60$ peaks at $v = 49, 104, 133, 209$ ($\approx 3.5 L$).

#### Possible proof angle for Lean
If you want to push (O1) and (O2) to a Lean proof:
- Because `B1 -> 0RD` is the unique left-to-right turn in AT2, any infinite non-edge-reaching run has a global minimum cell $m \ge 0$ visited **exactly once** (`1 -> 0`), after which the run lives strictly on $[m+1, \infty)$ as a standalone `101`-free suffix (and cannot come from a mid-turn-free `0`-ending step since that leaves a suffix in $\mathcal{S}_3$, which we proved reaches its edge).
- For (O1), the fact that every surviving `1`-ending orbit appears to fall into `CORE`'s 10-phase tail within $\sim 25$ visits — despite `dv` not being finite-state — suggests trying to learn a **rank on the `1`-ending sub-machine** over `A:[0].* ∪ Mitm(CORE)` (since `1`-ending words don't need $T$ or $G$ at all, the `CORE`-only Mitm is smaller than the full `CORE (T|G)*` Mitm!).

---

### Scripts Written to Workspace (Runnable to Reproduce All Checks)

- [build_mitm.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/build_mitm.py): constructs, minimizes, and exhaustively verifies the 549$\times$304 forward-closed Mitm covering `D: .* CORE (T|G0..G5)* [0]` with arbitrary left context (including `101`s).
- [macro_101free.py](file:///private/tmp/claude-501/s/108434598446/scratchpad/consult-AT2/macro_101free.py): verifies the last-bit invariant (0/3,000), 4-rule `dv_0end_rule` vs `fm.dv` (0/3,000), `bigstep_0end` vs stripped `fm.dv` (0/1,000), strict $|U|$ decrease on $\mathcal{S}_3$ (0/20,970 big steps), and builds the 220-state minimal frontier DFA for $\mathcal{F}_{\mathrm{loop}}$.
