# Prior art since 2025: what's posted outside journals (prior-art lane, 2026-12-28)

What this lane looked for: standard small UTMs at or below the antichain
`(13, 2)`, `(8, 3)`, `(5, 4)`, `(4, 5)`, `(3, 8)`, `(2, 13)`; decidability or
Collatz-like machines in `(4, 2)` (halting from every tape); Rule 110 or any
small CA universal from a finite row on a quiescent background, and Rule 110
guns or converters beyond Martínez et al.'s catalog; Watanabe's 1972 `(7, 3)`.

Marks: **[read]** I opened the source myself; **[summary]** only a search
tool's summary (Gemini via `gaslamp gemini`, Grok via `gaslamp grok`);
**[ran]** simulated here.

## Findings (newest first within each topic)

### Standard UTMs

- **No standard UTM claimed at or below the antichain, or at any cell that
  would move it** (Gemini job `gm-20261228-183850-5ac0`, which says it opened
  esolangs, SE API, bbchallenge wiki and forum, Michel's pages, arXiv,
  Zenodo, OpenAlex, GitHub, HN; Grok job `gk-20261228-183900-68c0` on X).
  **[summary]**, with these checked myself **[read]**:
  - `haskallcurry/UTMs`: last commit `07f5d3c` (2026-12-27 17:37 UTC), the
    one `lean-upstream/` pins; no push since. haskallcurry's other repos
    (`promo`, a fork of qualiascript's Promo language with Busy Beaver
    bounds; `primes`, ...) hold no TMs.
  - esolangs: ais523's contributions through 2026-12-25 hold nothing on
    small UTMs; `Grill Tag`'s 2026-05 edits are a spec typo fix (the `11`
    command appends `01`, PkmnQ/ais523 on `Talk:Grill Tag`); Salpynx's
    `User:Salpynx/2-symbol-tm-conversion` converts ais523's `(2, 14)` to a
    `(107, 2)` by symbol reduction (no record).
  - bbchallenge wiki `Universal Turing Machine` (Elgan65536, 2026-11-20) and
    Wikipedia still list Neary–Woods 2009's antichain `(15,2) ... (2,18)`.
  - Code Golf / CSTheory / CS / MO / Math SE API, 2025–2026: nothing.
- **Michael Schroeder, `U20` and `U21`, `(5, 5)`, standard model, Lean 4**
  **[read]** (U20 paper):
  <https://michaelschroeder.ai/research/U20/U20_Paper.pdf>, Zenodo
  `10.5281/zenodo.23095173`, 2026-10-03; `U21`
  <https://michaelschroeder.ai/research/U21/main.pdf>, Zenodo
  `10.5281/zenodo.22957167`, 2026-09-25. Five states, five symbols, 20
  (U20) / 21 (U21) defined instructions, halting on an undefined pair, blank
  `c`, start `A` at coordinate 0. Claimed "improves on ... Rogozhin and ...
  Neary and Woods which use 22". Not a direct TM-to-TM simulator through a
  tag system: a **direct compiler** driving a queue of unary addresses
  (`b^n X`), empty calls adding offsets, with the program periodically
  re-copied ("refresh") so time is `O((t+1)(n+t+1)^2)`. Dominated by
  `(5, 4)` and `(4, 5)`; on instruction count it ties nothing on our
  antichain (`(4, 5)` has 19 + halt). U20's table (Table 1, symbols
  `g b X c d`, blank `c`):

  | read | A | B | C | D | E |
  |---|---|---|---|---|---|
  | g | bLA | gRA | bLC | gRB | – |
  | b | gLA | gRB | dRE | gRD | gRC |
  | X | cRB | cRB | XRC | cRD | gRA |
  | c | XLA | bLC | XLC | XLC | – |
  | d | bLA | – | bLD | – | – |

  Its §11 also says: "Watanabe reported a 21-rule 7 × 3 machine [the 1972
  IPSJ paper], but Neary and Woods state that they could not locate its
  construction and infer, rather than verify, that it is semiweak [SOFSEM
  2012 survey, §3.1, footnote 3]."
- Adjacent, other models **[summary]**: Yokoyama, *On Small Universal
  Reversible Turing Machines*, arXiv:2611.00153 (2026-10-30), reversible
  TMs, antichain `(3,600) ... (85,2)`, halting decidable for ≤ 2-state RTMs;
  wraitii's `UT6` (esolangs, 2026-11-22), a 6-symbol universal 2-tag system
  halting on exact queue repetition, Lean-verified.

### Watanabe's `(7, 3)` **[read]**

- Neary–Woods's source is Watanabe, 「4記号5状態の万能TURING機械」 (*4-Symbol
  5-State Universal Turing Machine*), 情報処理 13(9):588–592, 1972-09-15,
  open access at <https://ipsj.ixsq.nii.ac.jp/records/8152> (file
  `IPSJ-MGN130904.pdf`, 5 scanned pages; the file server answered 502 for a
  few minutes, then served it). I read all five pages.
- The `(7, 3)` is **not in it**, only cited. Table 1 lists the machines
  with symbols × states ≤ 30 known to Watanabe:

  | symbols | states | instructions | author | source |
  |---|---|---|---|---|
  | 5 | 6 | 28 | 渡辺 茂 (Watanabe) | 情報処理, 1961-05 |
  | 4 | 7 | 27 | M. Minsky | *Computation*, 1967 |
  | 3 | 9 | 26 | 後藤 英一 (Eiichi Goto) | 私信 (private communication), 1966-07 |
  | 3 | 7 | 21 | 渡辺 茂 (Watanabe) | MCB 研究会資料 (MCB study-group handout), 1966-12 |

  So the `(7, 3)` is a December 1966 handout of the "MCB研究会", which
  CiNii knows only as a mechanical-engineering computing group (its
  1960–62 holdings are *機械工学のための計算コード*, "computing codes for
  mechanical engineering", MCB6001–MCB6022; a 1972 *MCB研究会報告書*).
  Nothing of the 1966 handout is indexed online (CiNii, IPSJ); it would
  need a Japanese library request. Also a find: **Goto's `(3, 9)` with 26
  instructions (1966, unpublished)**, 35 years before Kudlek–Rogozhin's
  `(3, 9)`; p. 591's footnote credits Goto with the trick of keeping two
  versions of each dictionary word, one per parity of a count.
- **The 1972 machines are semi-weak by construction**: the tape is a
  dictionary (the simulated machine's table, words `0' 0^α 1^β`) on the left
  and the work area on the right, and p. 589 says the dictionary is
  "further repeated infinitely to the left" (さらにこの配列を無限に左方に
  くりかえしてならべる), because the lookup turns the `0'` marks it passes
  into `0`s and never restores them. The `(6, 4)` (22 instructions, Table
  6) and the `(5, 4)` (18 instructions, Table 7) both work this way. The
  1966 `(7, 3)` is by the same author, the year after his `(6, 5)` paper
  and before this design, so semi-weak is the likely reading (as Neary and
  Woods infer), not a verified one.
- **Nozaki 1969 settles the halting side** **[read]**: A. Nozaki, *On the
  Notion of Universality of Turing Machine*, Kybernetika 5(1):29–43 (received
  1968-06-14), <https://www.kybernetika.cz/content/1969/1/29/paper.pdf>.
  Ref. [5]: "S. Watanabe: A 7-state 3-symbol Universal Turing Machine.
  Mimeographed, 1967" (p. 29 calls it "(W6) There is a UTM having 3 states
  and 7 symbols", states and symbols swapped as in his `(M5)` for Minsky).
  p. 34: "Watanabe omitted the restriction (II) [a bijection between the
  simulator's and the simulated machine's total states] and weakened the
  restriction (I) [the simulator stops exactly when the simulated machine
  stops] so as to admit so-called 'dynamic stops' i.e. some short loops
  which can be easily recognized, instead of the complete stops", and "the
  original definition of Watanabe involves some informalities which I could
  not re-formulate rigorously". With 21 rules on 7 × 3 = 21 pairs the table
  has **no halting entry**, so it signals the end by a recognizable loop.
  In our model (explicit halt) that machine never halts, whatever its
  background; making the dynamic stop a real halt costs an entry it does
  not have. So the `(7, 3)` is not a standard UTM as given, and
  `no-shuttle.md` §5's open item can close: its background is still
  unseen (probably semi-weak, like the 1972 dictionary), but the halt
  alone rules it out. Nozaki's follow-up **[read]**, 「小型の万能TURING機械について」
  (*On Small-size Universal Turing Machines*), 情報処理 14(3):221–222,
  1973-03 (談話室, received 1972-12-08; IPSJ record 8076, file
  `IPSJ-MGN140312.pdf`), says of the 1972 `(5, 4)`: (1) it does not
  handle (directly) the case where the simulated machine halts, and
  (2) it must be given an infinitely long dictionary, periodic in
  content (「周期的な内容ではあるが，無限に長い辞書…を与えなければならない」).
  Both points come from a colleague at Watanabe's own university, three
  months after publication. Nozaki's own machines in the note (4 symbols ×
  3 states with 15 rules on 2 tapes; 2 × 2 with 12 and 3 × 1 with 10 on
  3 tapes; 2 × 1 with 10 on 4 tapes) use Watanabe's normalization (right
  on 0, left on 1) and dynamic stops in a multi-tape model, outside our
  table.
- Its conclusion (§5) argues any dictionary/work-area UTM needs at least 12
  instruction kinds (2 + 4 + 4 + 2) and says whether 18 can be beaten is
  unknown.
- Schroeder's U20 paper (§11) states the same status: "Watanabe reported a
  21-rule 7 × 3 machine ... Neary and Woods ... infer, rather than verify,
  that it is semiweak [SOFSEM 2012 survey, §3.1, footnote 3]".

### `(4, 2)` from every tape

- **Nothing on irreversible `TM(4, 2)` from all tapes, and no Collatz-like
  `(4, 2)` machine with a halt** (Gemini job `gm-20261228-183850-351b`,
  which says it read bbchallenge wiki, all 2025–26 TMBR pages, the forum,
  sligocki.com, Michel's pages to Sept 2026, arXiv, esolangs, SE)
  **[summary]**; bbchallenge wiki `Cryptids` (2026-12-28) has no 4-state
  cryptid **[read]**.
- **Reversible `(4, 2)` decided from all finite IDs, in Lean** **[read]**:
  Tetsuo Yokoyama (Nanzan), `yokoyama-lab/small-machine-zoo`, commit
  `a5f5344` (2026-12-27), release `urtm42-2026-12-27`,
  `docs/four-state-two-symbol-proof.md`. Theorem
  `URTM.Cover.Top.no_URTM42_all`: no deterministic reversible TM (Morita's
  quintuples) with ≤ 4 states and 2 symbols is strictly universal, by
  deciding halting from every finite ID. 4,545,793 normal forms, each with
  a kernel-checked certificate: "a potential, defined through finite
  automata that read the two halves of the tape, that does not increase
  until the machine halts or reaches a situation from which it never halts.
  This bounds the tape." 4,545,599 batched, 174 large ones in parts, 20 by
  annotated *nondeterministic* automata (`Annot.lean`). 13,356 generated
  modules, about 280 build-hours, Lean 4.31.0, `propext`,
  `Classical.choice`, `Quot.sound`. Earlier: arXiv:2611.00153 (≤ 2 states,
  and `(3, 2)`, reversible). A Left to Solve refutation re-encodes it
  (`@kent234535`, PR #394174, 2026-12-28) **[summary]**.
  **[ran]**: of our holes, one of the 282 is reversible in Morita's sense
  (`1LB---_0RC0LB_0RD1RD_1LA1RC`, already taken by a batch) and none of
  the 171 left, so the theorem settles none of ours; the certificate
  shape (automaton potentials on both half-tapes, NFA annotations for the
  hard ones) is the part to compare with our extent/LP certificates.
- **A Collatz-like `(4, 2)` *dynamics* exists, with all 8 entries and no
  halt** **[read]**: the 4-state Beeping/Blanking Busy Beaver champion
  `1RB1LD_1RC1RB_1LC1LA_0RC0RD` (Nick Drozd 2021), analysed by Shawn
  Ligocki, *One Collatz Coincidence*, sligocki.com 2024-09-20 (Racheline
  noticed the link 2024-09-04). With `D(n) = 0^∞ 1^n 0^4 D> 0^∞`:
  `D(3k) → 0^∞ <C 0^∞` (blank tape, then `C0 = 1LC` forever: a
  translated cycler, the "quasihalt"), `D(3k+1) → D(5k+6)`,
  `D(3k+2) → D(5k+7)`, conjugate to the S(5) champion's map (Michel's
  `(5, 2)` Collatz-like behaviour) and to S(2,4)'s. **[ran]**
  (`scratchpad .../priorart/sim/bbb4.py`, n = 1..39): every round uses all
  eight entries (`A0` and `B0` once each), and the exit uses only `A1 C0
  C1 D0 D1`, a subset. So no single entry can become the halt without
  halting every round or leaving the exit unchanged: this machine is not
  a halting Collatz-like `(4, 2)` machine, and the halt costs exactly the
  entry it would need. Same "one entry short" shape as the universality
  side.
- Other: John Carrino's `Coq-BBB4` proves BBB(4) = 32,779,478 (blank tape);
  Mira's six-state "Stair unary halter" halts on every unary input with
  totality unprovable in PA (`Mira-Cult/math`, 2026-12); Mira's Collatz
  evaluator has 12 states; the 14–23-state "weak Collatz" machines
  (calr3/tinycryptids, google-deepmind/cryptids) are counterexample
  searchers from blank, not input simulators. None touches a cell.

### Rule 110 and small CAs from finite rows

- **No finite-row universality for Rule 110 or any elementary CA, and no
  Rule 110 gun beyond Cook's `(77, −20)`** (Gemini job
  `gm-20261228-183850-7094`) **[summary]**, with GitHub checked myself
  **[read]**: every 2026 Lean formalization (avocardio/rule110-universal,
  Sio-MLST/left-life, novaspivack/rule110-lean, discontinued 2026-12-27),
  Txoka/rule110-busy-beaver (halting on Cook's word `01101001101000` from
  `(L, C, R)` with periodic tails), koutefra/Rule110GliderLab (Martínez's
  365 phase words and Cook's one gun) and barahudcova/Rule110Simulator use
  Cook's periodic backgrounds. esolangs W110 (rev 2026-09-10) still says
  "not known to be Turing-complete starting from a finitely initialized
  pattern".
- Nearest to the rule110 lanes **[summary]**: Castronuovo, Dennunzio,
  Margara, arXiv:2610.34096 (2026-10-25), Boolean functions in the orbits
  of finite seeds `1 0^(j−1) abc` on a 0 background; their Question 5.8
  asks for a finite context whose 0/1 evolutions differ by a single fixed
  glider (with a bounded-program Cook construction that would give
  functional completeness), and a random search over 400 contexts of
  length 60 found none. Hajizadeh–Lawrence's Boulder Dash repo
  (arXiv:2612.35115) notes that of ether spacings 1..6 around Martínez's
  triple collision `D1 + C1 + Ebar`, only `(1, 1)` and `(4, 5)` build
  Cook's gun.
- Smallest 1D CA universal from a finite configuration on a quiescent
  background is still Margenstern 2013 (11 states strongly universal, 9
  with undecidable halting); Lindgren–Nordahl's 7-state one needs a
  periodic background **[summary]**.

### X (Grok, `gk-20261228-183900-68c0`) **[summary]**

- Every new-machine claim on X since 2025 is in the a9 / haskallcurry /
  Madison threads of 2026-12-25..27, all already in the repo. Madison
  (2026-12-27): "i personally feel like (6,2) is def possible" (no
  machine). Nothing from ais523, bbchallenge, Ligocki, mxdys on small UTMs.
- Mira (`@_Mira___Mira_`, 2026-12-06): "This 6-state Turing Machine halts
  on every unary input, but Peano Arithmetic cannot prove this", with
  machines for 2–5 symbols promised (not checked yet).
- avocardio/rule110-universal (2026-12-28, `@conv4d`): a Lean 4 proof of
  Cook's theorem (periodic backgrounds, not finite rows).

## Log

- 2026-12-28: started. Read STATUS, README, `no-shuttle.md` §5,
  `7x3-variants.md` §7, `rule110-cook.md` literature log (the Gemini scan of
  job `gm-20261228-173712-4ec7` already covered Rule 110 literature to 2025).
