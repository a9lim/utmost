# Rule 110 from finite rows: where the program comes from

Started 2026-12-28. Lane: in a finite-row Rule 110 construction for
`R110.Universal R110.eventD`, where does the program (Cook's appendant
table, or whatever replaces it) come from? Cook's layout needs two endless
supplies, ossifiers from the left and the table from the right; a finite
row has one engine (the left front, a fixed `A^5` stream or nothing), a
passive wall, and finitely many copies of anything. This lane looks for a
layout in which the program needs only finitely many copies (made by the
computation, or read from a region it revisits), an exact obstruction, or a
published construction. Background: [`rule110-cook.md`](rule110-cook.md),
[`rule110-left.md`](rule110-left.md), [`rule110-wall.md`](rule110-wall.md),
[`rule110-swap.md`](rule110-swap.md), [`rule110-engine.md`](rule110-engine.md),
[`rule110-eventd.md`](rule110-eventd.md); sibling `rule110-source.md`
(single-`A` sources, class arithmetic `phi mod 84`).

Scripts: [`scripts/rule110/program/`](scripts/rule110/program/) (they import
the swap lane's `st.py`, `catalog.py`).
Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**, **[dead]**.

## Log (appended as work proceeds)

- Read the sibling notes above, `R110.lean` (`Universal`, `Valid`),
  `R110D63.lean` (`eventD`), and the swap lane's `st.py`/`catalog.py`.
- Literature check started through Gemini (prompt in the scratchpad; result
  below when it lands).
- **Every crossing pushes a `C` right [ran]** (`swap/cat_run.py
  C1,C2,C3 Ebar,F,E1,E2,E3`, 0.2 s). The crossings that exist and the
  displacement of the `C` (canonical mod `(7, 0)`): `Ebar/C1` +7 or +13,
  `Ebar/C2` +7, `F/C1` +15, `F/C2` +13; `C3` is crossed by nothing. The
  one reaction that keeps a `C` and moves it left is `C2 + E3 -> Bbar F C2
  A4` (`C2` at `(3, -15)`), which is not a crossing: it reflects an `A^4`
  to the right and sends `Bbar F` on to the left. Right-movers cross no `C`
  (wall lane). So a program kept in place as `C`s can be read by crossings,
  but each read moves it at least 7 cells toward the wall, and a program
  read without bound walks into the wall. Reads that consume and rebuild a
  `C` (the `C2` loop's turn) put the rebuilt `C` at a fixed offset from the
  `A` that rebuilt it (source lane: one class per collision), which erases
  the stored phase. Kept in place, a program is read finitely often, or
  rebuilt from the stream with its own content lost.
- Other partial mirrors in the same run, all consuming or changing the `C`:
  `C2 + E1 -> Ebar C1 A`, `C1 + E1 -> Ebar F A`, `C3 + E1 -> G1 A`,
  `C1 + Ebar -> A^5` (`A~w2`), `C1 + Ebar -> B B A`, `C2 + E2 -> Ebar C1`,
  `C1 + E2 -> Ebar F`, `C3 + E3 -> Ebar D1`.
- **Literature check (Gemini `gm-20261228-224942-ae92`; Gemini says it
  opened each source named here, I have not re-read them) [read by
  Gemini].** Open in both directions as of today: no construction from a
  finite row on 0s, no impossibility or decidability result. Points that
  add to the earlier scans: Cotler–Hongler–Hudcová's "locally universal"
  Rule 110 (arXiv:2510.08342 Thm 2.4) still embeds Cook's two periodic
  backgrounds (App. D.3, Lemma D.23). Delvenne's survey ("What is a
  universal computing machine?", p. 4) asserts in passing, with no proof,
  that Rule 110 is not universal "for finite states"; nothing backs it.
  Rule 54 (not known universal at all) does have a stationary period-32
  gun (Martínez–Adamatzky–McIntosh 2014, arXiv:1410.3096); Rule 110 has
  only Cook's gun and the `gun_n` dressings. Martínez et al. 2006 (IJUC,
  Fig. 29, seen through a GitHub lab's citation, not opened) has a `G`
  duplication fed by a periodic `(Bbar, 2B)` fuel stream. The template for
  going from weak to strong universality in 1D signal machines
  (Durand-Lose 2011, TCS, §2.3) is a signal bouncing between two walls that
  emits the next signal of the sequence at each bounce: a reflector pair.
  Steiglitz's soliton universality needs no internal mirrors but uses
  time-gated input beams. Margenstern 2013's 11-state CA is strongly
  universal by adding states, which is not an option here.
- **A driven plug is not a reflector [ran]** (`program/reflect_survey.py
  4 100 300 12000 Ebar,E1,E2,E3,F,B,G1 400,470,540`, 50 s; class `k = 4`
  single-`A` train, spacing 100, plugged by a `C2`; the left-mover at every
  phase and three distances). No run emits a right-mover. The plug
  survives the hit (right side still dark) in 32/90 `Ebar`, 7/45 `E1`,
  8/45 `E2`, 9/45 `E3`, 82/108 `F`, 7/12 `B`, 59/126 `G1` runs, and is
  killed in most of the rest (the debris leaves right as `A^n` and the
  train flows). So the self-repair of eaters (any slow debris becomes the
  eater again) makes a plug a reusable absorber of left-movers, but not a
  mirror.
- **Two tokens in one train [ran]** (`program/tokens.py`). Two `C2`s fed by
  a leaking-class single-`A` train (`k = 2` or `3`, spacing about 100) form
  a bound pair of `E`-family tokens that absorbs the whole train and
  recedes at about 0.30 (`k = 3`) or 0.26 (`k = 2`). Their separation is
  set by the starting gap (`k = 3`: gaps 60, 200, 300, 500, 800 give 245,
  449, 594, 883, 1329) and drifts by a few percent per 10^4 steps.
- **Ebars ride on Cook's gun at the distance they were put [ran]**
  (`program/gunescort.py`, `program/gunarr.py`; the gun from Martínez et
  al.'s `gun(A, f1_1)` via the wall lane's `compose`, a front lead longer
  than the run, the wall far right). An `Ebar` placed to the right of the
  gun is faster than it (`4/15` against `20/77`), but every gun `A` crosses
  it and delays it, and it locks into the gun's frame: with one `Ebar` at
  starting gaps 100, 200, 400, 800 its distance from the gun settles at
  about 245, 476, 557, 940 and stays within ±10 for 30,000 steps. Three
  `Ebar`s at once (`gunarr.py 200000 20000 11:200 0:300 3:300`, 12 s) sit
  at 452 ± 7, 680 ± 6 and 1,288 ± 12 from the gun for 200,000 steps (the
  gun moved 52,000 cells), each independently. This is the mechanism of
  Martínez et al.'s `gun_n` (the escort is "repeatedly phase-shifted
  rightward by the gun's A's", per Gemini's reading), but at a distance:
  the escorts do not dock, and their distances are free (quantized) data.
  So a finite row can carry a payload of `E`-family material that moves
  with a perpetual engine for ever and is crossed by one engine `A` every 77
  steps: a program store that neither drifts nor leaves.
- **Lock points [ran]** (`program/locks.py 30000 100 1500 7 0`, 51 s,
  `out_locks_j0.txt`). One `Ebar` at phase 0, starting gaps 100–1,500 in
  steps of 7: every run locks. Blocks of 14 starting gaps (one ether
  period) go to the same lock, and the locks are a discrete set repeating
  every about 139 cells: 218, 251, 273, 310, 335, 353, 390, 414, 447, 475,
  490, 530, 556, 583, 612, 630, ... (five per period). Between locks an
  `Ebar` drifts, in either direction, to a nearby lock within about 10^4
  steps (gap 104 goes out to 332). Two escorts coexist when they end at
  least about 50 cells apart; at starting separations 14 and 28 they often
  annihilate (`gunarr.py 40000 10000 0:300 j:g`).
- **The gun frame freezes [ran]** (`program/lockcycle.py`). After settling,
  the window holding the gun and its payload repeats exactly every 2 gun
  periods (154 steps, shift −40) for one escort at six different locks, for
  three escorts and for five. So the `A`s that leave the payload form a
  period-2 stream whatever the payload holds: each `A` crosses every escort
  and carries one function of the whole content. Mixed junk payloads
  become locked `Ebar`s within 30,000 steps: `C2 F Ebar C1` (150 apart)
  three escorts, `E2 D1 G1` (200 apart) two, `C3 E1 Ebar Ebar` two; the
  stream turns `C`, `F`, `D` into `Ebar`s (`A + C2 -> C1 -> F -> Ebar`,
  `A + D -> C2`), and some pairs annihilate. (A first version of this
  line said they collapse to one escort; that run passed the payload as a
  single zsh word, so it held one `Ebar`.)
- **No single-glider mover in the gun's stream [ran]** (`gunarr.py` with
  `G1` at six phases; `movers.py 50000 Ebar,Ebar 0,5,...,25 14,...,42`,
  21 s, `out_movers_EE.txt`). `A + G1` has one crossing class of nine
  (`A + G1 -> G1 A`, `swap/cat_run.py A G1,Bbar,B`), but in the gun's
  stream a `G1` ends as one or two locked `Ebar`s or nothing. `Ebar`
  pairs 14–42 apart end locked (some 34–60 apart, which the defect finder
  sometimes fails to separate) or annihilated; none moves relative to the
  gun. `A + B` annihilate, `A + Bbar -> B~w10`. With the catalog rows
  above (`C`, `F`, `D`, `E^n` all turned into `Ebar`s by `A`s), every
  single glider in the gun's stream either locks, becomes `Ebar`s that
  lock, or dies.
