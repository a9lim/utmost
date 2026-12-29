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

## Where it stands (2026-12-28)

**Literature [read by Gemini, `gm-20261228-224942-ae92`].** Open both
ways: no construction from a finite row on 0s, no impossibility or
decidability result, in anything through December 2026. The 1D
signal-machine template for going from periodic to finite initial data
(Durand-Lose 2011, §2.3) is a signal bouncing between two walls that emits
the next symbol of the sequence at each bounce. Details in the log.

**Where a program can be kept, and what reads it.**

1. *In place, as `C`s.* Every crossing of a `C` by a left-mover pushes it
   right by at least 7 cells (`Ebar/C1` +7 or +13, `Ebar/C2` +7, `F/C1`
   +15, `F/C2` +13; `C3` is crossed by nothing), and no right-mover
   crosses any `C`. A program kept as `C`s and read by crossings walks
   toward the wall, so it is read finitely often; reads that consume and
   rebuild a `C` put the new one at a fixed offset from the `A` that made
   it, which erases what it held. **[ran, catalog level]**
2. *In flight.* Left at `E` speed it overtakes every converter of the
   front's stream found so far (`E3` at 0.085, `E5` at 0.139) and dies in
   the raw `A^5` stream, which destroys an `Ebar` at every phase (Cook
   lane); right-moving material dies at the wall. **[hand, from sibling
   results]**
3. *On Cook's gun.* An `Ebar` behind the gun is crossed by every gun `A`
   and locks into the gun's frame at a distance fixed by where it was put:
   one, three or five escorts hold their distances (±12 cells) for 200,000
   steps; the locks are a discrete set, about five per 139 cells, and
   escorts coexist 50 or more cells apart. Junk in the gun's stream (`C`,
   `F`, `D`, `E^n`, `G1`) is turned into `Ebar`s that lock. A finite row
   can therefore carry a program for ever, on its one known moving
   engine. It works because the gun's speed, `20/77`, is within 3% of
   `4/15`. **[ran]**

**Why the gun-borne program is not yet a table.** The gun frame freezes:
gun plus payload repeats exactly every two gun periods (154 steps) once
settled, for every payload tried (single escorts at six locks, three and
five escorts, 1,200 random two- and three-object composites from eleven
glider types, `cycscan.py`), so the `A`s leaving it form a period-2
stream whatever the payload holds. Inside the stream nothing moves
relative to the gun: every single glider locks, becomes `Ebar`s that
lock, or dies; `Ebar` pairs lock or annihilate; a `C` downstream of
escorts becomes one too (2,268 of 2,268, `plugscan.py`). **[ran]**

What this does and doesn't show (sharpened by the adversarial read in the
log). In general, a finite payload with no input is a finite-state
system in the gun's frame, so its output is ultimately periodic; that
part is a theorem but harmless, because a cyclic tag system reads its
appendants in a fixed cyclic order and Cook's table *is* a periodic
stream. The obstruction is that the period is 2: escorts behave as
stateless filters. A payload that divided the gun's clock (period `p >
2`, content chosen) would be a **programmable gun**, the table source the
swap layout asks for on its left, and none of the composites tried is
one. **[ran, for the objects tried; open in general]**

**What is missing, stated exactly.** A programmable periodic source: a
finite structure whose emitted stream has a long period with chosen
content, in either direction. Three ways to get one, each needing one
object the catalog lacks:

- *A frequency divider in the gun's stream:* a payload with gun-frame
  period above 2. Not among 1,200 small random composites. **[open]**
- *A modulated gun:* a glider that delays or skips one of Cook's gun's
  emissions and leaves it running. The dressings tried kill it (`E1`
  ahead, a `C` ahead) or leave it unmodulated (`G1` ahead); wall lane.
  **[open]**
- *A cavity loop* (Durand-Lose's template): a signal bouncing between two
  restored reflectors, emitting at each bounce. Two guns at one speed
  make a cavity whose only state is where their streams meet, a frozen
  counter that a hole moves once and that nothing circulates in, and it
  has no port, since each gun is shielded by its own two streams
  ([`rule110-cavity.md`](rule110-cavity.md); this corrects the reading as
  a restored hole-to-`B` mirror in the log). The other mirrors examined emit nothing leftward: the eaters `E3`,
  `E5`, `E8`, `F4`, the `C2`-loop plugs hit from the right
  (`reflect_survey.py`), locked escorts; and no passive stationary mirror
  was found (wall lane: two-`C` mirrors, random cavities, SAT for
  stationary `E` emitters to width 40 at `T = 210`). Width mod 14 makes a
  reusable `A -> Ebar` converter take `7k` `A`s per even number of
  `Ebar`s; even-width outputs (`B`, `8`) aren't constrained that way.
  **[ran + hand]**

A fourth route, computing "outward" in the gun frame like a one-way CA,
needs a persistent object in the gun's stream with lab speed strictly
between `-20/77` and `0`, and none is known (`C`s become escorts; the
front's eaters live in the `A^5` stream). **[open]**

**Two side results for other lanes.**

- *A gun is a cleaner power source than the front* for a lab-fixed
  structure to its right: single `A`s (class `k = 2`, one per 107 steps at
  a fixed cell) instead of `A^5` objects, and `Ebar`s sent left (Cook's
  invisibles) lock onto it instead of meeting a raw stream. The cost: no
  `C` survives in its stream, not even downstream of escorts (six `C2`s
  101 cells apart become three escorts by step 6,000; 2,268 of 2,268 lit
  in `plugscan.py`) **[ran]**, so a `C` tape there is eaten and carried
  off, and neither the raw stream nor an escorted one can be plugged by a
  single `C` (eventD lane: 882 of 882 lit). The invisibles locking is
  **[hand]** from the escort runs (every `Ebar` placed behind the gun
  locked).
- *The obstruction-shaped statement that holds*: a finite row's program
  either lives on a gun or is read finitely often (items 1–3), and with
  the parts known today a gun-borne program emits only a period-2 stream.
  So a finite-row construction needs one of the objects listed above,
  none of which is in Rule 110's known catalog (single gliders, pairs,
  Cook's gun, its dressings, small composites in its stream). That is not
  a proof of non-universality; larger composites are open.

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
- **A `C` tape in the gun's stream is carried off [ran]** (`gunarr.py
  60000 6000 0:400:C2 0:42:C2 0:42:C2 0:42:C2 0:42:C2 0:42:C2`): six `C2`s
  become three locked escorts by step 6,000 (at 776, 1,140, 1,327 from the
  gun at step 60,000).
- **No gun-powered plug downstream of escorts [ran]** (`program/plugscan.py`,
  `out_plugscan.txt`, about 80 s). Escorts shift the `A`s that cross them,
  so a `C` behind an escort sees a different stream from the raw gun's.
  Upstream: none, one escort (three placements), two, three; then `C1`,
  `C2` or `C3` at all 42 phases and gaps 300, 500, 800; 12,000 steps.
  Lit in 2,268 of 2,268: the stream still reaches the wall, and the `C`
  becomes an escort. No absorbing class reachable this way.
- **No gun-frame oscillator among small composites [ran]**
  (`program/cycscan.py`, seeds 11–14, `out_cycscan.txt`, about 80 s on
  four cores). 1,200 random payloads of two or three objects from `Ebar
  E1 E2 E3 F C1 C2 C3 D1 D2 G1` (first 150–400 behind the gun, then 14–160
  apart, random phases), settled 20,000 steps, period looked for over 200
  gun periods: 1,064 have period 2, 136 period 1 (payload gone; pure ether
  would show period 7 in this frame, so the gun lived in all 1,200), none
  longer, none still moving. A divider in the gun's stream, if one exists,
  is not a small random composite.
- **Adversarial read (Gemini, job `gm-20261228-232209-600a`)** of the
  "where it stands" claims. Points taken:
  - *Freezing is empirical, not a consequence of outward flow.* A cascade
    of finite transducers fed a periodic clock can have a long period
    (divide-by-`p` chains). What is general is weaker: a finite payload
    in a fixed frame with no input is a finite-state system, so what it
    emits is ultimately periodic. The period being 2 is a fact about the
    objects tried (now 1,200 more composites, above), not a theorem.
  - *A periodic table is what Cook's construction consumes.* Cyclic tag
    reads its appendants in a fixed cyclic order, so a finite payload
    whose emitted stream had a long period with chosen content would be a
    programmable gun, the swap layout's table source, with no reflector.
    So "far-side reflector" in the summary names one way to get a
    programmable gun (a cavity loop), not the only one: a frequency
    divider in the gun's stream, or a gun whose emission can be
    modulated, would do as well.
  - *Two guns at the same speed form a shielded cavity* (wall lane: a
    phalanx; `A + B` annihilate in every placement). *Corrected by the
    cavity lane* ([`rule110-cavity.md`](rule110-cavity.md)): a hole doesn't
    circulate. It moves the streams' meeting point 14.69 cells toward the
    gun that lost the glider and is absorbed there, and no `B` comes back.
    The cavity holds one integer, set by start-up and then frozen, and
    nothing in it modulates either gun's outputs (`A`s right, `B`s left).
  - *Surfing.* Universality with all motion outward in the gun frame is
    possible in principle (a one-way CA is a sheared ordinary CA); it
    needs a persistent object in the gun's stream with lab speed strictly
    between `-20/77` and `0`. None is known: the front's eaters (`E3`,
    `E5`) live in the `A^5` stream, and in the gun's stream every `C`
    becomes an escort (2,268 of 2,268 above).
  Points not taken: Gemini's suggestion that `D + B -> Ebar + A` gives a
  left-side counter for the gun's `B` stream needs restoration that `B`s
  don't give (`C + B` destroys every `C`, wall notes, "Why only `E`s leftward").
