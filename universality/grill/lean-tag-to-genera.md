# 2-tag systems to Genera Tag with productions of length two: Lean notes

Working notes for `lean/Utmost/TagToGenera.lean` (namespace
`Utmost.TagToGenera`). Started 2026-12-25. Appended as the work goes; newest
at the bottom. Scripts: `universality/scripts/grill/tag-to-genera/`.

## 0. Setup (read)

- Target model: `lean/Utmost/GeneraTag.lean` (`Genera k`, `gen`, `step`,
  `Halts`, `Normal`). Not edited.
- Source: `lean/Utmost/TwoTag.lean` (`TwoTag`, `run`, `Halts`, `NeverShort`,
  `run_pass_even_acc`), `lean/Utmost/CockeMinsky.lean` (`system`, `out`,
  `encode`, `tagSystem`, `tagWord`, `normal_tagSystem`).
- Published account: the esolangs page, a few paragraphs. It halves
  productions repeatedly with pair symbols. The construction below is the
  brief's sketch (one binary tree per production), which is the same thing
  unrolled.

## 1. Design (argued by hand, before any test)

`D = depth S ≥ 2` with `N = 2^D ≥` the longest production (and `≥ 1` for the
halting symbols, whose "production" is the single halt leaf).
`D = max 2 (log2(maxLen − 1) + 1)`. (First written with `D ≥ 1`; see 2.6
for why 2.)

Alphabet, `size S = k + N·k + 2`:

| index | symbol | width | production |
|---|---|---|---|
| `a < k` | tag symbol `a` | odd | pos 0: `vnode a 2, vnode a 3`; pos 1: `ε ε` |
| `k + N·a + h`, `h < N` | node `h` of `a`'s tree, heap numbering | even | `vnode a 2h, vnode a (2h+1)` at both positions |
| `k + N·k` | `ε` | even | `ε ε` |
| `k + N·k + 1` | `$`, the halt symbol | even | `ε ε` (irrelevant) |

`vnode a h` is node `h` when `h < N`, and for `h ≥ N` the leaf number
`h − N` of `a`: the `(h − N)`-th symbol of `a`'s production, `ε` past its
end; for a halting `a` the leaves are `$, ε, ε, …`. So the halting symbol is
treated like any other: `$` shows up `D` generations after `a` is read at
position 0, at the same time as everyone else's leaves. Nodes `h = 0, 1` are
unused indices.

Row `j` of `a`'s tree is `vnode a h` for `h = 2^j … 2^(j+1) − 1`; one
generation takes row `j` to row `j + 1` (`flatMap` of `h ↦ [2h, 2h+1]` over a
`range'`), and row `D` is the padded production.

**Three layers.**

1. Genera Tag generations, `Fin (size S)`.
2. The *macro* system on leaf words, `List (Leaf k) × Bool` with
   `Leaf k = tag a | eps | halt`: `D` generations at once.
   `iter step D (enc c) = enc (macro c)`; in between, generation `j`
   (`0 < j < D`) is `lvl j L p`, made of nodes and `ε`, no `$`.
3. The tag run. With `T = tags L` (the tag symbols of `L` in order) the
   relation is `u = T.drop p` for the tag word `u`. One macro step is one
   pass of the tag system over `u`:
   `tags (macroW L p) = (evens u).flatMap out`, new position `= |u| mod 2`,
   and the number of halt leaves in `macroW L p` is the number of halting
   symbols in `evens u`.

**Class.** `NeverShort w` and, for every `j`,
`countP halting (evens (run j w)) ≤ 1`. A symbol at an even index of a tag
word is read whatever is appended later (a step removes two from the front),
so "the symbols the pass reads" are `evens` of the word at the start of the
pass, and the second condition is exactly "a generation gets at most one
`$`". `NeverShort` is needed for `halts_iff` (a tag system also halts on a
word shorter than two, which makes no `$`) and for the odd pass (the last
step must have a symbol to eat).

**Cocke–Minsky is in the class.** Leader invariant, per tag step, not per
pass. `lead`: `H`; `A` always; `C, D1, D0` of a right-moving pair;
`S, T1, T0` of a left-moving pair. Facts about productions: a non-leader
produces no leader; a leader's production has at most one leader at even
indices and at most one at odd indices (`C → D1 D0` is the case with one of
each). Then `countP lead (evens w) ≤ 1` is kept by a step: the word after is
`rest ++ out a`, whose `evens` is `evens rest` followed by `evens (out a)` or
`odds (out a)` according to the parity of `rest`. `H` is a leader, so the
count of `H` is at most the count of leaders.

## 2. Log

### 2.1 The translation tested before any Lean (`test_translation.py`, 10 s) **[ran]**

`python3 universality/scripts/grill/tag-to-genera/test_translation.py`. The
Python follows the planned Lean definitions index for index.

- **Check 1**, 1500 random tag systems (1 to 6 symbols, a fifth of them
  halting, productions of length 0 to 9, start words of 0 to 6 symbols;
  depths 1 to 4), raw Genera Tag run to a word of 20,000 symbols. 2981 macro
  boundaries compared with the tag word at the start of the pass, all equal.
  Generations `D n` hold only tag symbols, `ε`, `$`; the others only nodes
  and `ε`. The halt symbol was seen on 498 runs, the tag run halts on each;
  on the 204 of those in `Class` it is seen exactly once.
- **Check 2**, the Cocke–Minsky tag system (port of `CockeMinsky.out`) of
  bb2, bb3, bb4 and 40 random machines of 1 to 4 states, three start words
  each, 3000 steps: 239,368 words, every one of length ≥ 2 with at most one
  `H` and at most one leader at even indices. The two facts about
  productions (a non-leader produces no leader; a leader's production has at
  most one leader at even and at most one at odd indices) hold for every
  symbol of all 43 systems.
- **Check 3**, Cocke–Minsky through the translation with `ε` runs compressed:
  bb2 (`k = 90`, `D = 2`, `size = 452`) shows one `$` at generation 32, which
  is 16 passes: 5 machine steps of 3 passes and the pass that reads `H`. bb3
  at generation 122.

Two bugs on the way, both in the harness, neither in the translation: an
empty start word makes the Genera run loop forever (the word stays empty),
and the relation `u = (tags L).drop p` was being checked on runs that go
short. The second is the reason `NeverShort` is in the class: on
`0 → ε`, word `0 3 3`, the tag system stops at the one-symbol word `3`,
while the Genera pass reads the last `3` and goes on.

Not tested: `D` larger than 4 (the word grows by `2^D` a pass).

### 2.2 `lean/Utmost/TagToGenera/Defs.lean` builds

`Leaf`, `leaves`, `depth`, `width`, `size`, `tagSym`, `eps`, `haltSym`,
`node`, `enc`, `leafAt`, `vnode`, `system`, `word`, and the lemmas that say
what each symbol does (`odd_*`, `prod_*`, `*_ne_halt`, `enc_eq_halt`,
`vnode_of_lt`, `vnode_width_add`). After this file nothing unfolds `system`.
`lake build Utmost.TagToGenera.Defs` clean.

Plan for the rest, in files under `lean/Utmost/TagToGenera/`:

- `Levels.lean`: generations against the macro system. `row a j` (a
  `range'` of `vnode`), `blk`, `lvl j L p`, `endPos`, `mblk`, `macroW`,
  `macro`. `gen (L.map enc) p = (lvl 1 L p, endPos L p)`;
  `gen (lvl j L p) p' = (lvl (j+1) L p, p')` for `j < D`;
  `lvl D L p = (macroW L p).map enc`; no `$` in `lvl j` for `j < D`. Then
  `iter step (D n + j)` in closed form.
- `Pass.lean`: the tag side. Pass lemma from `NeverShort`
  (`run n u = ((evens u).flatMap out).drop (|u| % 2)`, `n > 0`), "a halting
  symbol in `evens u` is reached", `tags`, and the three facts about
  `macroW` (tags, end position, number of halt leaves).
- `CockeMinsky.lean`: the leader invariant.
- `../TagToGenera.lean`: `Class`, `normal`, `halts_iff`,
  `class_cockeMinsky`.

### 2.3 `Levels.lean` builds: generations against passes

`lake build Utmost.TagToGenera.Levels` clean, zero `sorry`. `macro` is a Lean
keyword, so the leaf-level step is called `pass` (`passBlk`, `passWord`,
`pass`). Proved:

- `gen_enc`, `gen_lvl`, `lvl_depth`, `halt_not_mem_lvl` (the four lemmas of
  the plan), through `gen_append`, `gen_map_vnode`, `flatMap_range'_double`,
  `gen_row`, `map_getD_range'`, `row_depth`.
- `pass_step : iter step (depth S) (encC S c) = encC S (pass S c)`,
  `iter_pass` (generation `depth S * n`), `iter_mid` (the others).
- `halts_iff_pass : (system S).Halts (word S w) ↔
  ∃ n, Leaf.halt ∈ (iter (pass S) n (start w)).1`, with
  `start w = (w.map .tag, false)`.
- For `Normal.single`: `word_boundary`, `halt_not_mem_mid`,
  `count_enc_halt`.

Nothing here knows about the tag system's run; that is `Pass.lean`, next.

### 2.4 `Pass.lean` builds: passes against the tag run

`lake build Utmost.TagToGenera.Pass` clean, zero `sorry`.

- Tag side, any alphabet: `run_pass` (one pass under `NeverShort`, from
  `TwoTag.run_pass_even_acc`; the odd case splits the word as `v ++ [c]`
  and uses `NeverShort` for the symbol the last step eats),
  `halts_of_read_halt` (a halting symbol at an even index is reached),
  `read_halt_of_isHalted`, `evens_append_even/odd`, `evens_map`.
- Leaf side: `tags`, `tagOf c = (tags c.1).drop c.2.toNat`,
  `tags_passWord`, `count_halt_passWord`, `endPos_eq`, then `tagOf_pass`,
  `mem_halt_pass`, `pass_cases`.
- The two runs: `tagOf_iter`, `count_halt_iter`, `tag_halts_of_pass`,
  `pass_halts_of_tag`. These take `NeverShort w` and (for the count) the
  second clause of the class as separate hypotheses.

Left: the top file (`Class`, `normal`, `halts_iff`) and the Cocke–Minsky
leader invariant.

### 2.5 Everything builds: `normal`, `halts_iff`, `class_cockeMinsky`

`cd lean && lake build Utmost.TagToGenera` clean (12 jobs, no warnings), zero
`sorry`. Files: `Utmost/TagToGenera.lean` and `Defs`, `Levels`, `Pass`,
`CockeMinsky` under `Utmost/TagToGenera/`.

`Class k S w := S.NeverShort w ∧ ∀ j, countP halting (evens (S.run j w)) ≤ 1`.
`class_of_leader` is the syntactic criterion for any system;
`class_cockeMinsky` is `normal_tagSystem.neverShort` plus
`halt_once_tagSystem` (leader invariant, `lead_out`, `lead_out_parity` by
cases on the 22 roles, both directions and both written bits).

**Axioms.** First build: `propext, Classical.choice, Quot.sound` on all three,
and on `system` itself (through a proof inside it). Removed entirely; an
audit command (scratch, `collectAxioms` over every declaration under
`Utmost.TagToGenera`) now reports 160 declarations, none with
`Classical.choice`, none with `sorryAx`. Where it came from, for whoever hits
the same thing:

- core lemmas that are classical in 4.32.2: `Nat.div_lt_of_lt_mul` (was in
  the `Fin` bound inside `system`; `Nat.div_lt_iff_lt_mul` is clean),
  `List.countP_eq_zero` (own `countP_eq_zero_of` / `of_countP_eq_zero`),
  `Nat.mul_lt_mul_left`, `Nat.lt_of_mul_lt_mul_left`;
- `simp` closing `k + W * k = k + W * k + 1` and `n + 1 = 0` (use `omega`);
- `omega` with an existential hypothesis in the context
  (`∃ n, 0 < n ∧ run n u = …`, left anonymous by `rcases`): it destructures
  it and goes classical. `Nat.le_antisymm` instead.

### 2.6 `Genera.Normal` against the wiki's two undefined behaviours

The wiki names two undefined behaviours: more than one halt symbol in a
generation, and "when hypothetically running a generation from the prefix of
the string that precedes the halt symbol, the next generation would also
contain a halt symbol". `Genera.Normal` has the first (`single`) and not the
second.

**First reading, wrong.** I took the second to matter to Grill Tag for the
same reason as the first (the symbols before `$` have appended their
productions by the time `$` is read, and a `$` among those would shift the
phase a second time). **[hand]**

**Probe, which says otherwise** (`probe_prefix.py`, under a second, with the
compiler and check of `scripts/lab214/genera.py` unchanged). **[ran]** Start
word `P`, `P → Q $`, so generation 1 is `Q $` with one halt symbol; in the
control `Q → Q Q`, in the other two `Q → $ Q` and `Q → Q $`, so the prefix
`Q` yields a halt symbol. All six runs (width of `P` 0 or 1) drain. The
reason is in the compiler: a Genera generation is two Grill Tag passes, E to
L/R and L/R back to E, and only the L/R encoding lengthens the halt symbol.
When the L/R word with its one `$` is consumed, the symbols before `$`
append their *own* E encodings, not their productions, and those are then
read `3a` late and yield zeros. The next generation of the prefix is never
written. So `Genera.Normal` as it stands is what Grill Tag needs, and the
second condition belongs to the wiki's direct compilation to cyclic tag
(where a halt symbol is a single `0`).

**What I kept.** In this translation the second condition could only fail
with `depth S = 1` (a halting tag symbol before `$`, read at position 0,
yields `$` in the very next generation). `depth` is at least 2, so the
generation after a boundary is all nodes and `ε`, and
`halt_not_mem_gen_prefix` (in `Levels.lean`) states the wiki's condition in
the model's terms, for every system, word, generation and position. The
systems this file produces are then inside the defined behaviour of Genera
Tag as its author wrote it, not only inside the Lean model. It costs nothing
for Cocke–Minsky, whose depth is 2 anyway. If the lead would rather have the
least depth (1 for productions of length at most two), it is one line in
`depth` and `two_le_depth`, and `halt_not_mem_gen_prefix` goes.

### 2.7 Final state

- `cd lean && lake build Utmost.TagToGenera`: `Build completed successfully
  (12 jobs).`, no warnings. Zero `sorry`.
- `#print axioms` on `normal`, `halts_iff`, `class_cockeMinsky`:
  `[propext, Quot.sound]` each. Audit over all 165 declarations under
  `Utmost.TagToGenera`: none uses `Classical.choice`.
- Added `halts_cockeMinsky`, `normal_cockeMinsky` (the two results composed
  with `CockeMinsky.halts_tagSystem_iff` and `class_cockeMinsky`), and an
  `Example` section checked by `decide +kernel`: the tag system
  `0 → 1 1 2`, `1 → 0`, `2` halting on `0 0 0` (depth 2, 17 symbols, halt
  symbol absent in generation 3 and present once in generation 4), and
  depth 2, size 452 for the two-state busy beaver.
- `test_translation.py` rerun with `depth ≥ 2` (depths 2 to 4): 2673
  boundaries matched, the halt symbol seen on 498 runs, once on each of the
  204 in the class, and on all 498 no halt symbol in a generation from the
  part before it. Checks 2 and 3 as in 2.1.
- Not in `lean/Utmost.lean` (the lead assembles).

Not done, and not asked for: a `Genera`-level witness structure (the
analogue of `TwoTagUTMWitness`) and its composition; the three theorems
above and `halts_cockeMinsky` are what such a composition consumes.

Nothing in `GeneraTag.lean` was awkward to use. Two remarks: `Halts` counts
generation 0, which `Normal.start` makes harmless; and an empty word never
halts and stays empty, which `Normal.ne_nil` excludes.
