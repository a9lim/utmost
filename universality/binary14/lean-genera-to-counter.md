# Genera Tag → counter queue, in utmost's Lean (lane notes)

Port of section 4 of `haskallcurry/UTMs` `docs/Binary14.md` ("Compiling Genera
Tag": `UTMs/Binary14/{Pass,Expansion,BlockPass,Generation,Drain,Stop}.lean`)
to Lean 4.32.2 without Mathlib, against utmost's `Genera k`
(`lean/Utmost/GeneraTag.lean`), `CounterQueue` and `Opt` (`OptStep.lean`).
Target: `lean/Utmost/GeneraToCounter/*.lean` and `lean/Utmost/GeneraToCounter.lean`.

## 2026-12-27, reading

Read their six files, `Genera/Basic.lean`, `Counter.lean`, `Simulation.lean`,
`Universal.lean`, and utmost's `OptStep`, `CounterQueue`, `GeneraTag`,
`GeneraToGrill` (for how `Normal` is consumed).

Dictionary, theirs → utmost:

- `Genera.Grammar α` with `letters`/`covers` → `Genera k` over `Fin k`; the
  alphabet list is `List.finRange k`, so no `covers` field is needed.
- `G.stop` → `G.halt`; `G.width x` → `G.odd x`; `G.children p x` → `G.prod x p`.
- `Genera.next G p xs` → `(G.gen xs p).1`; `Genera.advance G p xs` → `(G.gen xs p).2`.
- `StateTransition.Reaches`/`Reaches₁` (`ReflTransGen`/`TransGen`) → `Opt.Reaches`/`Opt.Reaches₁`.
  One real difference: `Opt.Reaches₁.head` takes `Reaches` for the tail, where
  `TransGen.head` takes `TransGen`; so `t.to_reaches` at that call.
- `Halts f a` (`(eval f a).Dom`) → `Opt.Halts f a` (`∃ z, Reaches f a z ∧ f z = none`).

Plan for the top theorem (not in their files; their `Universal.lean` goes
from the binary TM directly): `gstep G c = if G.halt ∈ c.word then none else
some (G.step c)`; `Opt.Halts (gstep G) (init w) ↔ G.Halts w`; a simulation
`Opt.Simulates (gstep G) (table G).tick R` with `R c u` = "c is the n-th
generation, no halt symbol before n, u = ⟨phase c.pos, us⟩, Row 18 c.word us".
`step` is `Row.generation`, `stop` is `Row.stop` with `Normal.single`.

## Files, as they land

- `GeneraToCounter/Pass.lean` (namespace `Utmost.CounterQueue`): `Pass T q u v r`
  and `single`, `append`, `run`, `reach`, `cycle`, `turn`. Builds. Only change:
  the first step in `run` is stated as a `have` and closed by `show … ; rw
  [append_assoc]` (their `rw [cons_append, Table.tick, append_assoc]; rfl`), and
  the tail is passed as `t.to_reaches`.
- `GeneraToCounter/Expansion.lean`: `Item k`, `digit`, `part`, `block`, `phase`,
  `toggle`, `bumps`, `displacement`, `cursor`, `index`, the arithmetic lemmas
  (`cursor_zero`, `index_zero`, `cursor_distinct`, `bumps_next`, `cursor_next`,
  `index_next`, `early`, `final_phase`, `final_index`), `slot`, `alphabet k`,
  `covered`, `move`, `write`, `table G`, `digit_val`, `move_part`, `write_part`.
  Built first try, all their tactic scripts unchanged apart from names
  (`lt_trans` → `Nat.lt_trans`) and `covered` in term mode. `alphabet` takes
  `k`, not `G`: with `Fin k` the alphabet does not depend on the system.
- `GeneraToCounter/BlockPass.lean`: `map_range_add`, `child_slots`, `all_slots`,
  `pass_prefix`, `grow`, `children`, `spacer`. Builds. Two changes in
  `child_slots`: no `congrArg₂` in core, so the two halves are `have`s and a
  `rw`; and core `simp` does not close `18 + i < 18` on its own, so
  `show ¬18+i < 18 by omega` joins the simp set.
- `GeneraToCounter/Generation.lean`: `Row n xs us` (parameter `n`, word over
  `Fin k`), `Row.start`, `append`, `nonempty`, `expand`, `split`, `to_last`
  (recursive, `termination_by 35 - n`), `generation`. Built first try. In
  `split` their `rw [Genera.next_cons]` is a `show` of the unfolded
  `(G.gen (x :: xs) p).1` (definitional for utmost's `gen`); the final counter
  `phase (G.gen (x :: xs) p).2` matches `phase (G.gen xs (p ^^ G.odd x)).2` by
  unfolding, no lemma needed.
- `GeneraToCounter/Drain.lean`: `halt_drain` (recursive, `termination_by 18*n
  + q`), `off`, `displaced_space`, `shifted`, `shifted_ne`, `broken`,
  `broken_write`, `broken_next`, `broken_prefix`, `broken_block`. Built first
  try; `ite_eq_left h`/`ite_eq_right h` (theirs or Mathlib's) are core
  `if_pos h`/`if_neg h`.
- `GeneraToCounter/Stop.lean`: `Row.displaced`, `Row.locate`, `Row.stop`.
  `replicate_add` is not in core 4.32.2; `rw [← replicate_append_replicate]`.
- `GeneraToCounter.lean`: `packets`, `gstep`, `gstep_eq_none`, `gstep_eq_some`,
  `runFor_gstep`, `halts_gstep_iff`, local `iter_succ_last`/`gen_ne_nil`/
  `gens_ne_nil` (same as the ones in `Utmost/GeneraToGrill.lean`, which is not
  imported here), `Rel`, `rel_init`, `simulates`, `halts_iff`. Built first try.

`lake build Utmost.GeneraToCounter` passes (14 jobs), no warnings. Next:
`#print axioms`, a run of the table on a small system as a sanity check.

## Done (2026-12-27)

`cd lean && lake build Utmost.GeneraToCounter`: 14 jobs, success, no warnings
(each file also re-elaborated with `lake env lean <file>`, no output). No
`sorry`, `native_decide`, `noncomputable`, `Classical` or `axiom` in the text.

Final statements (`Utmost/GeneraToCounter.lean`, namespace
`Utmost.GeneraToCounter`):

```lean
def table {k : Nat} (G : Genera k) : CounterQueue.Table (Item k)   -- in Expansion.lean
def packets {k : Nat} (w : List (Fin k)) : List (Item k) := w.flatMap fun x => block x 18
def gstep (G : Genera k) (c : Genera.Config k) : Option (Genera.Config k) :=
  if G.halt ∈ c.word then none else some (G.step c)
theorem halts_gstep_iff (G : Genera k) (w : List (Fin k)) :
    Opt.Halts (gstep G) (Genera.init w) ↔ G.Halts w
def Rel (G : Genera k) (w : List (Fin k)) (c : Genera.Config k) (u : Cfg (Item k)) : Prop :=
  ∃ n us, c = iter G.step n (Genera.init w) ∧
    (∀ i, i < n → G.halt ∉ (iter G.step i (Genera.init w)).word) ∧
    Row 18 c.word us ∧ u = ⟨phase c.pos, us⟩
theorem rel_init (G : Genera k) (w : List (Fin k)) : Rel G w (Genera.init w) ⟨0, packets w⟩
theorem simulates (G : Genera k) {w : List (Fin k)} (hN : G.Normal w) :
    Opt.Simulates (gstep G) (table G).tick (Rel G w)
theorem halts_iff (G : Genera k) (w : List (Fin k)) (hN : G.Normal w) :
    CounterQueue.Halts (table G) ⟨0, packets w⟩ ↔ G.Halts w
```

Axioms:

```
'Utmost.GeneraToCounter.halts_iff' depends on axioms: [propext, Quot.sound]
'Utmost.GeneraToCounter.simulates' depends on axioms: [propext, Quot.sound]
'Utmost.GeneraToCounter.table' depends on axioms: [propext, Quot.sound]
'Utmost.GeneraToCounter.packets' does not depend on any axioms
```

`Classical.choice` came in at one place only, `early`: `omega` on a goal that
is a conjunction. `constructor <;> omega` in its place, and the whole chain is
free of it. (The `simp [toggle, …]` line above it was not the cause; tried
both.)

Sanity runs of the compiled table
(`universality/scripts/binary14/GeneraToCounterCheck.lean`, run from `lean/`
with `lake env lean`, 7 s):

- `G1`, 3 symbols, halt 2, `[0] → [1,1] → [0,0,0,2]`: `(table G1).letters`
  has 3890 packets (2 + 3·36·36); from `⟨0, packets [0]⟩` the queue empties
  after 2993 steps.
- `G2`, no halt symbol reachable, mixed widths, start `[0,1,0]`: the queue
  with spacers dropped equals `packets` of generation 1 at step 1431
  (= 3·(18+…+35)), of generation 2 at steps 4310–4311, of generation 3 at
  10087–10089, each at the counter `phase pos`; not empty after 40000 steps.

Deviations from their proof, all local:

1. Alphabet `Fin k`, system `Genera k`; no `Grammar` structure, `alphabet`
   takes `k` only.
2. `child_slots` without `congrArg₂`; extra simp fact `¬18+i < 18`.
3. `Row.split`: `show` in place of `rw [Genera.next_cons]`.
4. `ite_eq_left/right h` → `if_pos/if_neg h`; `replicate_add` →
   `← replicate_append_replicate`; `le_rfl` → `Nat.le_refl _`.
5. `early`: `constructor <;> omega`.
6. `Pass.run`: first step as a `have`, tail through `.to_reaches`.
7. The top theorem is new (theirs is stated from the binary machine):
   `gstep`, `Rel`, `simulates`, `halts_iff`.

Not done here (outside the lane's files): `Utmost.lean` does not import
`Utmost.GeneraToCounter` yet, so a default `lake build` does not check it.
Local copies of `iter_succ_last`, `gen_ne_nil`, `gens_ne_nil` live in
`Utmost.GeneraToCounter`; the same three are in `Utmost.GeneraToGrill`
(`Utmost/GeneraToGrill.lean`), which this module does not import.
