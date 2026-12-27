import Utmost.GeneraToCounter.Stop

/-!
# A counter queue simulates Genera Tag

The first of the three compilations between Genera Tag and the machine with
14 states and 2 symbols (`Universality/M14N2.lean`): a Genera Tag system with
positions modulo 2 and productions of length two (`Utmost/GeneraTag.lean`)
becomes a table of a counter queue (`Utmost/CounterQueue.lean`). The
construction and its proof are from `haskallcurry/UTMs` (2026), section 4 of
`docs/Binary14.md` and `UTMs/Binary14/{Pass, Expansion, BlockPass,
Generation, Drain, Stop}.lean`; the files under `GeneraToCounter/` follow
that split.

* `table G` is the table (`GeneraToCounter/Expansion.lean`) and `packets w`
  the start queue: every symbol of the word a block of eighteen packets.
* `simulates`: a generation of `G` is at least one step of `table G`, and a
  word with the halt symbol empties the queue, on the generations of a start
  word that is `Normal`.
* `halts_iff`: on a start word that is `Normal`, the table empties
  `packets w` from the counter 0 exactly when some generation of `G` has the
  halt symbol.

## The proof

The position is the counter, 0 or 9, and a symbol is a block of `n` packets
that know their symbol, `n` and their index. A generation is eighteen turns
of the queue, `n = 18, …, 35`: on each of the first seventeen a block of `n`
writes a block of `n + 1` (`grow`), and on the last a block of 35 writes the
two blocks of 18 of its production and, for odd width, moves the counter to
the other position (`children`). A second wrap of the counter there writes a
spacer between blocks, which later turns copy. `Row n xs us` is the queue
for the word `xs` at block length `n`, and `Row.generation` is one
generation, for a word that is not empty and has no halt symbol.

The halt symbol's block leaves the counter one behind. Every packet read
after that, on that turn and the next, finds a counter that is neither of
the two it expects and writes drain packets, which empty the queue
(`Row.stop`). This needs the halt symbol once and no more in its word, which
`Genera.Normal` gives for the first generation that has one.

Genera Tag here is the partial step function `gstep G`, where a word with
the halt symbol is the halt; `halts_gstep_iff` is its agreement with
`Genera.Halts`. The theorem is then `Opt.Simulates.halts_iff`.
-/

namespace Utmost.GeneraToCounter

open List CounterQueue

variable {k : Nat}

/-- The start queue: every symbol of the word a block of length 18. -/
def packets (w : List (Fin k)) : List (Item k) := w.flatMap fun x => block x 18

/-! ## Genera Tag as a partial step function -/

/-- One generation; a word with the halt symbol is the halt. -/
def gstep (G : Genera k) (c : Genera.Config k) : Option (Genera.Config k) :=
  if G.halt ∈ c.word then none else some (G.step c)

theorem gstep_eq_none {G : Genera k} {c : Genera.Config k} :
    gstep G c = none ↔ G.halt ∈ c.word := by
  unfold gstep
  split <;> simp [*]

theorem gstep_eq_some {G : Genera k} {c c' : Genera.Config k} (h : gstep G c = some c') :
    G.halt ∉ c.word ∧ c' = G.step c := by
  unfold gstep at h
  split at h
  · cases h
  · exact ⟨‹_›, (Option.some.inj h).symm⟩

/-- A run of `gstep` is a run of generations. -/
theorem runFor_gstep {G : Genera k} {n : Nat} {c z : Genera.Config k}
    (h : Opt.runFor (gstep G) n c = some z) : z = iter G.step n c := by
  induction n generalizing c with
  | zero => exact (Option.some.inj h).symm
  | succ n ih =>
    have h' : (gstep G c).bind (Opt.runFor (gstep G) n) = some z := h
    cases hf : gstep G c with
    | none => rw [hf] at h'; cases h'
    | some c' =>
      rw [hf, (gstep_eq_some hf).2] at h'
      exact ih h'

/-- The two notions of halting agree. -/
theorem halts_gstep_iff (G : Genera k) (w : List (Fin k)) :
    Opt.Halts (gstep G) (Genera.init w) ↔ G.Halts w := by
  constructor
  · rintro ⟨z, ⟨n, hn⟩, hz⟩
    exact ⟨n, by rw [← runFor_gstep hn]; exact gstep_eq_none.mp hz⟩
  · rintro ⟨n, hn⟩
    generalize Genera.init w = c at hn
    induction n generalizing c with
    | zero => exact Opt.halts_now (gstep_eq_none.mpr hn)
    | succ n ih =>
      by_cases h : G.halt ∈ c.word
      · exact Opt.halts_now (gstep_eq_none.mpr h)
      · have hs : gstep G c = some (G.step c) := if_neg h
        exact Opt.halts_of_reaches (Opt.Reaches.single hs) (ih _ hn)

/-! ## Generations are not empty -/

theorem iter_succ_last {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = f (iter f n x) :=
  iter_add f n 1 x

theorem gen_ne_nil (G : Genera k) {w : List (Fin k)} (h : w ≠ []) (p : Bool) :
    (G.gen w p).1 ≠ [] := by
  cases w with
  | nil => exact absurd rfl h
  | cons y w => exact cons_ne_nil _ _

theorem gens_ne_nil (G : Genera k) {w : List (Fin k)} (h : w ≠ []) (n : Nat) :
    (iter G.step n (Genera.init w)).word ≠ [] := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [iter_succ_last]
    exact gen_ne_nil G ih _

/-! ## The simulation -/

/-- `c` is a generation from the start word `w` with no halt symbol in any
    generation before it, and the queue is its word in blocks of 18, with
    the counter at its position. -/
def Rel (G : Genera k) (w : List (Fin k)) (c : Genera.Config k) (u : Cfg (Item k)) : Prop :=
  ∃ n us, c = iter G.step n (Genera.init w) ∧
    (∀ i, i < n → G.halt ∉ (iter G.step i (Genera.init w)).word) ∧
    Row 18 c.word us ∧ u = ⟨phase c.pos, us⟩

/-- The start: the counter 0 and `packets w`. -/
theorem rel_init (G : Genera k) (w : List (Fin k)) :
    Rel G w (Genera.init w) ⟨0, packets w⟩ :=
  ⟨0, packets w, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), Row.start 18 w, rfl⟩

/-- The table simulates the system on the generations of a start word that
    is `Normal`. -/
theorem simulates (G : Genera k) {w : List (Fin k)} (hN : G.Normal w) :
    Opt.Simulates (gstep G) (table G).tick (Rel G w) where
  step := by
    rintro c u c' ⟨n, us, rfl, hlt, hr, rfl⟩ hs
    obtain ⟨hh, rfl⟩ := gstep_eq_some hs
    obtain ⟨vs, hv, ht⟩ := hr.generation (G := G) (iter G.step n (Genera.init w)).pos
      (gens_ne_nil G hN.ne_nil n) hh
    refine ⟨⟨phase (G.step (iter G.step n (Genera.init w))).pos, vs⟩,
      ⟨n + 1, vs, (iter_succ_last ..).symm, ?_, hv, rfl⟩, ht⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact hlt i h
    · exact hh
  stop := by
    rintro c u ⟨n, us, rfl, hlt, hr, rfl⟩ hs
    have hm := count_pos_iff.mpr (gstep_eq_none.mp hs)
    have hc := hN.single n hlt
    exact hr.stop _ (by omega)

/-! ## The theorem -/

/-- A counter queue simulates Genera Tag: on a start word that is `Normal`,
    the table `table G` empties the queue `packets w` from the counter 0
    exactly when some generation of `G` has the halt symbol. -/
theorem halts_iff (G : Genera k) (w : List (Fin k)) (hN : G.Normal w) :
    CounterQueue.Halts (table G) ⟨0, packets w⟩ ↔ G.Halts w :=
  ((simulates G hN).halts_iff (rel_init G w)).trans (halts_gstep_iff G w)

end Utmost.GeneraToCounter
