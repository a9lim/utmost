import UTMs.Binary13.Complete
import Upstream.Halting
import Universality.M5N4

/-!
# The universal machine with 5 states and 4 symbols, by the proof upstream

`uniformWitness : Utmost.UniformUTMWitness Utmost.M5N4.machine` and
`words_complete`, for the machine

`1LD1LA2LB3LA_1LA2LB1LA3LE_0LA1RC2RD3RC_1RD2RC1RD3RC_---3RC3RC3LE`

started in its third state (`C`) on the blank right of a finite tape.
`../lean/Universality/M5N4.lean` proves, without Mathlib, that it runs a
cyclic program of deletes and fused pushes on a queue of bits
(`Utmost.M5N4.halts_iff`). This file joins that system to haskallcurry's
parity queue (`haskallcurry/UTMs`, `UTMs/Binary13/`), the system of the
universal machine with 13 states and 2 symbols, and through it to upstream's
theorem that every binary Turing machine is simulated
(`UTMs.Binary13.Stack.halts`).

## The compile

Upstream's program is a cyclic string `Binary13.code groups` of groups `D^k A`, each
`k` deletes and one append, of total length `2 ^ d`; its machine runs it on a
queue `w` from `P.ready n g w` (`UTMs/Binary13/Period.lean`). Upstream's
lemmas run one group at a time (`group`, `shortage`), which is the system
`gstep` here (`upstream_groups`).

The machine with 5 states runs the program `fused groups`: for each group,
`k - 1` deletes and one push, which is an append followed by a delete. Read
from the second command of a group, upstream's program is
`D^(k1-1) (A D) D^(k2-1) (A D) …`, every append followed by the first delete
of the next group, so the fused program does what upstream's does, a group
at a time, on the queue less its first bit. Its bits are complemented, so
that the parity of the ones it reads is the parity of upstream's zeros
(`groups_fused`). The tape is `Utmost.M5N4.tape` of that program and queue
with a gap of one mark (`encode`), and upstream's machine and this one halt
together from every queue upstream uses (`halts_ready`, `halts_input`).

Three facts upstream does not state are needed, and are proved here:

- every group of the program has at least one delete, so that every append
  is followed by a delete. Upstream's groups come from probes with positive
  cuts (`UTMs/Binary13/Sampling.lean`, `groups_pos`), but the layout used by
  `UTMs.Binary13.hardware` is taken by `Classical.choice` from a proof that
  one exists, and says nothing of its groups. So `hw` builds the layout the
  way that proof does (`Address.build`), with the scale and the address taken
  by choice, and `hw_pos` reads off its groups. `Stack.halts` holds for any
  layout.
- the fused program has an even number of deletes, as the register of the
  machine with 5 states needs: `L - m` deletes for `L + m = 2 ^ d` commands,
  `d ≥ 1` (`parity_fused`).
- the two halting notions agree (`halts_opt`, in `Upstream/Halting.lean`).

`uniformWitness` is `noncomputable` for the reason the machine with 13 states
has: the layout is taken by `Classical.choice`. `encode` itself is a plain
function of the period and the queue.

`words_complete` says what the machine computes, in the theorem: the words on
which it halts, from `C` on the blank to their right, are recursively
enumerable, and every recursively enumerable set reduces to them by a
primitive recursive map (`UTMs.REComplete`, on Mathlib's `REPred` and
`Primrec`). The reduction is upstream's, rebuilt with `hw`
(`fixed_program_complete`); the enumerability holds for every machine here
(`Upstream.halting_re`, `Upstream/Halting.lean`).
-/

namespace Upstream.M5N4

open UTMs UTMs.Binary13 List StateTransition
open Binary14 (Valid)

/-! ## Upstream's program a group at a time -/

/-- One group of upstream's program on the queue `w`: `k` deletes and an
    append; `none` if the deletes run out of queue. -/
def gstep : List ℕ × List Bool → Option (List ℕ × List Bool)
  | ([], w) => some ([], w)
  | (k :: ks, w) =>
    if w.length < k then none else some (ks ++ [k], w.drop k ++ token (zeros (w.take k)))

theorem code_append (ks ls : List ℕ) : Binary13.code (ks ++ ls) = Binary13.code ks ++ Binary13.code ls := flatMap_append

theorem pos_rotate {k : ℕ} {ks : List ℕ} (h : ∀ i ∈ k :: ks, 0 < i) :
    ∀ i ∈ ks ++ [k], 0 < i := by
  intro i hi
  rw [mem_append, mem_singleton] at hi
  rcases hi with hi | rfl
  · exact h i (mem_cons_of_mem _ hi)
  · exact h i (by simp)

/-- Upstream's machine at the start of a group. -/
def AtGroup (d : ℕ) (s : List ℕ × List Bool) (z : Config) : Prop :=
  (∀ k ∈ s.1, 0 < k) ∧ (Binary13.code s.1).length = 2 ^ d ∧ Good s.2 ∧
    ∃ n g, z = atTurn d n g (Binary13.code s.1) s.2

/-- Upstream's machine runs its program a group at a time. -/
theorem upstream_groups (d : ℕ) : Simulates gstep step (AtGroup d) where
  step := by
    rintro ⟨ks, w⟩ z s' ⟨hpos, hlen, hw, n, g, rfl⟩ hs
    cases ks with
    | nil =>
      have := Nat.two_pow_pos d
      simp [Binary13.code] at hlen
      omega
    | cons k ks =>
      by_cases hlt : w.length < k
      · simp [gstep, hlt] at hs
      · simp only [gstep, hlt, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        have hk := hpos k (by simp)
        have hxl : (w.take k).length = k := by simp; omega
        have hx : w.take k ≠ [] := by
          intro h
          rw [h, length_nil] at hxl
          omega
        have hwg : Good (w.take k ++ w.drop k) := by rw [take_append_drop]; exact hw
        simp only [code_cons, length_append, commands_length] at hlen
        have hc : (w.take k).length + 1 + (Binary13.code ks).length = 2 ^ d := by omega
        obtain ⟨hv, ht⟩ := group hx hwg d n g (Binary13.code ks) hc
        rw [hxl, take_append_drop] at ht
        refine ⟨_, ⟨pos_rotate hpos, ?_, hv, n + (k + 1), g + k, rfl⟩, ?_⟩
        · rw [code_length] at hlen ⊢
          simp only [sum_append, length_append, sum_cons, sum_nil, length_cons, length_nil]
          omega
        · show Reaches₁ step (atTurn d n g (commands k ++ Binary13.code ks) w) _
          rw [code_append, show Binary13.code [k] = commands k by simp [Binary13.code]]
          exact ht
  stop := by
    rintro ⟨ks, w⟩ z ⟨hpos, hlen, hw, n, g, rfl⟩ hs
    cases ks with
    | nil => simp [gstep] at hs
    | cons k ks =>
      by_cases hlt : w.length < k
      · simp only [code_cons, length_append, commands_length] at hlen
        have hc : k + (false :: Binary13.code ks).length = 2 ^ d := by rw [length_cons]; omega
        have he : Binary13.code (k :: ks) = replicate k true ++ false :: Binary13.code ks := by
          simp [code_cons, commands]
        rw [he]
        exact shortage hw.1 d n g k (false :: Binary13.code ks) hc hlt
      · simp [gstep, hlt] at hs

/-! ## The fused program -/

/-- Each group of `k` deletes and an append as `k - 1` deletes and a push. -/
def fused (ks : List ℕ) : List Bool := Binary13.code (ks.map (· - 1))

/-- The machine with 5 states, as its program, at the start of a group of
    upstream's: the fused program from that group, and the queue less its
    first bit, complemented. -/
def AtFused (s : List ℕ × List Bool) (t : List Bool × List Bool) : Prop :=
  (∀ k ∈ s.1, 0 < k) ∧ s.1 ≠ [] ∧ Good s.2 ∧ t = (fused s.1, s.2.tail.map not)

/-- `i` deletes on a queue with at least `i` bits. -/
theorem deletes (i : ℕ) (rest q : List Bool) (hi : i ≤ q.length) :
    Reaches Utmost.M5N4.next (replicate i true ++ rest, q) (rest ++ replicate i true, q.drop i) := by
  induction i generalizing rest q with
  | zero =>
    simp only [replicate_zero, nil_append, append_nil, drop_zero]
    exact .refl
  | succ i ih =>
    cases q with
    | nil => simp at hi
    | cons b q =>
      have h := ih (rest ++ [true]) q (by simp at hi; omega)
      rw [← append_assoc, append_assoc rest, singleton_append, ← replicate_succ] at h
      exact .head rfl h

theorem valid_drop {x v : List Bool} (h : Valid (x ++ v)) : Valid v := by
  induction x with
  | nil => exact h
  | cons b x ih => exact ih h.tail

theorem good_group {x v : List Bool} (h : Good (x ++ v)) : Good (v ++ token (zeros x)) := by
  refine ⟨(valid_drop h.1).append (valid_token _), ?_⟩
  have h2 := h.2
  rw [zeros_append] at h2
  rw [zeros_append, zeros_token, Bool.xor_comm]
  exact h2

theorem parity_not (v : List Bool) : Utmost.M5N4.parity (v.map not) = zeros v := by
  induction v with
  | nil => rfl
  | cons b v ih => simp only [map_cons, Utmost.M5N4.parity, zeros, ih]

/-- The tokens here are upstream's, complemented. -/
theorem token_not (b : Bool) : Utmost.M5N4.token b = (token (!b)).map not := by
  cases b <;> rfl

/-- The machine with 5 states runs upstream's program a group at a time. -/
theorem groups_fused : Simulates gstep Utmost.M5N4.next AtFused where
  step := by
    rintro ⟨ks, w⟩ t s' ⟨hpos, hne, hw, rfl⟩ hs
    cases ks with
    | nil => exact absurd rfl hne
    | cons k ks =>
      by_cases hlt : w.length < k
      · simp [gstep, hlt] at hs
      · simp only [gstep, hlt, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        have hk := hpos k (by simp)
        have hwg : Good (w.take k ++ w.drop k) := by rw [take_append_drop]; exact hw
        refine ⟨_, ⟨pos_rotate hpos, by simp, good_group hwg, rfl⟩, ?_⟩
        have hd := deletes (k - 1) (false :: fused ks) (w.tail.map not) (by simp; omega)
        have e1 : fused (k :: ks) = replicate (k - 1) true ++ false :: fused ks := by
          simp [fused, code_cons, commands]
        have e2 : fused (ks ++ [k]) = fused ks ++ replicate (k - 1) true ++ [false] := by
          simp [fused, Binary13.code, commands]
        have hq : (w.tail.map not).drop (k - 1) = (w.drop k).map not := by
          rw [← map_drop, drop_tail, Nat.sub_add_cancel hk]
        have h2 : (zeros (w.take k) ^^ zeros (w.drop k)) = true := by
          rw [← zeros_append, take_append_drop]
          exact hw.2
        have hz : (!zeros (w.drop k)) = zeros (w.take k) := by
          revert h2
          cases zeros (w.take k) <;> cases zeros (w.drop k) <;> decide
        have e3 : (w.drop k ++ token (zeros (w.take k))).tail.map not =
            ((w.tail.map not).drop (k - 1) ++
              Utmost.M5N4.token (Utmost.M5N4.parity ((w.tail.map not).drop (k - 1)))).tail := by
          rw [hq, parity_not, token_not, hz, ← map_append, map_tail]
        show Reaches₁ Utmost.M5N4.next (fused (k :: ks), w.tail.map not)
          (fused (ks ++ [k]), (w.drop k ++ token (zeros (w.take k))).tail.map not)
        rw [e1, e2, e3]
        exact Relation.TransGen.tail' hd rfl
  stop := by
    rintro ⟨ks, w⟩ t ⟨hpos, hne, hw, rfl⟩ hs
    cases ks with
    | nil => exact absurd rfl hne
    | cons k ks =>
      by_cases hlt : w.length < k
      · have hw0 : w ≠ [] := by
          rintro rfl
          exact absurd hw.2 (by simp [zeros])
        have hw1 := length_pos_of_ne_nil hw0
        have hl : (w.tail.map not).length < k - 1 := by simp; omega
        have hd := deletes (w.tail.map not).length
          (replicate (k - 1 - (w.tail.map not).length) true ++ false :: fused ks)
          (w.tail.map not) le_rfl
        rw [drop_length] at hd
        have hf : fused (k :: ks) = replicate (w.tail.map not).length true ++
            (replicate (k - 1 - (w.tail.map not).length) true ++ false :: fused ks) := by
          rw [← append_assoc, ← replicate_add, Nat.add_sub_cancel' (by omega)]
          simp [fused, code_cons, commands]
        show Halts Utmost.M5N4.next (fused (k :: ks), w.tail.map not)
        rw [hf]
        refine halts_of_reaches hd (halts_now ?_)
        obtain ⟨r, hr⟩ : ∃ r, k - 1 - (w.tail.map not).length = r + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
        rw [hr, replicate_succ]
        rfl
      · simp [gstep, hlt] at hs

/-! ## An even number of deletes -/

theorem xor_odd (a b : ℕ) :
    (decide (a % 2 = 1) ^^ decide (b % 2 = 1)) = decide ((a + b) % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [Nat.add_mod, ha, hb]

theorem parity_replicate (k : ℕ) : Utmost.M5N4.parity (replicate k true) = decide (k % 2 = 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [replicate_succ]
    show (true ^^ Utmost.M5N4.parity (replicate k true)) = _
    rw [ih, show true = decide (1 % 2 = 1) from rfl, xor_odd, Nat.add_comm]

theorem parity_code (ks : List ℕ) : Utmost.M5N4.parity (Binary13.code ks) = decide (ks.sum % 2 = 1) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [code_cons, commands, Utmost.M5N4.parity_append, Utmost.M5N4.parity_append,
      parity_replicate, ih, sum_cons]
    show ((decide (k % 2 = 1) ^^ false) ^^ _) = _
    rw [Bool.xor_false, xor_odd]

theorem sum_pred (ks : List ℕ) (h : ∀ k ∈ ks, 0 < k) :
    (ks.map (· - 1)).sum + ks.length = ks.sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have hk := h k (by simp)
    have := ih (fun i hi => h i (by simp [hi]))
    simp only [map_cons, sum_cons, length_cons]
    omega

theorem parity_fused (P : Period) (hpos : ∀ k ∈ P.groups, 0 < k) :
    Utmost.M5N4.parity (fused P.groups) = false := by
  rw [fused, parity_code]
  have h₁ := sum_pred P.groups hpos
  have h₂ := P.power
  have h₃ := length_pos_of_ne_nil P.nonempty
  cases hd : P.d with
  | zero =>
    rw [hd, Nat.pow_zero] at h₂
    omega
  | succ d =>
    rw [hd, Nat.pow_succ] at h₂
    simp only [decide_eq_false_iff_not]
    omega

theorem fused_ne (P : Period) : fused P.groups ≠ [] := by
  obtain ⟨k, ks, he⟩ := exists_cons_of_ne_nil P.nonempty
  rw [he]
  simp [fused, code_cons, commands]

/-! ## Upstream's machine and this one -/

/-- The tape of `Utmost.M5N4.machine` for a period of upstream's program
    and a queue. -/
def encode (P : Period) (w : List Bool) : Utmost.Tape 4 :=
  Utmost.M5N4.tape (fused P.groups).tail (w.tail.map not) 1

/-- From a turn of upstream's program, and the tape `encode` of the same
    program and queue, the two machines halt together. -/
theorem halts_ready (P : Period) (hpos : ∀ k ∈ P.groups, 0 < k) (n g : ℕ) {w : List Bool}
    (hw : Good w) :
    Utmost.HaltsFrom Utmost.M5N4.machine Utmost.M5N4.qR (encode P w) ↔
      Halts step (P.ready n g w) := by
  have h₁ := (upstream_groups P.d).halts_iff (a := (P.groups, w)) (b := P.ready n g w)
    ⟨hpos, by rw [code_length, P.power], hw, n, g, rfl⟩
  have h₂ := groups_fused.halts_iff (a := (P.groups, w)) (b := (fused P.groups, w.tail.map not))
    ⟨hpos, P.nonempty, hw, rfl⟩
  rw [h₁, ← h₂, halts_opt]
  exact Utmost.M5N4.halts_iff _ _ 1 (parity_fused P hpos) (fused_ne P) (Nat.le_refl 1)

/-- Upstream's machine on its own input word, `P.input w`, and this one on
    `encode P w`. -/
theorem halts_input (P : Period) (hpos : ∀ k ∈ P.groups, 0 < k) {w : List Bool} (hw : Good w) :
    Utmost.HaltsFrom Utmost.M5N4.machine Utmost.M5N4.qR (encode P w) ↔
      Halts step (start (P.input w)) := by
  rw [halts_ready P hpos 0 0 hw]
  unfold Halts
  rw [reaches_eval (Relation.ReflTransGen.single (Period.enter P w))]

/-! ## A layout with its groups known -/

theorem groups_pos : ∀ {m L : ℕ} (p : Probes m L), 0 < m → ∀ k ∈ p.groups, 0 < k := by
  intro m
  induction m with
  | zero => intro L p hm; omega
  | succ m ih =>
    intro L p _
    cases m with
    | zero =>
      have hb := p.bound 0 (by omega)
      intro k hk
      simp [Probes.groups, Probes.partition] at hk
      omega
    | succ m =>
      have he : p.groups = p.cut 0 :: p.rest.groups := rfl
      intro k hk
      rw [he, mem_cons] at hk
      rcases hk with rfl | hk
      · exact p.pos 0 (by omega)
      · exact ih p.rest (by omega) k hk

/-- A layout for the rule `f`, built as upstream's `realizable` builds one,
    from a scale and an address taken by `Classical.choice`. -/
noncomputable def layout {A E : Type} [Fintype A] [Fintype E] (f : Rule A E) : Device f :=
  (Classical.choice (Classical.choose_spec (Address.exists_scale A E))).build f

theorem layout_pos {A E : Type} (iA : Fintype A) (iE : Fintype E) (f : Rule A E) :
    ∀ k ∈ (@layout A E iA iE f).period.groups, 0 < k :=
  groups_pos _ (Scale.tokens _)

section Hardware

open Binary14 Binary14.Solo

/-- The layout for the binary machine `M`, as upstream's `exists_hardware`
    makes it, but by `layout`. -/
noncomputable def hw {Q : Type} (M : Binary.Machine Q) : Stack.Hardware M := by
  classical
  let : Fintype (Control Q) := Fintype.ofList (Solo.machine M).states (Solo.machine M).covers
  let : Fintype Item := Fintype.ofList (Solo.machine M).values (Solo.machine M).contains
  exact layout (Modulo.convert (Solo.machine M)).plan.rule

theorem hw_pos {Q : Type} (M : Binary.Machine Q) : ∀ k ∈ (hw M).period.groups, 0 < k := by
  unfold hw
  exact layout_pos _ _ _

end Hardware

/-! ## The theorem upstream, for the machine with 5 states -/

/-- Every binary machine upstream, from every configuration, halts exactly
    when the machine with 5 states halts on `encode` of upstream's program
    and queue for it. -/
theorem universal {Q : Type} (M : Binary.Machine Q) (c : Binary.Config Q) :
    Utmost.HaltsFrom Utmost.M5N4.machine Utmost.M5N4.qR
      (encode (hw M).period (Stack.payload (hw M) c)) ↔ Halts M.step c := by
  have hg : Good (Stack.payload (hw M) c) := Device.good (hw M) _
  rw [halts_input _ (hw_pos M) hg]
  exact Stack.halts (hw M) c

/-- A standard universal Turing machine with 5 states and 4 symbols, from the
    one start state `C`.

    `noncomputable`: the layout of `M` in its tape is `hw`, taken by
    `Classical.choice`. -/
noncomputable def uniformWitness : Utmost.UniformUTMWitness Utmost.M5N4.machine where
  startState := Utmost.M5N4.qR
  encodeTape M q t := encode (hw (toBinary M)).period (Stack.payload (hw (toBinary M)) ⟨q, untape t⟩)
  correct M q t := (universal (toBinary M) ⟨q, untape t⟩).trans (halts_toBinary M q t)

/-! ## What the machine computes

`uniformWitness` takes its tapes from a layout chosen by `Classical.choice`,
and an encoding alone does not rule out one that writes a halting tape
exactly when the simulated machine halts. The statements here do, on
Mathlib's definitions, as `Upstream.M13N2.words_complete` does for the
machine with 13 states: the words on which the machine with 5 states halts
form a recursively enumerable set, and every recursively enumerable set
reduces to it by a primitive recursive map (`UTMs.REComplete`).

The reduction is upstream's (`UTMs.Binary13.fixed_program_complete`), with
the layout `hw` in place of upstream's `hardware`. Upstream's theorem names
its program only inside an existential, which says nothing of its groups, so
it is rebuilt here: `Stack.halts` and `Stack.payload_primrec` hold for any
layout, `hw`'s groups are positive (`hw_pos`) and its queues are `Good`
(`Device.good`), which is what `halts_input` asks. The recursive
enumerability of halting is `Upstream.halts_re`, for every machine here.

- `fixed_program_complete`: one register `reg`, and the queues behind it.
- `words_complete`: words over the four symbols, read left to right, with
  the head on the blank to their right, in `C`.
- `halting_complete`: all states and finite tapes.
-/

/-- The word `w`, read left to right, and the head on the blank to its
    right. -/
def input (w : List (Fin 4)) : Utmost.Tape 4 := ⟨w.reverse, Utmost.blank 4, []⟩

/-- The tape `Utmost.M5N4.tape reg w 1` as a word read left to right: the
    queue, one mark, the register and the end. -/
def written (reg w : List Bool) : List (Fin 4) :=
  ((Utmost.M5N4.Sym.x :: (reg.map Utmost.M5N4.Sym.bit ++ [Utmost.M5N4.Sym.x])).map
      Utmost.M5N4.sym ++ w.map fun b => Utmost.M5N4.sym (.bit b)).reverse

theorem tape_written (reg w : List Bool) :
    Utmost.M5N4.tape reg w 1 = input (written reg w) := by
  simp [Utmost.M5N4.tape, input, written, Utmost.Tape.atR]

/-- The run of `../lean/Universality/M5N4.lean` that ends in 25 steps, on
    the word `2 1 3 2 3`: the queue `0 1` with its front by the mark, the
    register `1` and the end. -/
example : Utmost.HaltsFrom Utmost.M5N4.machine Utmost.M5N4.qR (input [2, 1, 3, 2, 3]) :=
  ⟨25, by decide⟩

theorem input_primrec : Primrec input :=
  tape_primrec_mk Primrec.list_reverse (Primrec.const _) (Primrec.const [])

theorem written_primrec (reg : List Bool) : Primrec (written reg) :=
  Primrec.list_reverse.comp (Primrec.list_append.comp (Primrec.const _)
    (Primrec.list_map Primrec.id
      ((Primrec.dom_bool fun b => Utmost.M5N4.sym (.bit b)).comp Primrec.snd).to₂))

theorem words_re :
    REPred fun w : List (Fin 4) =>
      Utmost.HaltsFrom Utmost.M5N4.machine Utmost.M5N4.qR (input w) :=
  halts_re _ _ input_primrec

theorem program_re (reg : List Bool) :
    REPred fun w : List Bool =>
      Utmost.HaltsFrom Utmost.M5N4.machine Utmost.M5N4.qR (Utmost.M5N4.tape reg w 1) :=
  halts_re _ _ ((input_primrec.comp (written_primrec reg)).of_eq fun w => (tape_written reg w).symm)

/-- One register, and the queues behind it: the queues on which the machine
    halts are a complete recursively enumerable set. -/
theorem fixed_program_complete :
    ∃ reg : List Bool, REComplete fun w : List Bool =>
      Utmost.HaltsFrom Utmost.M5N4.machine Utmost.M5N4.qR (Utmost.M5N4.tape reg w 1) := by
  obtain ⟨Q, M, q, iw, hiw, h⟩ := Binary.Realizable.of_partrec universalEval_partrec
  refine ⟨(fused (hw M).period.groups).tail, ?_⟩
  refine universalEval_complete.transfer (program_re _)
    (f := fun n => (Stack.payload (hw M) (Binary.input q (iw n))).tail.map not)
    (Primrec.list_map (Primrec.list_tail.comp ((Stack.payload_primrec (hw M) q).comp hiw))
      (Primrec.not.comp Primrec.snd).to₂) ?_
  intro n
  have hg : Good (Stack.payload (hw M) (Binary.input q (iw n))) := Device.good (hw M) _
  exact ((h n).symm.trans (Stack.halts (hw M) _).symm).trans (halts_input _ (hw_pos M) hg).symm

/-- The words on which the machine halts, from `C` on the blank to their
    right, are recursively enumerable, and every recursively enumerable set
    reduces to them by a primitive recursive map. -/
theorem words_complete :
    REComplete fun w : List (Fin 4) =>
      Utmost.HaltsFrom Utmost.M5N4.machine Utmost.M5N4.qR (input w) := by
  obtain ⟨reg, h⟩ := fixed_program_complete
  exact h.transfer words_re (written_primrec reg) fun w => by rw [tape_written]

/-- The halting problem of the machine, over every state and finite tape. -/
theorem halting_complete :
    REComplete fun x : Fin 5 × Utmost.Tape 4 => Utmost.HaltsFrom Utmost.M5N4.machine x.1 x.2 :=
  words_complete.transfer (halting_re _) ((Primrec.const Utmost.M5N4.qR).pair input_primrec)
    fun _ => Iff.rfl

theorem words_undecidable :
    ¬ ComputablePred fun w : List (Fin 4) =>
      Utmost.HaltsFrom Utmost.M5N4.machine Utmost.M5N4.qR (input w) :=
  words_complete.undecidable

theorem halting_undecidable :
    ¬ ComputablePred fun x : Fin 5 × Utmost.Tape 4 => Utmost.HaltsFrom Utmost.M5N4.machine x.1 x.2 :=
  halting_complete.undecidable

end Upstream.M5N4
