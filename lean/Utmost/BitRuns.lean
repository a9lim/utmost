import Utmost.V37b

/-!
# Four bit queues on a program of runs, and the weight each keeps

Four of the systems the 20-instruction `(7, 3)` tables run
(`universality/7x3-variants.md` section 1; `emit` and `Queue` in
`universality/scripts/7x3var/systems.py`) are bit queues driven by a cyclic
program of runs. The queue is a list of bits (`false` is `0`, `true` is `1`),
the program a list `runs` of naturals with a pointer `p`, and a step reads
the first bit `b` at the run `k = runs[p mod P]` (`V37b.entry`) and either
appends `emit s b k` and moves the pointer on, or halts; a step on the empty
queue *empties* the run. What a bit emits (`emit`):

| system | `1` at `k`                       | `0` at `k`                       |
|--------|----------------------------------|----------------------------------|
| `N1`   | `(0 1)^k`                        | `1 (0 1)^(k-1)`, halt at `k = 0` |
| `M0`   | `1 (0 1)^(k-1)`, halt at `k = 0` | `(0 1)^k`                        |
| `N0`   | `0 1^k`, halt at `k = 0`         | `1^k`                            |
| `M1`   | `1^k`                            | `0 1^k`, halt at `k = 0`         |

so at `k = 0` the bit that does not halt appends nothing.

**The weights.** Every emission at a run `k` has exactly `k` ones, whatever
the bit, so a weight of the queue moves by an amount that depends on `k`
alone: each read costs `cost s` and each unit of run gains `gain s`. With
`K n` the sum of the runs of the first `n` reads from the pointer `p`, while
the run is going (`weight`, and `weight_N1` … `weight_M1` written out):

    N1   |q| + #1(q) + 2 n = |w| + #1(w) + 3 K(n)
    N0   |q| + #1(q) + n   = |w| + #1(w) + 2 K(n)
    M0   #0(q) + n         = #0(w) + K(n)
    M1   #0(q)             = #0(w)

**The bounds.** Any `P` consecutive reads cover the program once, so
`K (a * P) = a * σ` with `σ = runs.sum`, from any pointer (`K_mul`). When
`gain s * σ < cost s * P` (`Drains`: `3σ < 2P` for `N1`, `2σ < P` for
`N0`, `σ < P` for `M0`, never for `M1`) each pass over the program takes at
least one off the weight, so a run still going after `a` passes has weight at
most `wt w - a` (`decay`). For `N1` and `N0` the weight is zero only on the
empty queue, so after `wt w` passes the queue is empty and the next step
empties the run; for `M0` no run goes `#0(w) + 1` passes. So every run
halts or empties within `bound s runs w` steps (`halt_or_empty`), and
halting is decided by running that many (`halts_iff`):

    N1, N0   (|w| + #1(w)) * P + 1
    M0       (#0(w) + 1) * P

`M1` keeps only `#0`, which bounds nothing here.
-/

namespace Utmost

namespace BitRuns

open List (replicate)
open V37b (psum psum_succ entry)

/-! ## The systems -/

/-- The four systems. -/
inductive Sys
  | N1
  | M0
  | N0
  | M1
  deriving DecidableEq, Repr

/-- `(0 1)^k`. -/
def alt : Nat → List Bool
  | 0 => []
  | k + 1 => false :: true :: alt k

@[simp] theorem length_alt : ∀ k, (alt k).length = 2 * k
  | 0 => rfl
  | k + 1 => by simp only [alt, List.length_cons, length_alt k]; omega

@[simp] theorem count_true_alt : ∀ k, (alt k).count true = k
  | 0 => rfl
  | k + 1 => by simp [alt, count_true_alt k]

@[simp] theorem count_false_alt : ∀ k, (alt k).count false = k
  | 0 => rfl
  | k + 1 => by simp [alt, count_false_alt k]

/-- What the bit `b` read at a run `k` appends, or `none` to halt. -/
def emit : Sys → Bool → Nat → Option (List Bool)
  | .N1, true, k => some (alt k)
  | .N1, false, 0 => none
  | .N1, false, k + 1 => some (true :: alt k)
  | .M0, false, k => some (alt k)
  | .M0, true, 0 => none
  | .M0, true, k + 1 => some (true :: alt k)
  | .N0, true, 0 => none
  | .N0, true, k + 1 => some (false :: replicate (k + 1) true)
  | .N0, false, k => some (replicate k true)
  | .M1, false, 0 => none
  | .M1, false, k + 1 => some (false :: replicate (k + 1) true)
  | .M1, true, k => some (replicate k true)

/-- A state of the run: a queue and a pointer, or an outcome. -/
inductive St
  | run (q : List Bool) (p : Nat)
  | halt
  | empty
  deriving DecidableEq, Repr

/-- One step of the system `s` on the program `runs`. -/
def step (s : Sys) (runs : List Nat) : St → St
  | .run [] _ => .empty
  | .run (b :: q) p =>
    match emit s b (entry runs p) with
    | some e => .run (q ++ e) (p + 1)
    | none => .halt
  | .halt => .halt
  | .empty => .empty

/-- The state after `n` steps. -/
def trace (s : Sys) (runs : List Nat) (st : St) : Nat → St
  | 0 => st
  | n + 1 => step s runs (trace s runs st n)

theorem step_run {s : Sys} {runs : List Nat} {st : St} {q' : List Bool} {p' : Nat}
    (h : step s runs st = .run q' p') :
    ∃ b q p e, st = .run (b :: q) p ∧ emit s b (entry runs p) = some e ∧
      q' = q ++ e ∧ p' = p + 1 := by
  match st, h with
  | .run [] _, h => simp [step] at h
  | .run (b :: q) p, h =>
    simp only [step] at h
    split at h
    · rename_i e he
      simp only [St.run.injEq] at h
      exact ⟨b, q, p, e, rfl, he, h.1.symm, h.2.symm⟩
    · simp at h
  | .halt, h => simp [step] at h
  | .empty, h => simp [step] at h

theorem trace_halt {s : Sys} {runs : List Nat} {st : St} {n : Nat}
    (h : trace s runs st n = .halt) : ∀ d, trace s runs st (n + d) = .halt
  | 0 => h
  | d + 1 => by rw [← Nat.add_assoc, trace, trace_halt h d, step]

theorem trace_empty {s : Sys} {runs : List Nat} {st : St} {n : Nat}
    (h : trace s runs st n = .empty) : ∀ d, trace s runs st (n + d) = .empty
  | 0 => h
  | d + 1 => by rw [← Nat.add_assoc, trace, trace_empty h d, step]

/-! ## The program -/

/-- `K runs p n`: the sum of the runs of the first `n` reads from the pointer
`p`. -/
def K (runs : List Nat) (p : Nat) (n : Nat) : Nat := psum (fun i => entry runs (p + i)) n

/-- **`a` passes over the program add `a` times its sum**, from any pointer. -/
theorem K_mul (runs : List Nat) (p : Nat) : ∀ a, K runs p (a * runs.length) = a * runs.sum
  | 0 => by simp [K]
  | a + 1 => by
    rw [K, Nat.succ_mul, V37b.psum_window, ← K, K_mul runs p a, Nat.succ_mul]

/-! ## The weights -/

/-- The weight the system keeps: `|q| + #1(q)` for `N1` and `N0`, `#0(q)`
for `M0` and `M1`. -/
def wt : Sys → List Bool → Nat
  | .N1, q => q.length + q.count true
  | .N0, q => q.length + q.count true
  | .M0, q => q.count false
  | .M1, q => q.count false

/-- What a read takes off the weight. -/
def cost : Sys → Nat
  | .N1 => 2
  | .N0 => 1
  | .M0 => 1
  | .M1 => 0

/-- What a unit of run adds to the weight. -/
def gain : Sys → Nat
  | .N1 => 3
  | .N0 => 2
  | .M0 => 1
  | .M1 => 0

/-- **One step moves the weight by `gain s * k - cost s`.** -/
theorem wt_emit {s : Sys} {b : Bool} {k : Nat} {e : List Bool} (h : emit s b k = some e)
    (q : List Bool) : wt s (q ++ e) + cost s = wt s (b :: q) + gain s * k := by
  cases s <;> cases b <;> cases k <;> simp only [emit, reduceCtorEq, Option.some.injEq] at h <;>
    subst h <;> simp [wt, cost, gain, List.count_replicate] <;> omega

/-- **The weight is a function of time** while the run is going, and the
pointer has moved once per step. -/
theorem weight (s : Sys) (runs : List Nat) (w : List Bool) (p : Nat) :
    ∀ n q p', trace s runs (.run w p) n = .run q p' →
      p' = p + n ∧ wt s q + cost s * n = wt s w + gain s * K runs p n
  | 0, q, p', h => by
    simp only [trace, St.run.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [K]
  | n + 1, q', p'', h => by
    obtain ⟨b, q, p', e, h1, he, rfl, rfl⟩ := step_run h
    obtain ⟨rfl, hw⟩ := weight s runs w p n (b :: q) p' h1
    have := wt_emit he q
    refine ⟨rfl, ?_⟩
    simp only [K, psum_succ] at hw ⊢
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

theorem weight_N1 (runs : List Nat) (w : List Bool) (p n : Nat) {q : List Bool} {p' : Nat}
    (h : trace .N1 runs (.run w p) n = .run q p') :
    q.length + q.count true + 2 * n = w.length + w.count true + 3 * K runs p n :=
  (weight .N1 runs w p n q p' h).2

theorem weight_N0 (runs : List Nat) (w : List Bool) (p n : Nat) {q : List Bool} {p' : Nat}
    (h : trace .N0 runs (.run w p) n = .run q p') :
    q.length + q.count true + n = w.length + w.count true + 2 * K runs p n := by
  have := (weight .N0 runs w p n q p' h).2
  simp only [wt, cost, gain, Nat.one_mul] at this
  exact this

theorem weight_M0 (runs : List Nat) (w : List Bool) (p n : Nat) {q : List Bool} {p' : Nat}
    (h : trace .M0 runs (.run w p) n = .run q p') :
    q.count false + n = w.count false + K runs p n := by
  have := (weight .M0 runs w p n q p' h).2
  simp only [wt, cost, gain, Nat.one_mul] at this
  exact this

theorem weight_M1 (runs : List Nat) (w : List Bool) (p n : Nat) {q : List Bool} {p' : Nat}
    (h : trace .M1 runs (.run w p) n = .run q p') :
    q.count false = w.count false := by
  have := (weight .M1 runs w p n q p' h).2
  simp only [wt, cost, gain, Nat.zero_mul, Nat.add_zero] at this
  exact this

/-! ## The bounds -/

/-- The mean condition: each pass over the program takes at least one off the
weight. -/
def Drains (s : Sys) (runs : List Nat) : Prop := gain s * runs.sum < cost s * runs.length

instance (s : Sys) (runs : List Nat) : Decidable (Drains s runs) :=
  inferInstanceAs (Decidable (_ < _))

theorem drains_N1 (runs : List Nat) : Drains .N1 runs ↔ 3 * runs.sum < 2 * runs.length :=
  Iff.rfl

theorem drains_N0 (runs : List Nat) : Drains .N0 runs ↔ 2 * runs.sum < runs.length := by
  simp [Drains, gain, cost]

theorem drains_M0 (runs : List Nat) : Drains .M0 runs ↔ runs.sum < runs.length := by
  simp [Drains, gain, cost]

theorem not_drains_M1 (runs : List Nat) : ¬ Drains .M1 runs := by
  simp [Drains, gain, cost]

/-- **A run still going after `a` passes has lost at least `a` of its
weight.** -/
theorem decay {s : Sys} {runs : List Nat} (hd : Drains s runs) (w : List Bool) (p a : Nat)
    {q : List Bool} {p' : Nat} (h : trace s runs (.run w p) (a * runs.length) = .run q p') :
    wt s q + a ≤ wt s w := by
  have hw := (weight s runs w p _ q p' h).2
  rw [K_mul, Nat.mul_left_comm (cost s), Nat.mul_left_comm (gain s)] at hw
  have h1 := Nat.mul_le_mul_left a hd
  rw [Nat.mul_succ] at h1
  omega

/-- The number of steps within which a run from `w` halts or empties, when
the system drains. `M1` never does, and its arm only completes the match. -/
def bound : Sys → List Nat → List Bool → Nat
  | .N1, runs, w => (w.length + w.count true) * runs.length + 1
  | .N0, runs, w => (w.length + w.count true) * runs.length + 1
  | .M0, runs, w => (w.count false + 1) * runs.length
  | .M1, runs, w => (w.count false + 1) * runs.length

/-- **Every run of a draining system halts or empties** within
`bound s runs w` steps. -/
theorem halt_or_empty {s : Sys} {runs : List Nat} (hd : Drains s runs) (w : List Bool)
    (p : Nat) :
    trace s runs (.run w p) (bound s runs w) = .halt ∨
      trace s runs (.run w p) (bound s runs w) = .empty := by
  -- `N1` and `N0`: after `wt w` passes the queue is empty
  have last : wt s = (fun q => q.length + q.count true) →
      bound s runs w = wt s w * runs.length + 1 →
      trace s runs (.run w p) (bound s runs w) = .halt ∨
        trace s runs (.run w p) (bound s runs w) = .empty := by
    intro hs hb
    rw [hb, trace]
    cases h : trace s runs (.run w p) (wt s w * runs.length) with
    | run q p' =>
      have := decay hd w p (wt s w) h
      rw [hs] at this
      have hq : q = [] := List.eq_nil_of_length_eq_zero (by simp at this; omega)
      subst hq
      exact .inr rfl
    | halt => exact .inl rfl
    | empty => exact .inr rfl
  cases s with
  | N1 => exact last rfl rfl
  | N0 => exact last rfl rfl
  | M0 =>
    cases h : trace .M0 runs (.run w p) (bound .M0 runs w) with
    | run q p' =>
      have := decay hd w p (w.count false + 1) h
      simp only [wt] at this
      omega
    | halt => exact .inl rfl
    | empty => exact .inr rfl
  | M1 => exact absurd hd (not_drains_M1 runs)

/-- **A draining system decides itself:** a run halts at some point exactly
when it has halted after `bound s runs w` steps. -/
theorem halts_iff {s : Sys} {runs : List Nat} (hd : Drains s runs) (w : List Bool) (p : Nat) :
    (∃ n, trace s runs (.run w p) n = .halt) ↔ trace s runs (.run w p) (bound s runs w) = .halt := by
  constructor
  · rintro ⟨n, hn⟩
    rcases halt_or_empty hd w p with h | h
    · exact h
    · have h1 := trace_halt hn (bound s runs w)
      have h2 := trace_empty h n
      rw [Nat.add_comm, h1] at h2
      exact absurd h2 (by simp)
  · exact fun h => ⟨_, h⟩

/-! ## Written out -/

theorem halt_or_empty_N1 (runs : List Nat) (h : 3 * runs.sum < 2 * runs.length)
    (w : List Bool) (p : Nat) :
    trace .N1 runs (.run w p) ((w.length + w.count true) * runs.length + 1) = .halt ∨
      trace .N1 runs (.run w p) ((w.length + w.count true) * runs.length + 1) = .empty :=
  halt_or_empty ((drains_N1 runs).2 h) w p

theorem halts_iff_N1 (runs : List Nat) (h : 3 * runs.sum < 2 * runs.length)
    (w : List Bool) (p : Nat) :
    (∃ n, trace .N1 runs (.run w p) n = .halt) ↔
      trace .N1 runs (.run w p) ((w.length + w.count true) * runs.length + 1) = .halt :=
  halts_iff ((drains_N1 runs).2 h) w p

theorem halt_or_empty_N0 (runs : List Nat) (h : 2 * runs.sum < runs.length)
    (w : List Bool) (p : Nat) :
    trace .N0 runs (.run w p) ((w.length + w.count true) * runs.length + 1) = .halt ∨
      trace .N0 runs (.run w p) ((w.length + w.count true) * runs.length + 1) = .empty :=
  halt_or_empty ((drains_N0 runs).2 h) w p

theorem halts_iff_N0 (runs : List Nat) (h : 2 * runs.sum < runs.length)
    (w : List Bool) (p : Nat) :
    (∃ n, trace .N0 runs (.run w p) n = .halt) ↔
      trace .N0 runs (.run w p) ((w.length + w.count true) * runs.length + 1) = .halt :=
  halts_iff ((drains_N0 runs).2 h) w p

theorem halt_or_empty_M0 (runs : List Nat) (h : runs.sum < runs.length)
    (w : List Bool) (p : Nat) :
    trace .M0 runs (.run w p) ((w.count false + 1) * runs.length) = .halt ∨
      trace .M0 runs (.run w p) ((w.count false + 1) * runs.length) = .empty :=
  halt_or_empty ((drains_M0 runs).2 h) w p

theorem halts_iff_M0 (runs : List Nat) (h : runs.sum < runs.length)
    (w : List Bool) (p : Nat) :
    (∃ n, trace .M0 runs (.run w p) n = .halt) ↔
      trace .M0 runs (.run w p) ((w.count false + 1) * runs.length) = .halt :=
  halts_iff ((drains_M0 runs).2 h) w p

end BitRuns

end Utmost
