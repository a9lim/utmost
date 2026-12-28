/-!
# `V37b` below mean 2 decides itself

`V37b` is the `(3, 7)` table of `universality/strict-chase.md` section 4. In
group form (`universality/7x3-variants.md` section 3) it runs a queue system:
the queue is a word over `{s, t}` (`false`, `true` here), the program a
cyclic list `q` of naturals with a pointer `p`, and a step, with
`e = q[p mod P]` (`entry`):

- if the queue holds a `t`, it is `s^a t r` (`lead`): halt if `a > e`, else
  the queue becomes `r t^(e - a) s` (`emit`) and the pointer `p + 1`;
- if it holds no `t`, it is `s^k`: halt if `k > e`, else the run *empties*.

The theorem (`halt_or_empty`, `halts_iff`): if `q.sum < 2 * q.length`, the
mean of the program is below 2, every run halts or empties within
`bound q w` steps, a number computed from the length and sum of `q` and the
`t` of the initial word. So halting is decided by running that many steps.

The proof is `universality/v37b-mean.md`. Number the `t` of the *stream*, the
initial word followed by every emission (`stream`); step `n` reads the `n`-th.
If `n` is past the initial word, its `t` was written by step `F n < n`, and
the `s` before it are those of the word and one per earlier emission
(`stream_prefix`, `written`). With the program's mean below 2 (`mean_bound`),
`n`, `F n` and `F (F n)` satisfy a recurrence whose gaps grow, while `F` at
most halves; so the chain `N, F N, F (F N), …` from `N = bound q w` stays
high for `P + 1` steps and its gaps outgrow it (`chain`, which is the
arithmetic alone).

The last section is the command level of the gate, which is what the table
runs: a run `1^(e + 1) 0` from a closed gate is one step of the group form
(`cmds_run`), so the theorem holds there too (`cmd_halt_or_empty`). The
machine itself is not modelled here.
-/

namespace Utmost

namespace V37b

open List (replicate)

/-! ## Prefix sums -/

/-- `psum f m = f 0 + ⋯ + f (m - 1)`. -/
def psum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => psum f m + f m

@[simp] theorem psum_zero (f : Nat → Nat) : psum f 0 = 0 := rfl

@[simp] theorem psum_succ (f : Nat → Nat) (m : Nat) : psum f (m + 1) = psum f m + f m := rfl

theorem psum_mono (f : Nat → Nat) {m : Nat} : ∀ {n : Nat}, m ≤ n → psum f m ≤ psum f n
  | 0, h => by
    have : m = 0 := by omega
    subst this
    exact Nat.le_refl _
  | n + 1, h => by
    by_cases hm : m ≤ n
    · have := psum_mono f hm
      simp only [psum_succ]
      omega
    · have : m = n + 1 := by omega
      subst this
      exact Nat.le_refl _

theorem psum_congr {f g : Nat → Nat} : ∀ {m : Nat}, (∀ i, i < m → f i = g i) →
    psum f m = psum g m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [psum_succ]
    rw [psum_congr (fun i hi => h i (by omega)), h m (by omega)]

/-- A shifted prefix sum. -/
theorem psum_shift (f : Nat → Nat) (p : Nat) :
    ∀ m, psum (fun i => f (p + i)) m + psum f p = psum f (p + m)
  | 0 => by simp
  | m + 1 => by
    have := psum_shift f p m
    rw [show p + (m + 1) = (p + m) + 1 from rfl]
    simp only [psum_succ]
    omega

/-- The first term out, by the end. -/
theorem psum_succ' (f : Nat → Nat) : ∀ m, psum f (m + 1) = f 0 + psum (fun i => f (i + 1)) m
  | 0 => by simp
  | m + 1 => by
    rw [psum_succ, psum_succ' f m, psum_succ]
    omega

/-- With `a ≤ e` throughout, the sums of `e - a` and `a` make the sum of `e`. -/
theorem psum_sub {a e : Nat → Nat} : ∀ {m : Nat}, (∀ i, i < m → a i ≤ e i) →
    psum (fun i => e i - a i) m + psum a m = psum e m
  | 0, _ => rfl
  | m + 1, h => by
    have := psum_sub (m := m) (fun i hi => h i (by omega))
    have := h m (by omega)
    simp only [psum_succ]
    omega

/-! ## The program -/

/-- The entry of the program `q` at the pointer `p`. -/
def entry (q : List Nat) (p : Nat) : Nat := q.getD (p % q.length) 0

theorem psum_getD : ∀ q : List Nat, psum (fun i => q.getD i 0) q.length = q.sum
  | [] => rfl
  | x :: q => by
    rw [List.length_cons, psum_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.sum_cons]
    rw [psum_getD q]

theorem entry_add_length (q : List Nat) (i : Nat) : entry q (i + q.length) = entry q i := by
  simp [entry, Nat.add_mod_right]

/-- One pass over the program from the start adds its sum. -/
theorem psum_entry_period (q : List Nat) :
    ∀ x, psum (entry q) (x + q.length) = psum (entry q) x + q.sum
  | 0 => by
    rw [Nat.zero_add, psum_zero, Nat.zero_add, ← psum_getD q]
    exact psum_congr fun i hi => by simp [entry, Nat.mod_eq_of_lt hi]
  | x + 1 => by
    have := psum_entry_period q x
    have h2 := entry_add_length q x
    rw [show x + 1 + q.length = (x + q.length) + 1 by omega]
    simp only [psum_succ]
    omega

/-- One pass from any pointer adds the sum. -/
theorem psum_window (q : List Nat) (p m : Nat) :
    psum (fun i => entry q (p + i)) (m + q.length)
      = psum (fun i => entry q (p + i)) m + q.sum := by
  have h1 := psum_shift (entry q) p (m + q.length)
  have h2 := psum_shift (entry q) p m
  have h3 := psum_entry_period q (p + m)
  rw [show p + (m + q.length) = (p + m) + q.length by omega] at h1
  omega

/-- The program's mean, one-sided: `P * Q m ≤ σ * m + P * σ`. -/
theorem psum_entry_le (q : List Nat) (p : Nat) (m : Nat) :
    q.length * psum (fun i => entry q (p + i)) m ≤ q.sum * m + q.length * q.sum := by
  rcases Nat.eq_zero_or_pos q.length with h0 | hl
  · rw [h0, Nat.zero_mul]
    exact Nat.zero_le _
  induction m using Nat.strongRecOn with
  | _ m ih =>
    by_cases hm : m < q.length
    · have h1 := psum_mono (fun i => entry q (p + i)) (Nat.le_of_lt hm)
      have h2 := psum_window q p 0
      rw [Nat.zero_add, psum_zero, Nat.zero_add] at h2
      rw [h2] at h1
      have := Nat.mul_le_mul_left q.length h1
      omega
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + q.length := ⟨m - q.length, by omega⟩
      have := ih m' (by omega)
      rw [psum_window, Nat.mul_add, Nat.mul_add, Nat.mul_comm q.sum q.length]
      omega

/-- The form the chain uses: `P * Q m + m ≤ 2 * (P * m) + D`, with `D = P * σ`. -/
theorem mean_bound (q : List Nat) (hq : q.sum < 2 * q.length) (p m : Nat) :
    q.length * psum (fun i => entry q (p + i)) m + m
      ≤ 2 * (q.length * m) + q.length * q.sum := by
  have h1 := psum_entry_le q p m
  have h2 : (q.sum + 1) * m ≤ (2 * q.length) * m := Nat.mul_le_mul_right m hq
  rw [Nat.succ_mul, Nat.mul_assoc] at h2
  omega

/-! ## The chain

The arithmetic of the proof, apart from any queue: `T k` is the number of
`t` written through step `k`, `A n` the `s` before the `n`-th `t`, `Q` the
prefix sums of the entries, and `F n` the step that wrote the `n`-th `t`. -/

/-- `iter F x j = F^[j] x`. -/
def iter (F : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | j + 1 => F (iter F x j)

/-- The constant of the recurrence. -/
def cst (P D X0 : Nat) : Nat := P * (X0 + 1) + D

/-- How high the chain stays. -/
def floor (P D X0 : Nat) : Nat := (P + 1) * cst P D X0 + X0 + 1

/-- The length of run no chain survives. -/
def chainBound (P D X0 : Nat) : Nat := 2 ^ (P + 1) * (floor P D X0 + (X0 + D))

theorem chain (P D X0 S0 N : Nat) (T A Q F : Nat → Nat)
    (hQ : ∀ m, P * Q m + m ≤ 2 * (P * m) + D)
    (hT : ∀ m, m ≤ N → T m + A m = X0 + Q m)
    (hF : ∀ n, X0 < n → n ≤ N → F n < n ∧ A n + 1 = S0 + F n ∧ n ≤ T (F n))
    (hN : chainBound P D X0 ≤ N) : False := by
  -- the program has an entry
  have hP : 1 ≤ P := by
    rcases Nat.eq_zero_or_pos P with h | h
    · subst h
      have := hQ (D + 1)
      simp only [Nat.zero_mul] at this
      omega
    · exact h
  -- `F` at most halves
  have halve : ∀ n, X0 < n → n ≤ N → n ≤ 2 * F n + X0 + D := by
    intro n h1 h2
    obtain ⟨hf, -, hn⟩ := hF n h1 h2
    have hTf := hT (F n) (by omega)
    have hq := hQ (F n)
    have h3 : P * n ≤ P * (X0 + Q (F n)) := Nat.mul_le_mul_left P (by omega)
    rw [Nat.mul_add] at h3
    have hD : D ≤ P * D := Nat.le_mul_of_pos_left D hP
    apply Nat.le_of_not_lt
    intro hlt
    have h4 : P * (2 * F n + X0 + D + 1) ≤ P * n := Nat.mul_le_mul_left P hlt
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm] at h4
    omega
  -- the recurrence
  have recur : ∀ n, X0 < n → n ≤ N → X0 < F n →
      P * n + P * F (F n) + F n ≤ 2 * (P * F n) + cst P D X0 := by
    intro n h1 h2 h3
    obtain ⟨hf, -, hn⟩ := hF n h1 h2
    obtain ⟨-, hA, -⟩ := hF (F n) h3 (by omega)
    have hTf := hT (F n) (by omega)
    have hq := hQ (F n)
    have h4 : P * (n + F (F n)) ≤ P * (X0 + 1 + Q (F n)) := Nat.mul_le_mul_left P (by omega)
    rw [Nat.mul_add, Nat.mul_add] at h4
    unfold cst
    omega
  let c := iter F N
  let L := floor P D X0
  let B := X0 + D
  have hL : X0 < L := by
    show X0 < (P + 1) * cst P D X0 + X0 + 1
    omega
  -- a chain element with `N + B ≤ 2 ^ j * (c j + B)` is at least `L`
  have large : ∀ j, j ≤ P + 1 → N + B ≤ 2 ^ j * (c j + B) → L ≤ c j := by
    intro j hj h
    have h1 : 2 ^ j ≤ 2 ^ (P + 1) := Nat.pow_le_pow_right (by omega) hj
    have h2 : 2 ^ j * (L + B) ≤ 2 ^ (P + 1) * (L + B) := Nat.mul_le_mul_right _ h1
    have h3 : 2 ^ j * (L + B) ≤ 2 ^ j * (c j + B) := by
      have : chainBound P D X0 = 2 ^ (P + 1) * (L + B) := rfl
      omega
    have := Nat.le_of_mul_le_mul_left h3 (Nat.two_pow_pos j)
    omega
  -- the chain stays high for `P + 1` steps
  have high : ∀ j, j ≤ P + 1 → c j ≤ N ∧ N + B ≤ 2 ^ j * (c j + B) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨Nat.le_refl _, by simp [c, iter]⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := large j (by omega) h2
      have hc : c (j + 1) = F (c j) := rfl
      obtain ⟨hf, -, -⟩ := hF (c j) (by omega) h1
      have hh := halve (c j) (by omega) h1
      refine ⟨by omega, ?_⟩
      have h4 : 2 ^ j * (c j + B) ≤ 2 ^ j * (2 * (c (j + 1) + B)) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.pow_succ, Nat.mul_assoc]
      omega
  have above : ∀ j, j ≤ P + 1 → X0 < c j ∧ c j ≤ N := by
    intro j hj
    obtain ⟨h1, h2⟩ := high j hj
    exact ⟨Nat.lt_of_lt_of_le hL (large j hj h2), h1⟩
  -- the gaps grow
  have gaps : ∀ j, j ≤ P + 1 →
      P * c (j + 1) + j * c j + P ≤ P * c j + j * cst P D X0 := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨h1, h2⟩ := above 0 (by omega)
      obtain ⟨hf, -, -⟩ := hF (c 0) h1 h2
      have hc : c 1 = F (c 0) := rfl
      have : P * (c 1 + 1) ≤ P * c 0 := Nat.mul_le_mul_left P (by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      simp only [Nat.zero_mul]
      omega
    | succ j ih =>
      intro hj
      have g := ih (by omega)
      obtain ⟨h1, h2⟩ := above j (by omega)
      obtain ⟨h3, h4⟩ := above (j + 1) hj
      have hc1 : c (j + 1) = F (c j) := rfl
      have hc2 : c (j + 1 + 1) = F (c (j + 1)) := rfl
      obtain ⟨hf, -, -⟩ := hF (c j) h1 h2
      have r := recur (c j) h1 h2 (by omega)
      rw [← hc1] at r
      rw [← hc2] at r
      have m1 : j * c (j + 1) ≤ j * c j := Nat.mul_le_mul_left j (by omega)
      rw [Nat.succ_mul, Nat.succ_mul]
      omega
  have g := gaps (P + 1) (Nat.le_refl _)
  have h1 := large (P + 1) (Nat.le_refl _) (high (P + 1) (Nat.le_refl _)).2
  rw [Nat.succ_mul] at g
  have : L = (P + 1) * cst P D X0 + X0 + 1 := rfl
  omega

/-! ## The stream -/

/-- What a step appends: `t^c s`. -/
def emit (c : Nat) : List Bool := replicate c true ++ [false]

/-- The initial word `w` followed by the emissions of the first `k` steps, the
`i`-th with `c i` letters `t`. -/
def stream (w : List Bool) (c : Nat → Nat) : Nat → List Bool
  | 0 => w
  | k + 1 => stream w c k ++ emit (c k)

theorem count_true_emit (c : Nat) : (emit c).count true = c := by
  simp [emit]

theorem count_true_stream (w : List Bool) (c : Nat → Nat) :
    ∀ k, (stream w c k).count true = w.count true + psum c k
  | 0 => by simp [stream]
  | k + 1 => by
    simp only [stream, List.count_append, count_true_emit, count_true_stream w c k, psum_succ]
    omega

theorem count_false_stream (w : List Bool) (c : Nat → Nat) :
    ∀ k, (stream w c k).count false = w.count false + k
  | 0 => by simp [stream]
  | k + 1 => by
    simp only [stream, List.count_append, count_false_stream w c k, emit]
    simp [List.count_replicate]
    omega

/-- A prefix of `t^c s` that ends in a `t` is all `t`, and at most `c` of them. -/
theorem emit_prefix : ∀ (u : List Bool) (c : Nat) (v : List Bool), u ++ true :: v = emit c →
    u.count true + 1 ≤ c ∧ u.count false = 0
  | [], 0, v, h => by simp [emit] at h
  | [], c + 1, _, _ => by simp
  | _ :: u, 0, v, h => by
    simp only [emit, replicate, List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.2 (by simp)
  | x :: u, c + 1, v, h => by
    simp only [emit, List.replicate_succ, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have := emit_prefix u c v h
    simp only [List.count_cons_self, List.count_cons, beq_iff_eq] at this ⊢
    simp
    omega

/-- Where the `t` after a prefix `u` of the stream was written: past the
initial word, by step `j + 1` for some `j < k`, after which the stream has
the `t`, and the `s` before it are the word's and one per earlier step. -/
theorem stream_prefix (w : List Bool) (c : Nat → Nat) : ∀ (k : Nat) (u v : List Bool),
    stream w c k = u ++ true :: v → w.count true < u.count true + 1 →
    ∃ j, j < k ∧ u.count false = w.count false + j ∧
      u.count true + 1 ≤ (stream w c (j + 1)).count true
  | 0, u, v, h, hx => by
    simp only [stream] at h
    subst h
    simp only [List.count_append, List.count_cons_self] at hx
    omega
  | k + 1, u, v, h, hx => by
    simp only [stream] at h
    have last : ∀ bs, u = stream w c k ++ bs → emit (c k) = bs ++ true :: v →
        ∃ j, j < k + 1 ∧ u.count false = w.count false + j ∧
          u.count true + 1 ≤ (stream w c (j + 1)).count true := by
      intro bs h1 h2
      obtain ⟨e1, e2⟩ := emit_prefix bs (c k) v h2.symm
      refine ⟨k, by omega, ?_, ?_⟩
      · rw [h1, List.count_append, count_false_stream, e2, Nat.add_zero]
      · rw [h1, stream, List.count_append, List.count_append, count_true_emit]
        omega
    rcases List.append_eq_append_iff.mp h.symm with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
    · cases as with
      | nil =>
        exact last [] (by simpa using h1.symm) (by simpa using h2.symm)
      | cons y as =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, -⟩ := h2
        obtain ⟨j, hj, h3, h4⟩ := stream_prefix w c k u as h1 hx
        exact ⟨j, by omega, h3, h4⟩
    · exact last bs h1 h2

/-! ## The queue system -/

/-- The leading group of a word: the number of `s` before its first `t`, and
what follows that `t`; none if it has no `t`. -/
def lead : List Bool → Option (Nat × List Bool)
  | [] => none
  | true :: r => some (0, r)
  | false :: r =>
    match lead r with
    | some (a, r') => some (a + 1, r')
    | none => none

theorem lead_some : ∀ {w : List Bool} {a : Nat} {r : List Bool},
    lead w = some (a, r) → w = replicate a false ++ true :: r
  | [], _, _, h => by simp [lead] at h
  | true :: _, _, _, h => by
    simp only [lead, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | false :: w, a, r, h => by
    simp only [lead] at h
    split at h
    · rename_i a' r' h'
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [lead_some h', List.replicate_succ, List.cons_append]
    · simp at h

/-- A state of the run. -/
inductive St
  | run (w : List Bool) (p : Nat)
  | halt
  | empty
  deriving DecidableEq

/-- One step of the program `q`. -/
def step (q : List Nat) : St → St
  | .run w p =>
    match lead w with
    | some (a, r) => if a ≤ entry q p then .run (r ++ emit (entry q p - a)) (p + 1) else .halt
    | none => if w.length ≤ entry q p then .empty else .halt
  | .halt => .halt
  | .empty => .empty

/-- The state after `k` steps. -/
def trace (q : List Nat) (s : St) : Nat → St
  | 0 => s
  | k + 1 => step q (trace q s k)

theorem step_run {q : List Nat} {s : St} {w' : List Bool} {p' : Nat} (h : step q s = .run w' p') :
    ∃ w p, s = .run w p ∧ ∃ a r, lead w = some (a, r) ∧ a ≤ entry q p ∧
      w' = r ++ emit (entry q p - a) ∧ p' = p + 1 := by
  cases s with
  | halt => simp [step] at h
  | empty => simp [step] at h
  | run w p =>
    refine ⟨w, p, rfl, ?_⟩
    simp only [step] at h
    split at h
    · rename_i a r hl
      split at h
      · rename_i ha
        simp only [St.run.injEq] at h
        exact ⟨a, r, hl, ha, h.1.symm, h.2.symm⟩
      · simp at h
    · split at h <;> simp at h

theorem trace_run_le {q : List Nat} {s : St} {k : Nat} :
    ∀ d, (∃ w p, trace q s (k + d) = .run w p) → ∃ w p, trace q s k = .run w p
  | 0, h => h
  | d + 1, ⟨w, p, h⟩ => by
    obtain ⟨w', p', h', -⟩ := step_run h
    exact trace_run_le d ⟨w', p', h'⟩

theorem trace_halt {q : List Nat} {s : St} {k : Nat} (h : trace q s k = .halt) :
    ∀ d, trace q s (k + d) = .halt
  | 0 => h
  | d + 1 => by rw [← Nat.add_assoc, trace, trace_halt h d, step]

theorem trace_empty {q : List Nat} {s : St} {k : Nat} (h : trace q s k = .empty) :
    ∀ d, trace q s (k + d) = .empty
  | 0 => h
  | d + 1 => by rw [← Nat.add_assoc, trace, trace_empty h d, step]

/-! ## A run as a stream -/

section Run

variable (q : List Nat) (w : List Bool) (p : Nat)

/-- The `s` the step `k` reads before its `t`. -/
def reads (k : Nat) : Nat :=
  match trace q (.run w p) k with
  | .run w' _ =>
    match lead w' with
    | some (a, _) => a
    | none => 0
  | _ => 0

/-- The `t` the step `k` writes. -/
def writes (k : Nat) : Nat := entry q (p + k) - reads q w p k

/-- After `k` steps the queue is what is left of the stream once the `k`
groups read so far are gone. -/
theorem invariant : ∀ k w' p', trace q (.run w p) k = .run w' p' →
    p' = p + k ∧ (∀ i, i < k → reads q w p i ≤ entry q (p + i)) ∧
    ∃ u, stream w (writes q w p) k = u ++ w' ∧ u.count true = k ∧
      u.count false = psum (reads q w p) k
  | 0, w', p', h => by
    simp only [trace, St.run.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), [], rfl, rfl, rfl⟩
  | k + 1, w'', p'', h => by
    obtain ⟨w', p', h1, a, r, hl, ha, rfl, rfl⟩ := step_run h
    obtain ⟨rfl, hr, u, hu, ht, hs⟩ := invariant k w' p' h1
    have hread : reads q w p k = a := by simp [reads, h1, hl]
    refine ⟨rfl, ?_, u ++ replicate a false ++ [true], ?_, ?_, ?_⟩
    · intro i hi
      by_cases hik : i < k
      · exact hr i hik
      · have : i = k := by omega
        subst this
        rw [hread]
        exact ha
    · rw [stream, hu, lead_some hl, writes, hread]
      simp
    · simp [ht, List.count_replicate]
    · simp [hs, hread]

/-- Each step past the initial word's `t` reads a `t` that an earlier step
wrote. -/
theorem written (k : Nat) (h : ∃ w' p', trace q (.run w p) (k + 1) = .run w' p')
    (hx : w.count true < k + 1) :
    ∃ j, j < k ∧ psum (reads q w p) (k + 1) = w.count false + j ∧
      k + 1 ≤ (stream w (writes q w p) (j + 1)).count true := by
  obtain ⟨w'', p'', h⟩ := h
  obtain ⟨w', p', h1, a, r, hl, -, -, -⟩ := step_run h
  obtain ⟨rfl, -, u, hu, ht, hs⟩ := invariant q w p k w' p' h1
  have hread : reads q w p k = a := by simp [reads, h1, hl]
  rw [lead_some hl, ← List.append_assoc] at hu
  have hc1 : (u ++ replicate a false).count true = k := by simp [ht, List.count_replicate]
  have hc2 : (u ++ replicate a false).count false = psum (reads q w p) (k + 1) := by
    simp [hs, hread]
  obtain ⟨j, hj, h3, h4⟩ := stream_prefix w (writes q w p) k _ r hu (by omega)
  exact ⟨j, hj, by omega, by omega⟩

end Run

/-! ## The theorem -/

/-- The number of steps within which a run of `q` from a word `w` halts or
empties, when the mean of `q` is below 2. -/
def bound (q : List Nat) (w : List Bool) : Nat :=
  chainBound q.length (q.length * q.sum) (w.count true)

/-- **A program of mean below 2 never runs for `bound q w` steps.** -/
theorem not_run (q : List Nat) (hq : q.sum < 2 * q.length) (w : List Bool) (p : Nat)
    (w' : List Bool) (p' : Nat) : trace q (.run w p) (bound q w) ≠ .run w' p' := by
  intro hrun
  let N := bound q w
  have hsurv : ∀ k, k ≤ N → ∃ w' p', trace q (.run w p) k = .run w' p' := by
    intro k hk
    have := trace_run_le (q := q) (s := .run w p) (k := k) (N - k)
      ⟨w', p', by rw [show k + (N - k) = N by omega]; exact hrun⟩
    exact this
  obtain ⟨-, hle, -⟩ := invariant q w p N w' p' hrun
  refine chain q.length (q.length * q.sum) (w.count true) (w.count false) N
    (fun m => (stream w (writes q w p) m).count true) (psum (reads q w p))
    (psum fun i => entry q (p + i)) (fun n => psum (reads q w p) n + 1 - w.count false)
    (mean_bound q hq p) ?_ ?_ (Nat.le_refl _)
  · intro m hm
    have := psum_sub (a := reads q w p) (e := fun i => entry q (p + i))
      (m := m) (fun i hi => hle i (by omega))
    simp only [count_true_stream]
    unfold writes at *
    omega
  · intro n h1 h2
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨j, hj, h3, h4⟩ := written q w p k (hsurv (k + 1) h2) h1
    refine ⟨by omega, by omega, ?_⟩
    rw [show psum (reads q w p) (k + 1) + 1 - w.count false = j + 1 by omega]
    exact h4

/-- **Every run of a program of mean below 2 halts or empties** within
`bound q w` steps. -/
theorem halt_or_empty (q : List Nat) (hq : q.sum < 2 * q.length) (w : List Bool) (p : Nat) :
    trace q (.run w p) (bound q w) = .halt ∨ trace q (.run w p) (bound q w) = .empty := by
  cases h : trace q (.run w p) (bound q w) with
  | run w' p' => exact absurd h (not_run q hq w p w' p')
  | halt => exact .inl rfl
  | empty => exact .inr rfl

/-- **The system decides itself below mean 2:** a run halts at some point
exactly when it has halted after `bound q w` steps. -/
theorem halts_iff (q : List Nat) (hq : q.sum < 2 * q.length) (w : List Bool) (p : Nat) :
    (∃ k, trace q (.run w p) k = .halt) ↔ trace q (.run w p) (bound q w) = .halt := by
  constructor
  · rintro ⟨k, hk⟩
    rcases halt_or_empty q hq w p with h | h
    · exact h
    · have h1 := trace_halt hk (bound q w)
      have h2 := trace_empty h k
      rw [Nat.add_comm] at h2
      rw [h1] at h2
      exact absurd h2 (by simp)
  · exact fun h => ⟨_, h⟩

/-! ## The command level

The gate of `strict-chase.md` section 4, which is what the table runs: a
closed gate halts on a `0` and dequeues on a `1`, opening if it took a `t`; an
open gate appends `s` and closes on a `0`, and appends `t` on a `1`. The
program is the cyclic string of runs `1^(e + 1) 0`, one per entry. A run from
a closed gate is one step of the group form (`cmds_run`), so the command
level halts or empties within `bound q w` runs too (`cmd_halt_or_empty`). -/

/-- A state of the command level: the queue and whether the gate is open. -/
inductive Cmd
  | run (w : List Bool) (g : Bool)
  | halt
  | empty
  deriving DecidableEq

/-- One command. -/
def cmd : Bool → Cmd → Cmd
  | _, .halt => .halt
  | _, .empty => .empty
  | false, .run _ false => .halt
  | true, .run [] false => .empty
  | true, .run (x :: w) false => .run w x
  | false, .run w true => .run (w ++ [false]) false
  | true, .run w true => .run (w ++ [true]) true

/-- A string of commands. -/
def cmds : List Bool → Cmd → Cmd
  | [], s => s
  | c :: cs, s => cmds cs (cmd c s)

/-- The run of an entry `e`: `1^(e + 1) 0`. -/
def runOf (e : Nat) : List Bool := replicate (e + 1) true ++ [false]

theorem cmds_append (cs ds : List Bool) (s : Cmd) : cmds (cs ++ ds) s = cmds ds (cmds cs s) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => exact ih _

theorem cmds_halt : ∀ cs, cmds cs .halt = .halt
  | [] => rfl
  | c :: cs => by cases c <;> exact cmds_halt cs

theorem cmds_empty : ∀ cs, cmds cs .empty = .empty
  | [] => rfl
  | c :: cs => by cases c <;> exact cmds_empty cs

/-- An open gate appends a `t` per `1`. -/
theorem cmds_open (w : List Bool) : ∀ k,
    cmds (replicate k true) (.run w true) = .run (w ++ replicate k true) true
  | 0 => by simp [cmds]
  | k + 1 => by
    rw [List.replicate_succ, cmds, cmd, cmds_open (w ++ [true]) k]
    simp

/-- A closed gate dequeues an `s` per `1` and stays closed. -/
theorem cmds_closed (w : List Bool) : ∀ k,
    cmds (replicate k true) (.run (replicate k false ++ w) false) = .run w false
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, cmds, cmd, cmds_closed w k]

theorem cmds_closed_le (w : List Bool) (k a : Nat) (h : k ≤ a) :
    cmds (replicate k true) (.run (replicate a false ++ w) false)
      = .run (replicate (a - k) false ++ w) false := by
  obtain ⟨d, rfl⟩ : ∃ d, a = k + d := ⟨a - k, by omega⟩
  rw [← List.replicate_append_replicate, List.append_assoc, cmds_closed, Nat.add_sub_cancel_left]

theorem lead_none : ∀ {w : List Bool}, lead w = none → w = replicate w.length false
  | [], _ => rfl
  | true :: _, h => by simp [lead] at h
  | false :: w, h => by
    simp only [lead] at h
    split at h
    · simp at h
    · rename_i h'
      rw [List.length_cons, List.replicate_succ, ← lead_none h']

/-- The state of the command level at a run boundary. -/
def toCmd : St → Cmd
  | .run w _ => .run w false
  | .halt => .halt
  | .empty => .empty

/-- **A run from a closed gate is one step of the group form.** -/
theorem cmds_run (q : List Nat) (w : List Bool) (p : Nat) :
    cmds (runOf (entry q p)) (.run w false) = toCmd (step q (.run w p)) := by
  unfold runOf
  simp only [step]
  split
  · rename_i a r hl
    rw [lead_some hl]
    split
    · rename_i ha
      rw [show entry q p + 1 = a + (1 + (entry q p - a)) by omega, ← List.replicate_append_replicate,
        ← List.replicate_append_replicate, List.append_assoc, List.append_assoc, cmds_append, cmds_closed,
        cmds_append, show replicate 1 true = [true] from rfl, cmds, cmd, cmds, cmds_append,
        cmds_open, cmds, cmd, cmds]
      simp [toCmd, emit]
    · rename_i ha
      rw [cmds_append, cmds_closed_le _ _ _ (by omega)]
      rfl
  · rename_i hl
    have hw := lead_none hl
    split
    · rename_i hk
      rw [hw, show entry q p + 1 = w.length + (1 + (entry q p - w.length)) by omega,
        ← List.replicate_append_replicate, List.append_assoc, cmds_append,
        show replicate w.length false = replicate w.length false ++ [] by simp, cmds_closed,
        ← List.replicate_append_replicate, List.append_assoc, cmds_append, show replicate 1 true = [true] from rfl,
        cmds, cmd, cmds, cmds_empty]
      rfl
    · rename_i hk
      rw [hw, show replicate w.length false = replicate w.length false ++ [] by simp,
        cmds_append, cmds_closed_le _ _ _ (by omega)]
      rfl

/-- The command level after `k` runs of the program from the pointer `p`. -/
def cmdTrace (q : List Nat) (w : List Bool) (p : Nat) : Nat → Cmd
  | 0 => .run w false
  | k + 1 => cmds (runOf (entry q (p + k))) (cmdTrace q w p k)

theorem cmdTrace_eq (q : List Nat) (w : List Bool) (p : Nat) : ∀ k,
    cmdTrace q w p k = toCmd (trace q (.run w p) k) ∧
      ∀ w' p', trace q (.run w p) k = .run w' p' → p' = p + k
  | 0 => ⟨rfl, fun _ _ h => by simp only [trace, St.run.injEq] at h; omega⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := cmdTrace_eq q w p k
    refine ⟨?_, fun w'' p'' h => ?_⟩
    · rw [cmdTrace, h1, trace]
      cases ht : trace q (.run w p) k with
      | run w' p' =>
        rw [h2 w' p' ht]
        exact cmds_run q w' (p + k)
      | halt => exact cmds_halt _
      | empty => exact cmds_empty _
    · obtain ⟨w', p', h3, -, -, -, -, -, rfl⟩ := step_run h
      rw [h2 w' p' h3]
      rfl

/-- **The command level halts or empties** within `bound q w` runs, for a
program of mean below 2. -/
theorem cmd_halt_or_empty (q : List Nat) (hq : q.sum < 2 * q.length) (w : List Bool) (p : Nat) :
    cmdTrace q w p (bound q w) = .halt ∨ cmdTrace q w p (bound q w) = .empty := by
  rw [(cmdTrace_eq q w p _).1]
  rcases halt_or_empty q hq w p with h | h <;> rw [h]
  · exact .inl rfl
  · exact .inr rfl

end V37b

end Utmost
