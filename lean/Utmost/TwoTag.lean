import Utmost.Simulation

/-!
# 2-tag systems

The intermediate model for universality proofs. A 2-tag system over an
alphabet `α` gives each symbol either a production word or no production; a
symbol with none is a halting symbol. A word is halted when it has fewer than
two symbols or its first symbol is a halting symbol. Otherwise one step drops
the first two symbols and appends the production of the first.

The alphabet is a type parameter so that a translation can be written over a
structured alphabet and then moved to `Fin k` with `TwoTag.relabel`; the
bridge in `Utmost/CockeMinsky.lean` ends in `TwoTag (Fin k)`.

Besides the model this file has the tool every proof about a tag system needs,
the *pass*: reading a whole word once. A step reads the symbols at even
positions only, so a pass over `w` appends the productions of `evens w` in
order (`run_pass_even`). When `w` has odd length the last step also eats the
first symbol of what the pass produced (`run_pass_odd`), which is how a tag
system tests parity. `rep` writes the repeated blocks such words are made of,
with the lemmas that push `evens`, `odds` and `flatMap` through them.
-/

namespace Utmost

/-! ## Repeated blocks and alternate positions -/

section Lists

variable {α β : Type}

/-- `rep n blk t` is `n` copies of `blk` followed by `t`. -/
def rep : Nat → List α → List α → List α
  | 0, _, t => t
  | n + 1, blk, t => blk ++ rep n blk t

@[simp] theorem rep_zero (blk t : List α) : rep 0 blk t = t := rfl

@[simp] theorem rep_succ (n : Nat) (blk t : List α) :
    rep (n + 1) blk t = blk ++ rep n blk t := rfl

@[simp] theorem rep_append (n : Nat) (blk t u : List α) :
    rep n blk t ++ u = rep n blk (t ++ u) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, rep_succ, List.append_assoc, ih]

@[simp] theorem rep_rep (a b : Nat) (blk t : List α) :
    rep a blk (rep b blk t) = rep (a + b) blk t := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add, rep_succ, rep_succ, ih]

@[simp] theorem rep_pair_twice (n : Nat) (a b : α) (t : List α) :
    rep n [a, b, a, b] t = rep (2 * n) [a, b] t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 from by omega, rep_succ, rep_succ, rep_succ, ih]
    rfl

@[simp] theorem length_rep (n : Nat) (blk t : List α) :
    (rep n blk t).length = n * blk.length + t.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Nat.succ_mul]; omega

theorem mem_rep {n : Nat} {blk t : List α} {a : α} (h : a ∈ rep n blk t) :
    a ∈ blk ∨ a ∈ t := by
  induction n with
  | zero => exact Or.inr h
  | succ n ih =>
    rw [rep_succ, List.mem_append] at h
    cases h with
    | inl h => exact Or.inl h
    | inr h => exact ih h

@[simp] theorem flatMap_rep_singleton (f : α → List β) (n : Nat) (a : α) (t : List α) :
    (rep n [a] t).flatMap f = rep n (f a) (t.flatMap f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- The symbols at positions `0, 2, 4, …`. -/
def evens : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: l => a :: evens l

/-- The symbols at positions `1, 3, 5, …`. -/
def odds (l : List α) : List α := evens l.tail

@[simp] theorem evens_nil : evens ([] : List α) = [] := rfl

@[simp] theorem odds_nil : odds ([] : List α) = [] := rfl

@[simp] theorem evens_cons (a : α) (l : List α) : evens (a :: l) = a :: odds l := by
  cases l <;> rfl

@[simp] theorem odds_cons (a : α) (l : List α) : odds (a :: l) = evens l := rfl

@[simp] theorem evens_rep_pair (n : Nat) (a b : α) (t : List α) :
    evens (rep n [a, b] t) = rep n [a] (evens t) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp] theorem odds_rep_pair (n : Nat) (a b : α) (t : List α) :
    odds (rep n [a, b] t) = rep n [b] (odds t) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp] theorem evens_rep_singleton (n : Nat) (a : α) (t : List α) :
    evens (rep (2 * n) [a] t) = rep n [a] (evens t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 from by omega]
    simp [ih]

@[simp] theorem odds_rep_singleton (n : Nat) (a : α) (t : List α) :
    odds (rep (2 * n) [a] t) = rep n [a] (odds t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 from by omega]
    simp [ih]

end Lists

/-! ## The model -/

/-- A 2-tag system over the alphabet `α`: each symbol has a production word,
    or none, which makes it a halting symbol. -/
structure TwoTag (α : Type) where
  prod : α → Option (List α)

namespace TwoTag

variable {α β : Type}

/-- A word is halted when it has fewer than two symbols or starts with a
    halting symbol. -/
def isHalted (S : TwoTag α) : List α → Bool
  | a :: _ :: _ => (S.prod a).isNone
  | _ => true

/-- One step: drop the first two symbols and append the production of the
    first. A halted word is left as it is. -/
def step (S : TwoTag α) : List α → List α
  | a :: b :: rest =>
    match S.prod a with
    | none => a :: b :: rest
    | some p => rest ++ p
  | w => w

/-- Iterate `step` exactly `k` times. -/
def run (S : TwoTag α) : Nat → List α → List α
  | 0, w => w
  | k + 1, w => run S k (step S w)

/-- The word `w` eventually reaches a halted word. -/
def Halts (S : TwoTag α) (w : List α) : Prop :=
  ∃ k, S.isHalted (S.run k w) = true

/-- The production of a symbol, empty for a halting symbol. -/
def out (S : TwoTag α) (a : α) : List α := (S.prod a).getD []

theorem run_eq_iter (S : TwoTag α) (k : Nat) (w : List α) : S.run k w = iter S.step k w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => exact ih (S.step w)

theorem run_add (S : TwoTag α) (a b : Nat) (w : List α) :
    S.run (a + b) w = S.run b (S.run a w) := by
  rw [run_eq_iter, run_eq_iter, run_eq_iter, iter_add]

theorem halts_iff_iter (S : TwoTag α) (w : List α) :
    S.Halts w ↔ ∃ k, S.isHalted (iter S.step k w) = true := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← run_eq_iter]; exact hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [run_eq_iter]; exact hk⟩

/-- A halted word does not move. -/
theorem step_of_isHalted (S : TwoTag α) (w : List α) (h : S.isHalted w = true) :
    S.step w = w := by
  match w with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest =>
    simp only [isHalted] at h
    simp only [step]
    cases hp : S.prod a with
    | none => rfl
    | some p => rw [hp] at h; exact absurd h (by simp)

theorem isHalted_step (S : TwoTag α) (w : List α) (h : S.isHalted w = true) :
    S.isHalted (S.step w) = true := by
  rw [step_of_isHalted S w h]
  exact h

theorem run_of_isHalted (S : TwoTag α) (k : Nat) (w : List α) (h : S.isHalted w = true) :
    S.run k w = w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show S.run k (S.step w) = w
    rw [step_of_isHalted S w h, ih]

/-- The step from a word that starts with a symbol that has a production. -/
theorem step_cons_cons (S : TwoTag α) (a b : α) (rest : List α)
    (h : (S.prod a).isSome = true) : S.step (a :: b :: rest) = rest ++ S.out a := by
  simp only [step, out]
  cases hp : S.prod a with
  | none => rw [hp] at h; exact absurd h (by simp)
  | some p => rfl

/-! ## Reaching a word in at least one step -/

/-- `w'` is reached from `w` in at least one step. -/
def Steps (S : TwoTag α) (w w' : List α) : Prop :=
  ∃ k, 0 < k ∧ S.run k w = w'

theorem Steps.trans {S : TwoTag α} {u v w : List α} (h₁ : S.Steps u v) (h₂ : S.Steps v w) :
    S.Steps u w := by
  obtain ⟨a, ha, rfl⟩ := h₁
  obtain ⟨b, _, rfl⟩ := h₂
  exact ⟨a + b, by omega, run_add S a b u⟩

/-! ## Passes -/

/-- Reading an even-length word `w` in front of `acc` appends the productions
    of the symbols at its even positions. -/
theorem run_pass_even_acc (S : TwoTag α) (n : Nat) (w acc : List α) (hlen : w.length = 2 * n)
    (hw : ∀ a ∈ evens w, (S.prod a).isSome = true) :
    S.run n (w ++ acc) = acc ++ (evens w).flatMap S.out := by
  induction n generalizing w acc with
  | zero =>
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [run]
  | succ n ih =>
    match w, hlen with
    | a :: b :: w', hlen =>
      have ha : (S.prod a).isSome = true := hw a (by simp)
      have hw' : ∀ c ∈ evens w', (S.prod c).isSome = true := by
        intro c hc
        exact hw c (by simp [hc])
      show S.run n (S.step (a :: b :: (w' ++ acc))) = _
      rw [step_cons_cons S a b _ ha, List.append_assoc,
        ih w' (acc ++ S.out a) (by simp at hlen; omega) hw']
      simp

/-- Reading an odd-length word `w` in front of a nonempty `acc`: the last step
    drops the first symbol of what has been appended. -/
theorem run_pass_odd_acc (S : TwoTag α) (n : Nat) (w acc : List α)
    (hlen : w.length = 2 * n + 1) (hacc : acc ≠ [])
    (hw : ∀ a ∈ evens w, (S.prod a).isSome = true) :
    S.run (n + 1) (w ++ acc) = (acc ++ (evens w).flatMap S.out).tail := by
  induction n generalizing w acc with
  | zero =>
    match w, hlen, acc, hacc with
    | [a], _, b :: rest, _ =>
      have ha : (S.prod a).isSome = true := hw a (by simp)
      show S.step (a :: b :: rest) = _
      rw [step_cons_cons S a b _ ha]
      simp
  | succ n ih =>
    match w, hlen with
    | a :: b :: w', hlen =>
      have ha : (S.prod a).isSome = true := hw a (by simp)
      have hw' : ∀ c ∈ evens w', (S.prod c).isSome = true := by
        intro c hc
        exact hw c (by simp [hc])
      show S.run (n + 1) (S.step (a :: b :: (w' ++ acc))) = _
      rw [step_cons_cons S a b _ ha, List.append_assoc,
        ih w' (acc ++ S.out a) (by simp at hlen; omega) (by simp [hacc]) hw']
      simp

/-- A pass over a word of even length. -/
theorem run_pass_even (S : TwoTag α) (w : List α) (hlen : w.length % 2 = 0)
    (hw : ∀ a ∈ evens w, (S.prod a).isSome = true) :
    S.run (w.length / 2) w = (evens w).flatMap S.out := by
  have h := run_pass_even_acc S (w.length / 2) w [] (by omega) hw
  simpa using h

/-- A pass over a word of odd length, at least three, whose first symbol has a
    nonempty production. -/
theorem run_pass_odd (S : TwoTag α) (a : α) (w : List α) (hlen : w.length % 2 = 0)
    (h2 : 2 ≤ w.length) (ha : S.out a ≠ [])
    (hw : ∀ c ∈ evens (a :: w), (S.prod c).isSome = true) :
    S.run (w.length / 2 + 1) (a :: w) = ((evens (a :: w)).flatMap S.out).tail := by
  match w, h2 with
  | b :: w', _ =>
    have ha' : (S.prod a).isSome = true := hw a (by simp)
    have hw' : ∀ c ∈ evens w', (S.prod c).isSome = true := by
      intro c hc
      exact hw c (by simp [hc])
    have hl : (b :: w').length / 2 + 1 = (w'.length / 2 + 1) + 1 := by
      simp only [List.length_cons] at hlen ⊢
      omega
    rw [hl]
    show S.run (w'.length / 2 + 1) (S.step (a :: b :: w')) = _
    rw [step_cons_cons S a b _ ha']
    have h := run_pass_odd_acc S (w'.length / 2) w' (S.out a)
      (by simp only [List.length_cons] at hlen; omega) ha hw'
    rw [h]
    simp

theorem Steps.pass_even {S : TwoTag α} {w : List α} (hlen : w.length % 2 = 0)
    (h2 : 2 ≤ w.length) (hw : ∀ a ∈ evens w, (S.prod a).isSome = true) :
    S.Steps w ((evens w).flatMap S.out) :=
  ⟨w.length / 2, by omega, run_pass_even S w hlen hw⟩

theorem Steps.pass_odd {S : TwoTag α} {a : α} {w : List α} (hlen : w.length % 2 = 0)
    (h2 : 2 ≤ w.length) (ha : S.out a ≠ [])
    (hw : ∀ c ∈ evens (a :: w), (S.prod c).isSome = true) :
    S.Steps (a :: w) ((evens (a :: w)).flatMap S.out).tail :=
  ⟨w.length / 2 + 1, by omega, run_pass_odd S a w hlen h2 ha hw⟩

/-! ## Renaming the alphabet -/

/-- The system `S` with each symbol `a` renamed to `enc a`. Symbols outside
    the image of `enc` behave as their `dec`. -/
def relabel (S : TwoTag α) (enc : α → β) (dec : β → α) : TwoTag β where
  prod b := (S.prod (dec b)).map (List.map enc)

theorem step_relabel (S : TwoTag α) (enc : α → β) (dec : β → α) (h : ∀ a, dec (enc a) = a)
    (w : List α) : (S.relabel enc dec).step (w.map enc) = (S.step w).map enc := by
  match w with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest =>
    simp only [List.map_cons, step, relabel, h]
    cases S.prod a with
    | none => rfl
    | some p => simp

theorem isHalted_relabel (S : TwoTag α) (enc : α → β) (dec : β → α) (h : ∀ a, dec (enc a) = a)
    (w : List α) : (S.relabel enc dec).isHalted (w.map enc) = S.isHalted w := by
  match w with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest =>
    simp only [List.map_cons, isHalted, relabel, h]
    cases S.prod a <;> rfl

theorem run_relabel (S : TwoTag α) (enc : α → β) (dec : β → α) (h : ∀ a, dec (enc a) = a)
    (k : Nat) (w : List α) : (S.relabel enc dec).run k (w.map enc) = (S.run k w).map enc := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    show (S.relabel enc dec).run k ((S.relabel enc dec).step (w.map enc)) = _
    rw [step_relabel S enc dec h, ih]
    rfl

/-- Renaming the alphabet along an injection with a left inverse does not
    change halting. -/
theorem halts_relabel (S : TwoTag α) (enc : α → β) (dec : β → α) (h : ∀ a, dec (enc a) = a)
    (w : List α) : (S.relabel enc dec).Halts (w.map enc) ↔ S.Halts w := by
  constructor
  · rintro ⟨k, hk⟩
    rw [run_relabel S enc dec h, isHalted_relabel S enc dec h] at hk
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [run_relabel S enc dec h, isHalted_relabel S enc dec h]
    exact hk

end TwoTag

end Utmost
