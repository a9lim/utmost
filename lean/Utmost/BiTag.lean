import Utmost.Simulation

/-!
# Bi-tag systems

The intermediate model of Neary and Woods, "Four small universal Turing
machines" (2009, Definitions 2.2 and 2.3), which their machines for `(15, 2)`,
`(9, 3)`, `(6, 4)` and `(5, 5)` simulate. The executable reference is
`src/universal/bitag.rs`; this file follows it.

A bi-tag system has two disjoint alphabets, data symbols `α` (the paper's `A`)
and control symbols `ε` (the paper's `E`). A word is a list of symbols of
either kind. One step looks at the front of the word:

- a data symbol `a` is moved to the back unchanged (`P(a) = a`);
- a control symbol `e` that has productions, with a data symbol `a` behind it:
  both are removed and `P(e, a)` is appended, which is `a_k e_m` or
  `a_v a_k e_m`;
- anything else is left alone.

A control symbol with no productions is a halting symbol, and a word is halted
exactly when its first symbol is one. So the two ways a word can stop moving
are kept apart: a halted word, and a word that is stuck because it is not a
configuration (empty, or a control symbol at the front with no data symbol
behind it). A stuck word never halts, and neither does a word of data symbols
only, which rotates for ever. `src/universal/bitag.rs` reports the first as
`Halted` and the second as `Stuck`.

A configuration (`IsConfig`) is a word with exactly one control symbol. A step
keeps a configuration a configuration and never shortens a word. (The paper's
configurations also hold a data symbol; `Normal` asks for two.)

As with `TwoTag`, the alphabets are type parameters so that a translation can
be written over structured alphabets and moved to `Fin a` and `Fin e` with
`BiTag.relabel`.

The useful way to read a bi-tag system is as a machine with a queue: the
control symbol is its state, and each time it comes to the front it takes the
data symbol at the front of the queue and puts one or two at the back. The
steps in between only rotate the word. `Steps.ctl` is that reading.

`Normal` is the class a simulating machine may rely on: the last control
symbol is the only halting one and is not the only control symbol, and the
word is a configuration of at least three symbols. It is closed under `step`
(`Normal.step`), and a word in it is never stuck (`Normal.not_stuck`).
-/

namespace Utmost

/-- A symbol of a bi-tag word: a data symbol or a control symbol. -/
inductive BiTag.Sym (α ε : Type) where
  | a (i : α)
  | e (j : ε)
  deriving DecidableEq, Repr

/-- The value of `P(e, a)`: `a_k e_m` or `a_v a_k e_m`. -/
inductive BiTag.Prod (α ε : Type) where
  | one (k : α) (m : ε)
  | two (v k : α) (m : ε)
  deriving DecidableEq, Repr

/-- A bi-tag system over data symbols `α` and control symbols `ε`: each control
    symbol has a production for every data symbol, or none at all, which makes
    it a halting symbol. -/
structure BiTag (α ε : Type) where
  prod : ε → Option (α → BiTag.Prod α ε)

namespace BiTag

variable {α ε α' ε' : Type}

namespace Prod

/-- The data symbols a production appends. -/
def data : Prod α ε → List α
  | .one k _ => [k]
  | .two v k _ => [v, k]

/-- The control symbol a production appends. -/
def next : Prod α ε → ε
  | .one _ m => m
  | .two _ _ m => m

/-- The word a production appends: its data symbols, then its control symbol. -/
def word (p : Prod α ε) : List (Sym α ε) := p.data.map .a ++ [.e p.next]

def map (fa : α → α') (fe : ε → ε') : Prod α ε → Prod α' ε'
  | .one k m => .one (fa k) (fe m)
  | .two v k m => .two (fa v) (fa k) (fe m)

theorem data_length_pos (p : Prod α ε) : 0 < p.data.length := by
  cases p <;> simp [data]

theorem data_length_le (p : Prod α ε) : p.data.length ≤ 2 := by
  cases p <;> simp [data]

@[simp] theorem data_map (fa : α → α') (fe : ε → ε') (p : Prod α ε) :
    (p.map fa fe).data = p.data.map fa := by
  cases p <;> rfl

@[simp] theorem next_map (fa : α → α') (fe : ε → ε') (p : Prod α ε) :
    (p.map fa fe).next = fe p.next := by
  cases p <;> rfl

end Prod

def Sym.map (fa : α → α') (fe : ε → ε') : Sym α ε → Sym α' ε'
  | .a i => .a (fa i)
  | .e j => .e (fe j)

theorem Prod.word_map (fa : α → α') (fe : ε → ε') (p : Prod α ε) :
    (p.map fa fe).word = p.word.map (Sym.map fa fe) := by
  cases p <;> rfl

/-! ## The model -/

/-- A word is halted when its first symbol is a halting control symbol. -/
def isHalted (B : BiTag α ε) : List (Sym α ε) → Bool
  | .e j :: _ => (B.prod j).isNone
  | _ => false

/-- One step. A data symbol at the front moves to the back. A control symbol
    at the front that has productions is removed together with the data symbol
    behind it, and their production is appended. Every other word is left as
    it is: a halted word, and a word that is not a configuration. -/
def step (B : BiTag α ε) : List (Sym α ε) → List (Sym α ε)
  | .a i :: rest => rest ++ [.a i]
  | .e j :: .a i :: rest =>
    match B.prod j with
    | none => .e j :: .a i :: rest
    | some f => rest ++ (f i).word
  | w => w

/-- Iterate `step` exactly `k` times. -/
def run (B : BiTag α ε) : Nat → List (Sym α ε) → List (Sym α ε)
  | 0, w => w
  | k + 1, w => run B k (step B w)

/-- The word `w` eventually has a halting control symbol at its front. -/
def Halts (B : BiTag α ε) (w : List (Sym α ε)) : Prop :=
  ∃ k, B.isHalted (B.run k w) = true

theorem run_eq_iter (B : BiTag α ε) (k : Nat) (w : List (Sym α ε)) :
    B.run k w = iter B.step k w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => exact ih (B.step w)

theorem run_add (B : BiTag α ε) (a b : Nat) (w : List (Sym α ε)) :
    B.run (a + b) w = B.run b (B.run a w) := by
  rw [run_eq_iter, run_eq_iter, run_eq_iter, iter_add]

theorem halts_iff_iter (B : BiTag α ε) (w : List (Sym α ε)) :
    B.Halts w ↔ ∃ k, B.isHalted (iter B.step k w) = true := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← run_eq_iter]; exact hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [run_eq_iter]; exact hk⟩

@[simp] theorem step_a (B : BiTag α ε) (i : α) (rest : List (Sym α ε)) :
    B.step (.a i :: rest) = rest ++ [.a i] := rfl

/-- The step from a control symbol that has productions and the data symbol
    behind it. -/
theorem step_e (B : BiTag α ε) {j : ε} {f : α → Prod α ε} (h : B.prod j = some f) (i : α)
    (rest : List (Sym α ε)) : B.step (.e j :: .a i :: rest) = rest ++ (f i).word := by
  simp only [step, h]

/-- A halted word does not move. -/
theorem step_of_isHalted (B : BiTag α ε) (w : List (Sym α ε)) (h : B.isHalted w = true) :
    B.step w = w := by
  match w with
  | [] => rfl
  | .a _ :: _ => exact absurd h (by simp [isHalted])
  | [.e _] => rfl
  | .e _ :: .e _ :: _ => rfl
  | .e j :: .a i :: rest =>
    simp only [isHalted] at h
    simp only [step]
    cases hp : B.prod j with
    | none => rfl
    | some f => rw [hp] at h; exact absurd h (by simp)

theorem isHalted_step (B : BiTag α ε) (w : List (Sym α ε)) (h : B.isHalted w = true) :
    B.isHalted (B.step w) = true := by
  rw [step_of_isHalted B w h]
  exact h

theorem run_of_isHalted (B : BiTag α ε) (k : Nat) (w : List (Sym α ε))
    (h : B.isHalted w = true) : B.run k w = w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show B.run k (B.step w) = w
    rw [step_of_isHalted B w h, ih]

/-- A step never shortens a word. -/
theorem length_le_step (B : BiTag α ε) (w : List (Sym α ε)) :
    w.length ≤ (B.step w).length := by
  match w with
  | [] => exact Nat.le_refl _
  | .a _ :: _ => simp
  | [.e _] => exact Nat.le_refl _
  | .e _ :: .e _ :: _ => exact Nat.le_refl _
  | .e j :: .a i :: rest =>
    cases hp : B.prod j with
    | none => simp [step, hp]
    | some f =>
      have := (f i).data_length_pos
      simp [step, hp, Prod.word]
      omega

theorem length_le_run (B : BiTag α ε) (k : Nat) (w : List (Sym α ε)) :
    w.length ≤ (B.run k w).length := by
  induction k generalizing w with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (length_le_step B w) (ih (B.step w))

/-! ## Reaching a word in at least one step -/

/-- `w'` is reached from `w` in at least one step. -/
def Steps (B : BiTag α ε) (w w' : List (Sym α ε)) : Prop :=
  ∃ k, 0 < k ∧ B.run k w = w'

theorem Steps.trans {B : BiTag α ε} {u v w : List (Sym α ε)} (h₁ : B.Steps u v)
    (h₂ : B.Steps v w) : B.Steps u w := by
  obtain ⟨a, ha, rfl⟩ := h₁
  obtain ⟨b, _, rfl⟩ := h₂
  exact ⟨a + b, by omega, run_add B a b u⟩

theorem Steps.iter {B : BiTag α ε} {w w' : List (Sym α ε)} (h : B.Steps w w') :
    ∃ k, 0 < k ∧ Utmost.iter B.step k w = w' := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨k, hk, (run_eq_iter B k w).symm⟩

/-- Data symbols at the front of a word rotate to its back, one per step. -/
theorem run_data (B : BiTag α ε) (u : List α) (rest : List (Sym α ε)) :
    B.run u.length (u.map .a ++ rest) = rest ++ u.map .a := by
  induction u generalizing rest with
  | nil => simp [run]
  | cons i u ih =>
    show B.run u.length (B.step (.a i :: (u.map .a ++ rest))) = _
    rw [step_a, List.append_assoc, ih]
    simp

/-- The queue reading of a bi-tag system. With the control symbol `j` at the
    front and the data symbols `i :: s` behind it, the system reaches the word
    with the next control symbol at the front, `i` taken from the front of the
    queue and the data of `P(j, i)` put at its back. -/
theorem Steps.ctl (B : BiTag α ε) {j : ε} {f : α → Prod α ε} (h : B.prod j = some f) (i : α)
    (s : List α) :
    B.Steps (.e j :: .a i :: s.map .a) (.e (f i).next :: (s ++ (f i).data).map .a) := by
  refine ⟨(s ++ (f i).data).length + 1, by omega, ?_⟩
  show B.run (s ++ (f i).data).length (B.step (.e j :: .a i :: s.map .a)) = _
  rw [step_e B h, Prod.word, ← List.append_assoc, ← List.map_append, run_data]
  rfl

/-! ## Configurations -/

/-- A configuration: a word with exactly one control symbol. -/
def IsConfig (w : List (Sym α ε)) : Prop :=
  ∃ (u : List α) (j : ε) (v : List α), w = u.map .a ++ .e j :: v.map .a

theorem IsConfig.step (B : BiTag α ε) {w : List (Sym α ε)} (h : IsConfig w) :
    IsConfig (B.step w) := by
  obtain ⟨u, j, v, rfl⟩ := h
  cases u with
  | cons i u => exact ⟨u, j, v ++ [i], by simp⟩
  | nil =>
    cases v with
    | nil => exact ⟨[], j, [], rfl⟩
    | cons i v =>
      cases hp : B.prod j with
      | none => exact ⟨[], j, i :: v, by simp [BiTag.step, hp]⟩
      | some f =>
        refine ⟨v ++ (f i).data, (f i).next, [], ?_⟩
        show B.step (.e j :: .a i :: v.map .a) = _
        rw [step_e B hp]
        simp [Prod.word]

theorem IsConfig.run (B : BiTag α ε) (k : Nat) {w : List (Sym α ε)} (h : IsConfig w) :
    IsConfig (B.run k w) := by
  induction k generalizing w with
  | zero => exact h
  | succ k ih => exact ih (h.step B)

/-! ## Renaming the alphabets -/

/-- The system `B` with each data symbol `i` renamed to `encA i` and each
    control symbol `j` to `encE j`. Symbols outside the images behave as their
    `decA` and `decE`. -/
def relabel (B : BiTag α ε) (encA : α → α') (decA : α' → α) (encE : ε → ε') (decE : ε' → ε) :
    BiTag α' ε' where
  prod j := (B.prod (decE j)).map fun f i => (f (decA i)).map encA encE

section Relabel

variable (B : BiTag α ε) (encA : α → α') (decA : α' → α) (encE : ε → ε') (decE : ε' → ε)

theorem step_relabel (hA : ∀ i, decA (encA i) = i) (hE : ∀ j, decE (encE j) = j)
    (w : List (Sym α ε)) :
    (B.relabel encA decA encE decE).step (w.map (Sym.map encA encE)) =
      (B.step w).map (Sym.map encA encE) := by
  match w with
  | [] => rfl
  | .a _ :: _ => simp [Sym.map]
  | [.e _] => rfl
  | .e _ :: .e _ :: _ => rfl
  | .e j :: .a i :: rest =>
    simp only [List.map_cons, Sym.map, step, relabel, hE]
    cases B.prod j with
    | none => rfl
    | some f => simp [Prod.word_map, hA]

theorem isHalted_relabel (hE : ∀ j, decE (encE j) = j) (w : List (Sym α ε)) :
    (B.relabel encA decA encE decE).isHalted (w.map (Sym.map encA encE)) = B.isHalted w := by
  match w with
  | [] => rfl
  | .a _ :: _ => rfl
  | .e j :: _ =>
    simp only [List.map_cons, Sym.map, isHalted, relabel, hE]
    cases B.prod j <;> rfl

theorem run_relabel (hA : ∀ i, decA (encA i) = i) (hE : ∀ j, decE (encE j) = j) (k : Nat)
    (w : List (Sym α ε)) :
    (B.relabel encA decA encE decE).run k (w.map (Sym.map encA encE)) =
      (B.run k w).map (Sym.map encA encE) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    show (B.relabel encA decA encE decE).run k
      ((B.relabel encA decA encE decE).step (w.map (Sym.map encA encE))) = _
    rw [step_relabel B encA decA encE decE hA hE, ih]
    rfl

/-- Renaming the alphabets along injections with left inverses does not change
    halting. -/
theorem halts_relabel (hA : ∀ i, decA (encA i) = i) (hE : ∀ j, decE (encE j) = j)
    (w : List (Sym α ε)) :
    (B.relabel encA decA encE decE).Halts (w.map (Sym.map encA encE)) ↔ B.Halts w := by
  constructor
  · rintro ⟨k, hk⟩
    rw [run_relabel B encA decA encE decE hA hE, isHalted_relabel B encA decA encE decE hE] at hk
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [run_relabel B encA decA encE decE hA hE, isHalted_relabel B encA decA encE decE hE]
    exact hk

end Relabel

/-- Renaming the symbols of a configuration gives a configuration. -/
theorem IsConfig.map (fa : α → α') (fe : ε → ε') {w : List (Sym α ε)} (h : IsConfig w) :
    IsConfig (w.map (Sym.map fa fe)) := by
  obtain ⟨u, j, v, rfl⟩ := h
  refine ⟨u.map fa, fe j, v.map fa, ?_⟩
  simp only [List.map_append, List.map_cons, List.map_map]
  rfl

/-! ## Normal form -/

/-- A system and start word in the form the translation from Turing machines
    produces, which a simulating machine may rely on:

    - the last control symbol is the only halting symbol;
    - there is a control symbol before it, one that has productions;
    - the word is a configuration, with exactly one control symbol;
    - the word has at least three symbols, so that a control symbol at the
      front has two data symbols behind it.

    The second and fourth are not conveniences; `src/universal/bench.rs` has
    both as tests. Neary and Woods's `(9, 3)` machine finds the end of the
    symbols it reads by the first cell of the symbol after them, and runs to
    the right for ever on a word that is only a pair `e a`
    (`two_symbol_words`). And on a system whose only control symbol is the
    halting one, none of their four machines halts as encoded there
    (`halt_symbol_alone_is_outside_the_class`). -/
structure Normal {a e : Nat} (B : BiTag (Fin a) (Fin e)) (w : List (Sym (Fin a) (Fin e))) :
    Prop where
  halt_iff : ∀ j : Fin e, B.prod j = none ↔ j.val + 1 = e
  two_le_ctl : 2 ≤ e
  config : IsConfig w
  three_le : 3 ≤ w.length

/-- The normal form is kept by every step, so it holds along the whole run. -/
theorem Normal.step {a e : Nat} {B : BiTag (Fin a) (Fin e)} {w : List (Sym (Fin a) (Fin e))}
    (h : B.Normal w) : B.Normal (B.step w) where
  halt_iff := h.halt_iff
  two_le_ctl := h.two_le_ctl
  config := h.config.step B
  three_le := Nat.le_trans h.three_le (length_le_step B w)

theorem Normal.run {a e : Nat} {B : BiTag (Fin a) (Fin e)} {w : List (Sym (Fin a) (Fin e))}
    (h : B.Normal w) (k : Nat) : B.Normal (B.run k w) := by
  induction k generalizing w with
  | zero => exact h
  | succ k ih => exact ih h.step

/-- A system in normal form has a data symbol. -/
theorem Normal.data_pos {a e : Nat} {B : BiTag (Fin a) (Fin e)}
    {w : List (Sym (Fin a) (Fin e))} (h : B.Normal w) : 0 < a := by
  obtain ⟨u, j, v, rfl⟩ := h.config
  have h3 := h.three_le
  match u, v with
  | i :: _, _ => exact Nat.zero_lt_of_lt i.isLt
  | [], i :: _ => exact Nat.zero_lt_of_lt i.isLt
  | [], [] => simp at h3

/-- In normal form a word is never stuck: it is halted, or its first symbol is
    a data symbol, or it is a control symbol that has productions with a data
    symbol behind it. -/
theorem Normal.not_stuck {a e : Nat} {B : BiTag (Fin a) (Fin e)} {w : List (Sym (Fin a) (Fin e))}
    (h : B.Normal w) :
    B.isHalted w = true ∨ (∃ i rest, w = .a i :: rest) ∨
      ∃ j f i rest, B.prod j = some f ∧ w = .e j :: .a i :: rest := by
  obtain ⟨u, j, v, rfl⟩ := h.config
  have h3 := h.three_le
  match u, v with
  | i :: u, _ => exact Or.inr (Or.inl ⟨i, _, rfl⟩)
  | [], [] => simp at h3
  | [], i :: v =>
    cases hp : B.prod j with
    | none => exact Or.inl (by simp [isHalted, hp])
    | some f => exact Or.inr (Or.inr ⟨j, f, i, _, hp, rfl⟩)

/-! ## Example

Example 2.1 of Neary and Woods, the test `paper_example` of
`src/universal/bitag.rs`: data symbols `a0 a1`, control symbols `e0 e1 e2`
with `e2` halting, and

    e0 a0 → a1 e0    e0 a1 → a1 e2    e1 a0 → a0 e0    e1 a1 → a1 e2.

From `a1 e0 a0` the system halts after exactly seven steps, on `e2 a1 a1`. -/

namespace Example

def b1 : BiTag (Fin 2) (Fin 3) where
  prod j :=
    match j.val with
    | 0 => some fun i => if i.val = 0 then .one 1 0 else .one 1 2
    | 1 => some fun i => if i.val = 0 then .one 0 0 else .one 1 2
    | _ => none

def w1 : List (Sym (Fin 2) (Fin 3)) := [.a 1, .e 0, .a 0]

example : b1.isHalted (b1.run 6 w1) = false ∧ b1.run 7 w1 = [.e 2, .a 1, .a 1] ∧
    b1.isHalted (b1.run 7 w1) = true := by
  decide +kernel

example : b1.Normal w1 where
  halt_iff := by decide +kernel
  two_le_ctl := by decide
  config := ⟨[1], 0, [0], rfl⟩
  three_le := by decide

end Example

end BiTag

end Utmost
