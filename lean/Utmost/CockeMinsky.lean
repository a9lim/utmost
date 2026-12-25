import Utmost.TwoTag

/-!
# From binary Turing machines to 2-tag systems

The Cocke–Minsky reduction (1964), adapted to this repository's machine model:
a transition is looked up on the scanned cell, a halting transition takes one
step and leaves the tape alone, and the start state, head position and finite
tape are arbitrary.

## Encoding

A running configuration is a state `q`, the scanned symbol `s`, and the two
halves of the tape read as binary numbers with the cell nearest the head least
significant: `L` to the left, `R` to the right. Trailing blanks do not change
either number. Its word is

    A x (α x)^L  B x (β x)^R

where `A α B β` carry the pair `(q, s)` and `x` is a filler that is never read.
If `(q, s)` is a halting transition the first symbol is the halting symbol `H`
instead of `A`, so the word is halted exactly when the machine's next step
halts.

## One machine step is three passes

Moving right, with `w` written and `q'` next (`L' = 2L + w`):

    A x (α x)^L B x (β x)^R
      A → C x (c x)^w    α → c x c x    B → S    β → s
    C x (c x)^L' S s^R
      C → D₁ D₀    c → d₁ d₀    S → T₁ T₀    s → t₁ t₀
    D₁ D₀ (d₁ d₀)^L' T₁ T₀ (t₁ t₀)^((R-1)/2)        R odd
       D₀ (d₁ d₀)^L' T₁ T₀ (t₁ t₀)^(R/2)            R even

The block `S s^R` has `R + 1` symbols, so when `R` is even the pass over it
ends one symbol late and eats `D₁`. From then on the odd case reads the
symbols indexed `1` and the even case those indexed `0`, which name the
successor pair `(q', 1)` or `(q', 0)`:

      D₁ → A' x    d₁ → α' x    T₁ → B' x    t₁ → β' x
      D₀ → x A' x  d₀ → α' x    T₀ → B' x    t₀ → β' x

The leading `x` of `D₀`'s production is the symbol the third pass eats, which
puts the word back in phase.

Moving left halves the first block instead. Its parity shifts the phase in the
middle of the word, so the second block is read at odd positions in the even
case and needs fillers of its own, `z` after the marker and `y` after each
unit (`R' = 2R + w`):

    A x (α x)^L B x (β x)^R
      A → S    α → s    B → C z (c y)^w    β → c y c y
    S s^L C z (c y)^R'
      S → T₁ T₀    s → t₁ t₀    C → D₁ D₀    c → d₁ d₀    z → E₁ E₀    y → e₁ e₀
    T₁ T₀ (t₁ t₀)^((L-1)/2) D₁ D₀ (d₁ d₀)^R'        L odd
       T₀ (t₁ t₀)^(L/2)     E₁ E₀ (e₁ e₀)^R'        L even
      T₁ → A' x    t₁ → α' x    D₁ → B' x    d₁ → β' x
      T₀ → x A' x  t₀ → α' x    E₀ → B' x    e₀ → β' x

The right move follows the textbook presentation (Minsky, *Computation: Finite
and Infinite Machines*, 1967, §14.6). The left move is arranged here: a pass
keeps the two blocks in order, so the left number cannot be brought to the end
of the word and has to be halved where it stands.

## Results

- `halts_encode`: over the structured alphabet `Sym m`, the system halts on
  the word of `(q, t)` exactly when `M` halts from `(q, t)`.
- `tagSystem`, `tagWord`, `halts_tagSystem_iff`: the same over `Fin (alphabet m)`
  with `alphabet m = 2 + 44 m`. Both functions are computable; the word is
  unary in the two tape numbers, so its length is exponential in the tape.
- `normal_tagSystem`: the last symbol is the only halting symbol, every
  production is nonempty, and no word on a run from an encoded configuration
  is shorter than two symbols, so the system halts only by reading `H`.

The slowdown is exponential, which halting equivalence does not see.
-/

namespace Utmost

namespace CockeMinsky

/-- The roles a symbol can play for one pair of state and scanned symbol. -/
inductive Role where
  | A | al | B | be
  | C | c | S | s
  | D1 | D0 | d1 | d0
  | T1 | T0 | t1 | t0
  | z | y | E1 | E0 | e1 | e0
  deriving DecidableEq, Repr

/-- The alphabet of the tag system for a machine with `m` states: the halting
    symbol, the filler, and one symbol per role, state and scanned symbol. -/
inductive Sym (m : Nat) where
  | H
  | x
  | mk (r : Role) (q : Fin m) (s : Fin 2)
  deriving DecidableEq, Repr

variable {m : Nat}

/-- The symbol that leads the word of the pair `(q, s)`: the halting symbol if
    the machine halts there. -/
def symA (M : TM m 2) (q : Fin m) (s : Fin 2) : Sym m :=
  match M.trans q s with
  | .halt => .H
  | .step _ _ _ => .mk .A q s

/-- The production of each symbol other than `H`. Symbols that are never read
    produce the filler. -/
def out (M : TM m 2) : Sym m → List (Sym m)
  | .H => []
  | .x => [.x]
  | .mk r q s =>
    match M.trans q s with
    | .halt => [.x]
    | .step w .R q' =>
      match r with
      | .A => .mk .C q s :: .x :: rep w.val [.mk .c q s, .x] []
      | .al => [.mk .c q s, .x, .mk .c q s, .x]
      | .B => [.mk .S q s]
      | .be => [.mk .s q s]
      | .C => [.mk .D1 q s, .mk .D0 q s]
      | .c => [.mk .d1 q s, .mk .d0 q s]
      | .S => [.mk .T1 q s, .mk .T0 q s]
      | .s => [.mk .t1 q s, .mk .t0 q s]
      | .D1 => [symA M q' 1, .x]
      | .d1 => [.mk .al q' 1, .x]
      | .T1 => [.mk .B q' 1, .x]
      | .t1 => [.mk .be q' 1, .x]
      | .D0 => [.x, symA M q' 0, .x]
      | .d0 => [.mk .al q' 0, .x]
      | .T0 => [.mk .B q' 0, .x]
      | .t0 => [.mk .be q' 0, .x]
      | _ => [.x]
    | .step w .L q' =>
      match r with
      | .A => [.mk .S q s]
      | .al => [.mk .s q s]
      | .B => .mk .C q s :: .mk .z q s :: rep w.val [.mk .c q s, .mk .y q s] []
      | .be => [.mk .c q s, .mk .y q s, .mk .c q s, .mk .y q s]
      | .S => [.mk .T1 q s, .mk .T0 q s]
      | .s => [.mk .t1 q s, .mk .t0 q s]
      | .C => [.mk .D1 q s, .mk .D0 q s]
      | .c => [.mk .d1 q s, .mk .d0 q s]
      | .z => [.mk .E1 q s, .mk .E0 q s]
      | .y => [.mk .e1 q s, .mk .e0 q s]
      | .T1 => [symA M q' 1, .x]
      | .t1 => [.mk .al q' 1, .x]
      | .D1 => [.mk .B q' 1, .x]
      | .d1 => [.mk .be q' 1, .x]
      | .T0 => [.x, symA M q' 0, .x]
      | .t0 => [.mk .al q' 0, .x]
      | .E0 => [.mk .B q' 0, .x]
      | .e0 => [.mk .be q' 0, .x]
      | _ => [.x]

/-- The tag system of a machine, over the structured alphabet. -/
def system (M : TM m 2) : TwoTag (Sym m) where
  prod
    | .H => none
    | a => some (out M a)

/-- A half tape as a binary number, nearest cell least significant. -/
def num : List (Fin 2) → Nat
  | [] => 0
  | b :: l => b.val + 2 * num l

/-- The word of the pair `(q, s)` with `L` to the left and `R` to the right. -/
def word (M : TM m 2) (q : Fin m) (s : Fin 2) (L R : Nat) : List (Sym m) :=
  symA M q s :: .x :: rep L [.mk .al q s, .x] (.mk .B q s :: .x :: rep R [.mk .be q s, .x] [])

/-- The word of a running configuration. -/
def encode (M : TM m 2) (q : Fin m) (t : Tape 2) : List (Sym m) :=
  word M q t.head (num t.left) (num t.right)

/-! ## Passes of the system -/

theorem system_out (M : TM m 2) : (system M).out = out M := by
  funext a
  cases a <;> rfl

theorem system_prod_isSome (M : TM m 2) {a : Sym m} (h : a ≠ .H) :
    ((system M).prod a).isSome = true := by
  cases a with
  | H => exact absurd rfl h
  | x => rfl
  | mk r q s => rfl

/-- No symbol of the word is the halting symbol. -/
def NoH (w : List (Sym m)) : Prop := ∀ a ∈ w, a ≠ Sym.H

@[simp] theorem noH_nil : NoH ([] : List (Sym m)) := fun _ h => absurd h (by simp)

@[simp] theorem noH_cons (a : Sym m) (w : List (Sym m)) : NoH (a :: w) ↔ a ≠ .H ∧ NoH w := by
  simp [NoH]

@[simp] theorem noH_rep (n : Nat) (blk t : List (Sym m)) (hb : NoH blk) :
    NoH (rep n blk t) ↔ NoH t := by
  constructor
  · intro h a ha
    refine h a ?_
    clear h hb
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [rep_succ]
      exact List.mem_append_right _ ih
  · intro h a ha
    cases mem_rep ha with
    | inl h' => exact hb a h'
    | inr h' => exact h a h'

/-- A pass over an even-length word with no halting symbol in it. -/
theorem steps_even {M : TM m 2} {w : List (Sym m)} (hlen : w.length % 2 = 0)
    (h2 : 2 ≤ w.length) (hH : NoH w) :
    (system M).Steps w ((evens w).flatMap (out M)) := by
  rw [← system_out]
  exact TwoTag.Steps.pass_even hlen h2 fun a ha =>
    system_prod_isSome M (hH a (mem_of_mem_evens ha))

/-- A pass over an odd-length word with no halting symbol in it. -/
theorem steps_odd {M : TM m 2} {a : Sym m} {w : List (Sym m)} (hlen : w.length % 2 = 0)
    (h2 : 2 ≤ w.length) (ha : out M a ≠ []) (hH : NoH (a :: w)) :
    (system M).Steps (a :: w) ((evens (a :: w)).flatMap (out M)).tail := by
  rw [← system_out] at ha ⊢
  exact TwoTag.Steps.pass_odd hlen h2 ha fun c hc =>
    system_prod_isSome M (hH c (mem_of_mem_evens hc))

/-! ## One machine step

Four cases: the direction of the move, and the parity of the half tape the
head moves onto. Each is three passes, with the two intermediate words written
out. -/

section Moves

variable {M : TM m 2} {q q' : Fin m} {s w : Fin 2}

theorem symA_of_step {d : Dir} (h : M.trans q s = .step w d q') : symA M q s = .mk .A q s := by
  simp [symA, h]

theorem right_even (h : M.trans q s = .step w .R q') (L k : Nat) :
    (system M).Steps (word M q s L (2 * k)) (word M q' 0 (w.val + 2 * L) k) := by
  have hA := symA_of_step h
  have p1 : (system M).Steps (word M q s L (2 * k))
      (.mk .C q s :: .x :: rep (w.val + 2 * L) [.mk .c q s, .x]
        (.mk .S q s :: rep (2 * k) [.mk .s q s] [])) := by
    have := steps_even (M := M) (w := word M q s L (2 * k))
      (by simp [word] <;> omega) (by simp [word]) (by simp [word, hA])
    simpa [word, hA, out, h] using this
  have p2 : (system M).Steps
      (.mk .C q s :: .x :: rep (w.val + 2 * L) [.mk .c q s, .x]
        (.mk .S q s :: rep (2 * k) [.mk .s q s] []))
      (.mk .D0 q s :: rep (w.val + 2 * L) [.mk .d1 q s, .mk .d0 q s]
        (.mk .T1 q s :: .mk .T0 q s :: rep k [.mk .t1 q s, .mk .t0 q s] [])) := by
    have := steps_odd (M := M) (a := .mk .C q s)
      (w := .x :: rep (w.val + 2 * L) [.mk .c q s, .x]
        (.mk .S q s :: rep (2 * k) [.mk .s q s] []))
      (by simp <;> omega) (by simp <;> omega) (by simp [out, h]) (by simp)
    simpa [out, h] using this
  have p3 : (system M).Steps
      (.mk .D0 q s :: rep (w.val + 2 * L) [.mk .d1 q s, .mk .d0 q s]
        (.mk .T1 q s :: .mk .T0 q s :: rep k [.mk .t1 q s, .mk .t0 q s] []))
      (word M q' 0 (w.val + 2 * L) k) := by
    have := steps_odd (M := M) (a := .mk .D0 q s)
      (w := rep (w.val + 2 * L) [.mk .d1 q s, .mk .d0 q s]
        (.mk .T1 q s :: .mk .T0 q s :: rep k [.mk .t1 q s, .mk .t0 q s] []))
      (by simp <;> omega) (by simp <;> omega) (by simp [out, h]) (by simp)
    simpa [word, out, h] using this
  exact p1.trans (p2.trans p3)

theorem right_odd (h : M.trans q s = .step w .R q') (L k : Nat) :
    (system M).Steps (word M q s L (2 * k + 1)) (word M q' 1 (w.val + 2 * L) k) := by
  have hA := symA_of_step h
  have p1 : (system M).Steps (word M q s L (2 * k + 1))
      (.mk .C q s :: .x :: rep (w.val + 2 * L) [.mk .c q s, .x]
        (.mk .S q s :: .mk .s q s :: rep (2 * k) [.mk .s q s] [])) := by
    have := steps_even (M := M) (w := word M q s L (2 * k + 1))
      (by simp [word] <;> omega) (by simp [word]) (by simp [word, hA])
    simpa [word, hA, out, h] using this
  have p2 : (system M).Steps
      (.mk .C q s :: .x :: rep (w.val + 2 * L) [.mk .c q s, .x]
        (.mk .S q s :: .mk .s q s :: rep (2 * k) [.mk .s q s] []))
      (.mk .D1 q s :: .mk .D0 q s :: rep (w.val + 2 * L) [.mk .d1 q s, .mk .d0 q s]
        (.mk .T1 q s :: .mk .T0 q s :: rep k [.mk .t1 q s, .mk .t0 q s] [])) := by
    have := steps_even (M := M)
      (w := .mk .C q s :: .x :: rep (w.val + 2 * L) [.mk .c q s, .x]
        (.mk .S q s :: .mk .s q s :: rep (2 * k) [.mk .s q s] []))
      (by simp <;> omega) (by simp) (by simp)
    simpa [out, h] using this
  have p3 : (system M).Steps
      (.mk .D1 q s :: .mk .D0 q s :: rep (w.val + 2 * L) [.mk .d1 q s, .mk .d0 q s]
        (.mk .T1 q s :: .mk .T0 q s :: rep k [.mk .t1 q s, .mk .t0 q s] []))
      (word M q' 1 (w.val + 2 * L) k) := by
    have := steps_even (M := M)
      (w := .mk .D1 q s :: .mk .D0 q s :: rep (w.val + 2 * L) [.mk .d1 q s, .mk .d0 q s]
        (.mk .T1 q s :: .mk .T0 q s :: rep k [.mk .t1 q s, .mk .t0 q s] []))
      (by simp <;> omega) (by simp) (by simp)
    simpa [word, out, h] using this
  exact p1.trans (p2.trans p3)

theorem left_even (h : M.trans q s = .step w .L q') (k R : Nat) :
    (system M).Steps (word M q s (2 * k) R) (word M q' 0 k (w.val + 2 * R)) := by
  have hA := symA_of_step h
  have p1 : (system M).Steps (word M q s (2 * k) R)
      (.mk .S q s :: rep (2 * k) [.mk .s q s]
        (.mk .C q s :: .mk .z q s :: rep (w.val + 2 * R) [.mk .c q s, .mk .y q s] [])) := by
    have := steps_even (M := M) (w := word M q s (2 * k) R)
      (by simp [word] <;> omega) (by simp [word]) (by simp [word, hA])
    simpa [word, hA, out, h] using this
  have p2 : (system M).Steps
      (.mk .S q s :: rep (2 * k) [.mk .s q s]
        (.mk .C q s :: .mk .z q s :: rep (w.val + 2 * R) [.mk .c q s, .mk .y q s] []))
      (.mk .T0 q s :: rep k [.mk .t1 q s, .mk .t0 q s]
        (.mk .E1 q s :: .mk .E0 q s :: rep (w.val + 2 * R) [.mk .e1 q s, .mk .e0 q s] [])) := by
    have := steps_odd (M := M) (a := .mk .S q s)
      (w := rep (2 * k) [.mk .s q s]
        (.mk .C q s :: .mk .z q s :: rep (w.val + 2 * R) [.mk .c q s, .mk .y q s] []))
      (by simp <;> omega) (by simp <;> omega) (by simp [out, h]) (by simp)
    simpa [out, h] using this
  have p3 : (system M).Steps
      (.mk .T0 q s :: rep k [.mk .t1 q s, .mk .t0 q s]
        (.mk .E1 q s :: .mk .E0 q s :: rep (w.val + 2 * R) [.mk .e1 q s, .mk .e0 q s] []))
      (word M q' 0 k (w.val + 2 * R)) := by
    have := steps_odd (M := M) (a := .mk .T0 q s)
      (w := rep k [.mk .t1 q s, .mk .t0 q s]
        (.mk .E1 q s :: .mk .E0 q s :: rep (w.val + 2 * R) [.mk .e1 q s, .mk .e0 q s] []))
      (by simp <;> omega) (by simp <;> omega) (by simp [out, h]) (by simp)
    simpa [word, out, h] using this
  exact p1.trans (p2.trans p3)

theorem left_odd (h : M.trans q s = .step w .L q') (k R : Nat) :
    (system M).Steps (word M q s (2 * k + 1) R) (word M q' 1 k (w.val + 2 * R)) := by
  have hA := symA_of_step h
  have p1 : (system M).Steps (word M q s (2 * k + 1) R)
      (.mk .S q s :: .mk .s q s :: rep (2 * k) [.mk .s q s]
        (.mk .C q s :: .mk .z q s :: rep (w.val + 2 * R) [.mk .c q s, .mk .y q s] [])) := by
    have := steps_even (M := M) (w := word M q s (2 * k + 1) R)
      (by simp [word] <;> omega) (by simp [word]) (by simp [word, hA])
    simpa [word, hA, out, h] using this
  have p2 : (system M).Steps
      (.mk .S q s :: .mk .s q s :: rep (2 * k) [.mk .s q s]
        (.mk .C q s :: .mk .z q s :: rep (w.val + 2 * R) [.mk .c q s, .mk .y q s] []))
      (.mk .T1 q s :: .mk .T0 q s :: rep k [.mk .t1 q s, .mk .t0 q s]
        (.mk .D1 q s :: .mk .D0 q s :: rep (w.val + 2 * R) [.mk .d1 q s, .mk .d0 q s] [])) := by
    have := steps_even (M := M)
      (w := .mk .S q s :: .mk .s q s :: rep (2 * k) [.mk .s q s]
        (.mk .C q s :: .mk .z q s :: rep (w.val + 2 * R) [.mk .c q s, .mk .y q s] []))
      (by simp <;> omega) (by simp) (by simp)
    simpa [out, h] using this
  have p3 : (system M).Steps
      (.mk .T1 q s :: .mk .T0 q s :: rep k [.mk .t1 q s, .mk .t0 q s]
        (.mk .D1 q s :: .mk .D0 q s :: rep (w.val + 2 * R) [.mk .d1 q s, .mk .d0 q s] []))
      (word M q' 1 k (w.val + 2 * R)) := by
    have := steps_even (M := M)
      (w := .mk .T1 q s :: .mk .T0 q s :: rep k [.mk .t1 q s, .mk .t0 q s]
        (.mk .D1 q s :: .mk .D0 q s :: rep (w.val + 2 * R) [.mk .d1 q s, .mk .d0 q s] []))
      (by simp <;> omega) (by simp) (by simp)
    simpa [word, out, h] using this
  exact p1.trans (p2.trans p3)

/-- A right move pushes `w` onto the left number and pops the bit `b` off the
    right one. -/
theorem right_move (h : M.trans q s = .step w .R q') (L k : Nat) (b : Fin 2) :
    (system M).Steps (word M q s L (b.val + 2 * k)) (word M q' b (w.val + 2 * L) k) := by
  match b with
  | ⟨0, _⟩ =>
    rw [show (⟨0, by omega⟩ : Fin 2).val + 2 * k = 2 * k from Nat.zero_add _]
    exact right_even h L k
  | ⟨1, _⟩ =>
    rw [show (⟨1, by omega⟩ : Fin 2).val + 2 * k = 2 * k + 1 from Nat.add_comm _ _]
    exact right_odd h L k

/-- A left move pushes `w` onto the right number and pops the bit `b` off the
    left one. -/
theorem left_move (h : M.trans q s = .step w .L q') (k R : Nat) (b : Fin 2) :
    (system M).Steps (word M q s (b.val + 2 * k) R) (word M q' b k (w.val + 2 * R)) := by
  match b with
  | ⟨0, _⟩ =>
    rw [show (⟨0, by omega⟩ : Fin 2).val + 2 * k = 2 * k from Nat.zero_add _]
    exact left_even h k R
  | ⟨1, _⟩ =>
    rw [show (⟨1, by omega⟩ : Fin 2).val + 2 * k = 2 * k + 1 from Nat.add_comm _ _]
    exact left_odd h k R

end Moves

/-! ## The simulation -/

/-- One machine step that does not halt is matched by at least one step of the
    tag system, between the words of the two configurations. -/
theorem steps_encode {M : TM m 2} {q q' : Fin m} {w : Fin 2} {d : Dir} {t : Tape 2}
    (h : M.trans q t.head = .step w d q') :
    (system M).Steps (encode M q t) (encode M q' (Tape.move d { t with head := w })) := by
  obtain ⟨l, s, r⟩ := t
  cases d with
  | R =>
    cases r with
    | nil => exact right_even h (num l) 0
    | cons b r => exact right_move h (num l) (num r) b
  | L =>
    cases l with
    | nil => exact left_even h 0 (num r)
    | cons b l => exact left_move h (num l) (num r) b

/-- The word of a configuration is halted exactly when the machine's next
    step halts. -/
theorem isHalted_encode (M : TM m 2) (q : Fin m) (t : Tape 2) :
    (system M).isHalted (encode M q t) = true ↔ M.trans q t.head = .halt := by
  cases h : M.trans q t.head <;> simp [encode, word, symA, h, TwoTag.isHalted, system]

/-- The relation the simulation keeps: a running configuration with its word,
    a halted one with any halted word. -/
def Related (M : TM m 2) : Config m 2 → List (Sym m) → Prop
  | .halted _, w => (system M).isHalted w = true
  | .running q t, w => w = encode M q t

/-- The tag system of `M` halts on the word of a configuration exactly when
    `M` halts from that configuration. -/
theorem halts_encode (M : TM m 2) (q : Fin m) (t : Tape 2) :
    (system M).Halts (encode M q t) ↔ HaltsFrom M q t := by
  rw [TwoTag.halts_iff_iter, HaltsFrom, halts_iff_iter]
  refine halts_iff_of_simulation (step M) (system M).step Config.isHalted (system M).isHalted
    (Related M) (TwoTag.isHalted_step _) ?_ ?_ ?_ (a := .running q t) rfl
  · intro a b hR ha
    cases a with
    | halted t => exact ⟨0, hR⟩
    | running q t => exact absurd ha Bool.false_ne_true
  · intro a b hR hb
    cases a with
    | halted t => exact ⟨0, rfl⟩
    | running q t =>
      cases hR
      have h := (isHalted_encode M q t).mp hb
      refine ⟨1, ?_⟩
      show (step M (.running q t)).isHalted = true
      simp [step, h, Config.isHalted]
  · intro a b hR ha
    cases a with
    | halted t => exact absurd ha (by simp [Config.isHalted])
    | running q t =>
      cases hR
      cases h : M.trans q t.head with
      | halt =>
        refine ⟨1, Nat.one_pos, ?_⟩
        have hh := (isHalted_encode M q t).mpr h
        show Related M (step M (.running q t)) ((system M).step (encode M q t))
        simp only [step, h]
        exact TwoTag.isHalted_step _ _ hh
      | step w d q' =>
        obtain ⟨k, hk, hrun⟩ := (steps_encode h).iter
        refine ⟨k, hk, ?_⟩
        show Related M (step M (.running q t)) _
        simp only [step, h]
        exact hrun

/-- The run from the word of a configuration never gets shorter than two
    symbols: it halts only by reading `H`. -/
theorem neverShort_encode (M : TM m 2) (q : Fin m) (t : Tape 2) :
    (system M).NeverShort (encode M q t) := by
  intro n
  induction n using Nat.strongRecOn generalizing q t with
  | _ n ih =>
    cases h : M.trans q t.head with
    | halt =>
      rw [TwoTag.run_of_isHalted _ _ _ ((isHalted_encode M q t).mpr h)]
      simp [encode, word]
    | step w d q' =>
      obtain ⟨k, hk, hrun, hsafe⟩ := steps_encode h
      by_cases hnk : n < k
      · exact hsafe n hnk
      · rw [show n = k + (n - k) from by omega, TwoTag.run_add, hrun]
        exact ih (n - k) (by omega) q' _

theorem system_prod_eq_none (M : TM m 2) (a : Sym m) : (system M).prod a = none ↔ a = .H := by
  cases a <;> simp [system]

theorem out_ne_nil (M : TM m 2) {a : Sym m} (h : a ≠ .H) : out M a ≠ [] := by
  cases a with
  | H => exact absurd rfl h
  | x => simp [out]
  | mk r q s =>
    cases htr : M.trans q s with
    | halt => simp [out, htr]
    | step w d q' => cases d <;> cases r <;> simp [out, htr]

/-! ## The alphabet as `Fin k`

The filler is symbol `0`, the halting symbol is the last one, and the symbol
of role `r` for state `q` scanning `s` is `1 + (2 q + s) · 22 + r`. -/

/-- The position of a role among the twenty-two. -/
def Role.idx : Role → Nat
  | .A => 0 | .al => 1 | .B => 2 | .be => 3
  | .C => 4 | .c => 5 | .S => 6 | .s => 7
  | .D1 => 8 | .D0 => 9 | .d1 => 10 | .d0 => 11
  | .T1 => 12 | .T0 => 13 | .t1 => 14 | .t0 => 15
  | .z => 16 | .y => 17 | .E1 => 18 | .E0 => 19 | .e1 => 20 | .e0 => 21

def Role.ofIdx : Nat → Role
  | 0 => .A | 1 => .al | 2 => .B | 3 => .be
  | 4 => .C | 5 => .c | 6 => .S | 7 => .s
  | 8 => .D1 | 9 => .D0 | 10 => .d1 | 11 => .d0
  | 12 => .T1 | 13 => .T0 | 14 => .t1 | 15 => .t0
  | 16 => .z | 17 => .y | 18 => .E1 | 19 => .E0 | 20 => .e1 | _ => .e0

theorem Role.ofIdx_idx (r : Role) : Role.ofIdx r.idx = r := by
  cases r <;> rfl

theorem Role.idx_lt (r : Role) : r.idx < 22 := by
  cases r <;> decide

/-- The number of symbols of the tag system of a machine with `m` states. -/
def alphabet (m : Nat) : Nat := 2 + 44 * m

def Sym.toFin : Sym m → Fin (alphabet m)
  | .x => ⟨0, by unfold alphabet; omega⟩
  | .H => ⟨1 + 44 * m, by unfold alphabet; omega⟩
  | .mk r q s => ⟨1 + ((2 * q.val + s.val) * 22 + r.idx), by
      have := r.idx_lt
      unfold alphabet
      omega⟩

def Sym.ofFin (i : Fin (alphabet m)) : Sym m :=
  if h0 : i.val = 0 then .x
  else if hH : i.val = 1 + 44 * m then .H
  else .mk (Role.ofIdx ((i.val - 1) % 22))
    ⟨(i.val - 1) / 22 / 2, by
      have := i.isLt
      unfold alphabet at this
      omega⟩
    ⟨(i.val - 1) / 22 % 2, by omega⟩

theorem Sym.ofFin_toFin (a : Sym m) : Sym.ofFin a.toFin = a := by
  cases a with
  | H => simp [Sym.ofFin, Sym.toFin]
  | x => simp [Sym.ofFin, Sym.toFin]
  | mk r q s =>
    have hr := r.idx_lt
    have h0 : 1 + ((2 * q.val + s.val) * 22 + r.idx) ≠ 0 := by omega
    have hH : 1 + ((2 * q.val + s.val) * 22 + r.idx) ≠ 1 + 44 * m := by omega
    have h1 : (1 + ((2 * q.val + s.val) * 22 + r.idx) - 1) % 22 = r.idx := by omega
    have h2 : (1 + ((2 * q.val + s.val) * 22 + r.idx) - 1) / 22 / 2 = q.val := by omega
    have h3 : (1 + ((2 * q.val + s.val) * 22 + r.idx) - 1) / 22 % 2 = s.val := by omega
    simp only [Sym.ofFin, Sym.toFin, h0, hH, h1, h2, h3, dite_false, Role.ofIdx_idx]

theorem Sym.ofFin_eq_H (i : Fin (alphabet m)) : Sym.ofFin i = .H ↔ i.val + 1 = alphabet m := by
  unfold Sym.ofFin alphabet
  split
  · simp; omega
  · split
    · simp; omega
    · simp; omega

/-! ## The translation -/

/-- The 2-tag system of a binary Turing machine. -/
def tagSystem (M : TM m 2) : TwoTag (Fin (alphabet m)) :=
  (system M).relabel Sym.toFin Sym.ofFin

/-- The start word for `M` in state `q` on the tape `t`. -/
def tagWord (M : TM m 2) (q : Fin m) (t : Tape 2) : List (Fin (alphabet m)) :=
  (encode M q t).map Sym.toFin

/-- The tag system of `M` halts on the start word of `(q, t)` exactly when `M`
    halts from state `q` on the tape `t`. -/
theorem halts_tagSystem_iff (M : TM m 2) (q : Fin m) (t : Tape 2) :
    (tagSystem M).Halts (tagWord M q t) ↔ HaltsFrom M q t :=
  (TwoTag.halts_relabel _ _ _ Sym.ofFin_toFin _).trans (halts_encode M q t)

/-- The translation lands in the normal form. -/
theorem normal_tagSystem (M : TM m 2) (q : Fin m) (t : Tape 2) :
    (tagSystem M).Normal (tagWord M q t) where
  halt_iff i := by
    show ((system M).prod (Sym.ofFin i)).map (List.map Sym.toFin) = none ↔ _
    rw [Option.map_eq_none_iff, system_prod_eq_none, Sym.ofFin_eq_H]
  prod_ne_nil i p hp := by
    have hp' : ((system M).prod (Sym.ofFin i)).map (List.map Sym.toFin) = some p := hp
    cases ha : Sym.ofFin i with
    | H => rw [ha] at hp'; exact absurd hp' (by simp [system])
    | x =>
      rw [ha] at hp'
      simp [system, out] at hp'
      rw [← hp']
      simp
    | mk r q' s =>
      rw [ha] at hp'
      have hne := out_ne_nil M (a := .mk r q' s) (by simp)
      simp [system] at hp'
      rw [← hp']
      simpa using hne
  neverShort k := by
    show 2 ≤ (((system M).relabel Sym.toFin Sym.ofFin).run k ((encode M q t).map Sym.toFin)).length
    rw [TwoTag.length_run_relabel _ _ _ Sym.ofFin_toFin]
    exact neverShort_encode M q t k

/-! ## Example

The two-state busy beaver halts after 6 steps from the blank tape. Its start
word is `A x B x` for the pair `(A, 0)`, and its tag system halts after exactly
74 steps. -/

namespace Example

/-- Standard-format TM (2, 2): `1RB1LB_1LA---` -/
def bb2 : Utmost.TM 2 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .halt
  | _, _ => .halt

example : (run bb2 5 (.running 0 Tape.blank)).isHalted = false ∧
    (run bb2 6 (.running 0 Tape.blank)).isHalted = true := by
  decide +kernel

example : (tagWord bb2 0 Tape.blank).map (·.val) = [1, 0, 3, 0] := by
  decide +kernel

example : (tagSystem bb2).isHalted ((tagSystem bb2).run 73 (tagWord bb2 0 Tape.blank)) = false ∧
    (tagSystem bb2).isHalted ((tagSystem bb2).run 74 (tagWord bb2 0 Tape.blank)) = true := by
  decide +kernel

end Example

end CockeMinsky

end Utmost
