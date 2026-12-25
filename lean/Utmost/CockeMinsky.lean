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

## Shape of the result

The system has one halting symbol, every production is nonempty, and no word
on a run from an encoded configuration is shorter than two symbols: it halts
only by reading `H`.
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

end CockeMinsky

end Utmost
