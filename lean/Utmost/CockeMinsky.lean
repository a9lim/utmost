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

end CockeMinsky

end Utmost
