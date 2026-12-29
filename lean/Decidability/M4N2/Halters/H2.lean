import Decidability.M4N2.Docket.CounterC
import Utmost.Blanks
import Utmost.Cell

/-!
# `---1LB_0LC0LB_1LA0RD_1RC1RD`: halting from every configuration

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 245,849,103), the docket's
`CounterC` and the halters lane's H2 (`decidability/targets/4x2-h2.md`). `A`: 0 halts, 1 → 1LB.
`B`: 0 → 0LC, 1 → 0LB. `C`: 0 → 1LA, 1 → 0RD. `D`: 0 → 1RC, 1 → 1RD.

`Docket/CounterC.lean` reduces halting from every configuration to `FrontierHalts`: the machine
halts from `C` on a blank with only blanks to its right. This module proves that hypothesis.

**Macro steps.** Seen at the visits to `C`, the machine applies one of two rules (`r1`, `r3`) and
halts on `0 [0]` (`halt_C`):

```
R1   [1] 1^i 0 y      →  0 1^(i+1) [y]
R3   x 0 1^k 1 [0]    →  [x] 0^(k+1) 1 1
```

**The wall phase.** A *Q-state* (`qt l hd w z c`) is a tape `l [hd] w 0 (00)^z 11 pairs(c)`:
some cell `E - 1` right of the head is blank (the *wall*), and everything right of it is a binary
counter in doubled digits, `00` or `11`, least significant digit first, whose first `z` digits are
`0`. To the left of the wall the tape is arbitrary. From a Q-state the machine reaches another
Q-state or halts (`q_step`), in one of five ways:

- R3 or R1 left of the wall, or R1 onto the cell before it followed by R3, which adds a digit `1`
  below the counter (the wall moves two cells left);
- R1 onto the wall when digit 0 is `0`: R3 uses that digit up (the wall moves two cells right);
- R1 onto the wall when digit 0 is `1`: the run sweeps the counter's leading `1`s, R3 increments
  it (at the far end this is a frontier visit and the counter grows), and the one left on the wall
  becomes digit 0 again (`inc`).

**The potential.** With cells counted from the wall, `base = 4·rv(w) + 2^(|w|+1)·(2·hd +
4·lv(l) − 1)` is the binary potential `2·Σ 2^(−pos) − 2^(−head)` of the cells left of the wall,
in units of `2^(−E)`, and `mu = 4^z · base` measures it from the first `1` digit instead. It is
positive at every Q-state that does not halt at once, and every Q-step lowers it (`q_step`), so
every Q-state halts (`q_halts`). A frontier configuration reaches a Q-state after one R3
(`frontierHalts`).
-/

namespace Decidability.M4N2.Halters.H2

open Utmost

/-- Standard-format TM (4, 2): `---1LB_0LC0LB_1LA0RD_1RC1RD` -/
abbrev machine : TM 4 2 := Decidability.M4N2.Docket.CounterC.machine

abbrev Sym := Fin 2

/-- The head of a half-tape, blank beyond its end. -/
def hd0 (l : List Sym) : Sym := l.headD 0

theorem sym_cases (x : Sym) : x = 0 ∨ x = 1 := by
  revert x; decide

/-! ## Steps -/

theorem step_A1 (l r : List Sym) :
    step machine (.running 0 ⟨l, 1, r⟩) = .running 1 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem step_B0 (l r : List Sym) :
    step machine (.running 1 ⟨l, 0, r⟩) = .running 2 ⟨l.tail, hd0 l, 0 :: r⟩ := by
  cases l <;> rfl

theorem step_B1 (l r : List Sym) :
    step machine (.running 1 ⟨l, 1, r⟩) = .running 1 ⟨l.tail, hd0 l, 0 :: r⟩ := by
  cases l <;> rfl

theorem step_C0 (l r : List Sym) :
    step machine (.running 2 ⟨l, 0, r⟩) = .running 0 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem step_C1 (l r : List Sym) :
    step machine (.running 2 ⟨l, 1, r⟩) = .running 3 ⟨0 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_D0 (l r : List Sym) :
    step machine (.running 3 ⟨l, 0, r⟩) = .running 2 ⟨1 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_D1 (l r : List Sym) :
    step machine (.running 3 ⟨l, 1, r⟩) = .running 3 ⟨1 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

/-- One step back: a configuration halts if its successor does. -/
theorem hs {q q' : Fin 4} {t t' : Tape 2} (hst : step machine (.running q t) = .running q' t')
    (h : HaltsFrom machine q' t') : HaltsFrom machine q t := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + 1, ?_⟩
  show (run machine k (step machine (.running q t))).isHalted = true
  rw [hst]
  exact hk

theorem halts_A0 (l r : List Sym) : HaltsFrom machine 0 ⟨l, 0, r⟩ := ⟨1, rfl⟩

/-- `0 [0]` halts: `C` writes 1 and `A` reads the blank on its left. -/
theorem halt_C (l r : List Sym) (h : hd0 l = 0) : HaltsFrom machine 2 ⟨l, 0, r⟩ := by
  refine hs (step_C0 l r) ?_
  rw [h]
  exact halts_A0 _ _

/-! ## Lists -/

theorem rep_snoc (n : Nat) (a : Sym) (L : List Sym) :
    List.replicate n a ++ a :: L = a :: (List.replicate n a ++ L) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

theorem sameCells_append_left (A : List Sym) {l l' : List Sym} (h : SameCells l l') :
    SameCells (A ++ l) (A ++ l') := by
  induction A with
  | nil => exact h
  | cons x A ih => exact ih.cons x

theorem sameCells_hd_tail (l : List Sym) : SameCells l (hd0 l :: l.tail) := by
  cases l with
  | nil => intro i; cases i <;> rfl
  | cons x l => exact SameCells.refl _

/-- A half-tape of tapes that hold the same cells. -/
theorem halts_left {q : Fin 4} {l l' : List Sym} (h : SameCells l l') (s : Sym) (r : List Sym)
    (hh : HaltsFrom machine q ⟨l', s, r⟩) : HaltsFrom machine q ⟨l, s, r⟩ :=
  (haltsFrom_congr machine q (t := ⟨l, s, r⟩) (t' := ⟨l', s, r⟩)
    ⟨rfl, h, SameCells.refl r⟩).2 hh

theorem halts_right {q : Fin 4} (l : List Sym) (s : Sym) {r r' : List Sym} (h : SameCells r r')
    (hh : HaltsFrom machine q ⟨l, s, r'⟩) : HaltsFrom machine q ⟨l, s, r⟩ :=
  (haltsFrom_congr machine q (t := ⟨l, s, r⟩) (t' := ⟨l, s, r'⟩)
    ⟨rfl, SameCells.refl l, h⟩).2 hh

/-! ## Macro steps -/

/-- `D` on the first cell of `1^i 0 y r`. -/
def dTape (L : List Sym) (y : Sym) (r : List Sym) : Nat → Tape 2
  | 0 => ⟨L, 0, y :: r⟩
  | n + 1 => ⟨L, 1, List.replicate n 1 ++ 0 :: y :: r⟩

theorem d_sweep (y : Sym) (r : List Sym) : ∀ (i : Nat) (L : List Sym),
    HaltsFrom machine 2 ⟨List.replicate i 1 ++ 1 :: L, y, r⟩ →
    HaltsFrom machine 3 (dTape L y r i)
  | 0, L, h => hs (step_D0 L (y :: r)) h
  | n + 1, L, h => by
    refine hs (step_D1 L _) ?_
    have e : (⟨1 :: L, hd0 (List.replicate n 1 ++ 0 :: y :: r),
        (List.replicate n 1 ++ 0 :: y :: r).tail⟩ : Tape 2) = dTape (1 :: L) y r n := by
      cases n <;> rfl
    rw [e]
    apply d_sweep y r n (1 :: L)
    rw [rep_snoc]
    exact h

/-- R1: `[1] 1^i 0 y r → 0 1^(i+1) [y] r`. -/
theorem r1 (i : Nat) (l : List Sym) (y : Sym) (r : List Sym)
    (h : HaltsFrom machine 2 ⟨List.replicate (i + 1) 1 ++ 0 :: l, y, r⟩) :
    HaltsFrom machine 2 ⟨l, 1, List.replicate i 1 ++ 0 :: y :: r⟩ := by
  refine hs (step_C1 l _) ?_
  have e : (⟨0 :: l, hd0 (List.replicate i 1 ++ 0 :: y :: r),
      (List.replicate i 1 ++ 0 :: y :: r).tail⟩ : Tape 2) = dTape (0 :: l) y r i := by
    cases i <;> rfl
  rw [e]
  apply d_sweep y r i (0 :: l)
  rw [rep_snoc]
  exact h

theorem b_sweep (x : Sym) (l : List Sym) : ∀ (k : Nat) (R : List Sym),
    HaltsFrom machine 2 ⟨l, x, List.replicate (k + 1) 0 ++ R⟩ →
    HaltsFrom machine 1 ⟨(List.replicate k 1 ++ 0 :: x :: l).tail,
      hd0 (List.replicate k 1 ++ 0 :: x :: l), R⟩
  | 0, R, h => hs (step_B0 (x :: l) R) h
  | k + 1, R, h => by
    refine hs (step_B1 _ R) ?_
    apply b_sweep x l k (0 :: R)
    rw [rep_snoc]
    exact h

/-- R3: `x 0 1^(k+1) [0] r → [x] 0^(k+1) 1 1 r`. -/
theorem r3 (k : Nat) (x : Sym) (l r : List Sym)
    (h : HaltsFrom machine 2 ⟨l, x, List.replicate (k + 1) 0 ++ 1 :: 1 :: r⟩) :
    HaltsFrom machine 2 ⟨List.replicate (k + 1) 1 ++ 0 :: x :: l, 0, r⟩ := by
  refine hs (step_C0 _ r) ?_
  refine hs (step_A1 (List.replicate k 1 ++ 0 :: x :: l) (1 :: r)) ?_
  exact b_sweep x l k (1 :: 1 :: r) h

/-! ## The counter -/

/-- A digit, written twice. -/
def dig (b : Bool) : Sym := if b then 1 else 0

theorem dig_true : dig true = 1 := rfl
theorem dig_false : dig false = 0 := rfl

def pairs : List Bool → List Sym
  | [] => []
  | b :: c => dig b :: dig b :: pairs c

theorem pairs_append (c d : List Bool) : pairs (c ++ d) = pairs c ++ pairs d := by
  induction c with
  | nil => rfl
  | cons b c ih => simp only [List.cons_append, pairs, ih]

theorem pairs_rep (b : Bool) (n : Nat) :
    pairs (List.replicate n b) = List.replicate (2 * n) (dig b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, pairs, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    rfl

/-- The increment: from `C` on digit 0 = 1 with a one on its left, the leading `1`s of the
    counter become `0`s, the next digit `1`, and `C` returns to the cell left of the counter. -/
theorem inc (j : Nat) (x : Sym) (L : List Sym) (c : List Bool)
    (h : HaltsFrom machine 2 ⟨L, x, pairs (List.replicate (j + 1) false ++ true :: c)⟩) :
    HaltsFrom machine 2 ⟨x :: L, 1, List.replicate (2 * j + 1) 1 ++ 0 :: 0 :: pairs c⟩ := by
  apply r1 (2 * j + 1) (x :: L) 0 (pairs c)
  apply r3 (2 * j + 1) x L (pairs c)
  rw [pairs_append, pairs_rep, show 2 * (j + 1) = 2 * j + 1 + 1 by omega] at h
  exact h

/-! ## Q-states -/

/-- The Q-state `l [hd] w 0 (00)^z 11 pairs(c)`. -/
def qt (l : List Sym) (hd : Sym) (w : List Sym) (z : Nat) (c : List Bool) : Tape 2 :=
  ⟨l, hd, w ++ (List.replicate (2 * z + 1) 0 ++ 1 :: 1 :: pairs c)⟩

/-- A half-tape read least significant cell first. -/
def lv : List Sym → Int
  | [] => 0
  | x :: l => (x.val : Int) + 2 * lv l

/-- A list read most significant cell first. -/
def rv : List Sym → Int
  | [] => 0
  | x :: w => (x.val : Int) * 2 ^ w.length + rv w

/-- The potential of the cells left of the wall, in units of `2^(−E)`. -/
def base (l : List Sym) (hd : Sym) (w : List Sym) : Int :=
  4 * rv w + 2 ^ (w.length + 1) * (2 * (hd.val : Int) + 4 * lv l - 1)

/-- The same potential measured from the counter's first digit `1`. -/
def mu (l : List Sym) (hd : Sym) (w : List Sym) (z : Nat) : Int :=
  4 ^ z * base l hd w

theorem val_nonneg (x : Sym) : (0 : Int) ≤ (x.val : Int) := Int.natCast_nonneg _

theorem pow_pos2 (n : Nat) : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)

theorem lv_nonneg : ∀ l : List Sym, 0 ≤ lv l
  | [] => Int.le_refl 0
  | x :: l => by
    have := lv_nonneg l
    have := val_nonneg x
    simp only [lv]
    omega

theorem rv_nonneg : ∀ w : List Sym, 0 ≤ rv w
  | [] => Int.le_refl 0
  | x :: w => by
    have := rv_nonneg w
    have := Int.mul_nonneg (val_nonneg x) (Int.le_of_lt (pow_pos2 w.length))
    simp only [rv]
    omega

/-- Polynomial arithmetic over `Int` without `grind`, whose proofs use `Classical.choice`:
    distribute, put every product of variables in one order with its numerals last, and leave
    the rest to `omega`, which reads each product of variables as an atom. The atoms are made
    variables first (`generalize`), so that the numerals sort after them. -/
macro "poly" : tactic => `(tactic| (
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul,
    Int.mul_zero, Int.zero_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at *
  try simp only [← Int.mul_assoc] at *
  omega))

theorem lv_append (A B : List Sym) : lv (A ++ B) = lv A + 2 ^ A.length * lv B := by
  induction A with
  | nil => simp [lv]
  | cons x A ih =>
    simp only [List.cons_append, lv, ih, List.length_cons, Int.pow_add, Int.pow_one]
    generalize (2 : Int) ^ A.length = P
    generalize lv A = a
    generalize lv B = b
    generalize ((x.val : Nat) : Int) = X
    poly

theorem rv_append (A B : List Sym) : rv (A ++ B) = rv A * 2 ^ B.length + rv B := by
  induction A with
  | nil => simp [rv]
  | cons x A ih =>
    simp only [List.cons_append, rv, ih, List.length_append, Int.pow_add]
    generalize (2 : Int) ^ A.length = P
    generalize (2 : Int) ^ B.length = Q
    generalize rv A = a
    generalize rv B = b
    generalize ((x.val : Nat) : Int) = X
    poly

theorem lv_rep (n : Nat) (x : Sym) : lv (List.replicate n x) = (x.val : Int) * (2 ^ n - 1) := by
  induction n with
  | zero => simp [lv]
  | succ n ih =>
    simp only [List.replicate_succ, lv, ih, Int.pow_add, Int.pow_one]
    generalize (2 : Int) ^ n = P
    generalize ((x.val : Nat) : Int) = X
    poly

theorem rv_rep (n : Nat) (x : Sym) : rv (List.replicate n x) = (x.val : Int) * (2 ^ n - 1) := by
  induction n with
  | zero => simp [rv]
  | succ n ih =>
    simp only [List.replicate_succ, rv, ih, List.length_replicate, Int.pow_add, Int.pow_one]
    generalize (2 : Int) ^ n = P
    generalize ((x.val : Nat) : Int) = X
    poly

theorem lv_hd_tail (l : List Sym) : lv l = ((hd0 l).val : Int) + 2 * lv l.tail := by
  cases l with
  | nil => simp [lv, hd0]
  | cons x l => rfl

theorem val_one : ((1 : Sym).val : Int) = 1 := rfl
theorem val_zero : ((0 : Sym).val : Int) = 0 := rfl

/-! ## Shapes -/

/-- A list is a run of `1`s, then nothing, a `0`, or a `0` and more. -/
theorem split_w : ∀ w : List Sym, ∃ i T, w = List.replicate i 1 ++ T ∧
    (T = [] ∨ T = [0] ∨ ∃ y w'', T = 0 :: y :: w'')
  | [] => ⟨0, [], rfl, .inl rfl⟩
  | x :: w => by
    rcases sym_cases x with rfl | rfl
    · cases w with
      | nil => exact ⟨0, [0], rfl, .inr (.inl rfl)⟩
      | cons y w'' => exact ⟨0, 0 :: y :: w'', rfl, .inr (.inr ⟨y, w'', rfl⟩)⟩
    · obtain ⟨i, T, rfl, hT⟩ := split_w w
      exact ⟨i + 1, T, rfl, hT⟩

/-- A half-tape that starts with a `1`, written out to a run of `1`s, a `0` and one more cell. -/
theorem split_l : ∀ l : List Sym, hd0 l = 1 → ∃ k x l'',
    SameCells l (List.replicate (k + 1) 1 ++ 0 :: x :: l'') ∧
      lv l = lv (List.replicate (k + 1) 1 ++ 0 :: x :: l'')
  | [], h => absurd h (by decide)
  | x :: l, h => by
    have hx : x = 1 := h
    subst hx
    rcases sym_cases (hd0 l) with h0 | h1
    · cases l with
      | nil =>
        refine ⟨0, 0, [], ?_, ?_⟩
        · exact SameCells.cons 1 (sameCells_append_replicate [] 2).symm
        · simp [lv]
      | cons y l' =>
        have hy : y = 0 := h0
        subst hy
        refine ⟨0, hd0 l', l'.tail, ?_, ?_⟩
        · exact SameCells.cons 1 (SameCells.cons 0 (sameCells_hd_tail l'))
        · show lv (1 :: 0 :: l') = lv (1 :: 0 :: hd0 l' :: l'.tail)
          simp only [lv]
          rw [lv_hd_tail l']
    · obtain ⟨k, x, l'', hs', hv⟩ := split_l l h1
      refine ⟨k + 1, x, l'', hs'.cons 1, ?_⟩
      show lv (1 :: l) = lv (1 :: (List.replicate (k + 1) 1 ++ 0 :: x :: l''))
      simp only [lv, hv]

/-- A counter, written out to its leading `1`s and a `0` digit after them. -/
theorem split_c : ∀ c : List Bool, ∃ j c'',
    SameCells (pairs c) (pairs (List.replicate j true ++ false :: c''))
  | [] => ⟨0, [], (sameCells_append_replicate [] 2).symm⟩
  | false :: c => ⟨0, c, SameCells.refl _⟩
  | true :: c => by
    obtain ⟨j, c'', h⟩ := split_c c
    exact ⟨j + 1, c'', (h.cons _).cons _⟩

/-! ## Q-steps -/

theorem qt_R3 (k : Nat) (x : Sym) (l'' w : List Sym) (z : Nat) (c : List Bool)
    (h : HaltsFrom machine 2 (qt l'' x (List.replicate (k + 1) 0 ++ 1 :: 1 :: w) z c)) :
    HaltsFrom machine 2 (qt (List.replicate (k + 1) 1 ++ 0 :: x :: l'') 0 w z c) := by
  apply r3
  simpa [qt, List.append_assoc] using h

theorem qt_R1 (i : Nat) (l : List Sym) (y : Sym) (w'' : List Sym) (z : Nat) (c : List Bool)
    (h : HaltsFrom machine 2 (qt (List.replicate (i + 1) 1 ++ 0 :: l) y w'' z c)) :
    HaltsFrom machine 2 (qt l 1 (List.replicate i 1 ++ 0 :: y :: w'') z c) := by
  simp only [qt, List.append_assoc, List.cons_append]
  exact r1 i l y _ h

theorem qt_wall (i : Nat) (l : List Sym) (z : Nat) (c : List Bool)
    (h : HaltsFrom machine 2
      (qt l.tail (hd0 l) (List.replicate i 0) 0 (List.replicate z false ++ true :: c))) :
    HaltsFrom machine 2 (qt l 1 (List.replicate i 1 ++ [0]) z c) := by
  have e : List.replicate (2 * z + 1) (0 : Sym) = 0 :: List.replicate (2 * z) 0 := rfl
  simp only [qt, List.append_assoc, List.cons_append, List.nil_append, e]
  apply r1 i l 0
  apply halts_left (sameCells_append_left (List.replicate (i + 1) 1)
    ((sameCells_hd_tail l).cons 0))
  apply r3 i (hd0 l) l.tail
  simp only [qt, pairs_append, pairs_rep, pairs, dig_true, dig_false] at h
  have e2 : ∀ X : List Sym, List.replicate i (0 : Sym) ++ (List.replicate (2 * 0 + 1) 0 ++ X) =
      List.replicate (i + 1) 0 ++ X := fun X => rep_snoc i 0 X
  rw [e2] at h
  exact h

theorem qt_zero (i : Nat) (l : List Sym) (z : Nat) (c : List Bool)
    (h : HaltsFrom machine 2 (qt l.tail (hd0 l) (List.replicate (i + 1) 0 ++ [1, 1]) z c)) :
    HaltsFrom machine 2 (qt l 1 (List.replicate i 1) (z + 1) c) := by
  have e : List.replicate (2 * (z + 1) + 1) (0 : Sym) =
      0 :: 0 :: List.replicate (2 * z + 1) 0 := by
    rw [show 2 * (z + 1) + 1 = 2 * z + 1 + 1 + 1 by omega]; rfl
  simp only [qt, e]
  apply r1 i l 0
  apply halts_left (sameCells_append_left (List.replicate (i + 1) 1)
    ((sameCells_hd_tail l).cons 0))
  apply r3 i (hd0 l) l.tail
  simpa [qt, List.append_assoc] using h

theorem qt_one (i : Nat) (l : List Sym) (j : Nat) (c'' : List Bool)
    (h : HaltsFrom machine 2 (qt (List.replicate i 1 ++ 0 :: l).tail
      (hd0 (List.replicate i 1 ++ 0 :: l)) [] 0 (List.replicate j false ++ true :: c''))) :
    HaltsFrom machine 2
      (qt l 1 (List.replicate i 1) 0 (List.replicate j true ++ false :: c'')) := by
  have e1 : (1 : Sym) :: 1 :: pairs (List.replicate j true ++ false :: c'') =
      1 :: (List.replicate (2 * j + 1) 1 ++ 0 :: 0 :: pairs c'') := by
    rw [pairs_append, pairs_rep]; rfl
  simp only [qt, Nat.mul_zero, Nat.zero_add, List.replicate_one, List.cons_append,
    List.nil_append, e1]
  apply r1 i l 1
  show HaltsFrom machine 2 ⟨1 :: (List.replicate i 1 ++ 0 :: l), 1,
    List.replicate (2 * j + 1) 1 ++ 0 :: 0 :: pairs c''⟩
  apply inc j 1 (List.replicate i 1 ++ 0 :: l) c''
  have e2 : pairs (List.replicate (j + 1) false ++ true :: c'') =
      List.replicate 0 1 ++ 0 :: 0 :: pairs (List.replicate j false ++ true :: c'') := by
    rw [List.replicate_succ]; rfl
  rw [e2]
  apply r1 0
  have e3 : List.replicate i (1 : Sym) ++ 0 :: l =
      hd0 (List.replicate i 1 ++ 0 :: l) :: (List.replicate i 1 ++ 0 :: l).tail := by
    cases i <;> rfl
  rw [e3]
  apply r3 0
  simpa [qt] using h

/-! ## The potential falls -/

theorem base_pos (l : List Sym) (hd : Sym) (w : List Sym)
    (h : 2 ≤ 2 * (hd.val : Int) + 4 * lv l) : 0 < base l hd w := by
  have := Int.mul_pos (pow_pos2 (w.length + 1)) (show (0 : Int) < 2 * hd.val + 4 * lv l - 1 by omega)
  have := rv_nonneg w
  simp only [base]
  omega

theorem base_R3 (k : Nat) (x : Sym) (l'' w : List Sym) :
    base l'' x (List.replicate (k + 1) 0 ++ 1 :: 1 :: w) <
      base (List.replicate (k + 1) 1 ++ 0 :: x :: l'') 0 w := by
  simp only [base, lv_append, rv_append, lv_rep, rv_rep, lv, rv, List.length_append,
    List.length_replicate, List.length_cons, val_one, val_zero, Int.pow_add, Int.pow_one]
  have hP := pow_pos2 w.length
  have hQ := pow_pos2 k
  have hPQ := Int.mul_nonneg (Int.le_of_lt hP) (show (0 : Int) ≤ 2 ^ k - 1 by omega)
  generalize (2 : Int) ^ w.length = P at hP hPQ ⊢
  generalize (2 : Int) ^ k = Q at hQ hPQ ⊢
  generalize ((x.val : Nat) : Int) = X
  generalize lv l'' = Y
  generalize rv w = V
  poly

theorem base_R1 (i : Nat) (l : List Sym) (y : Sym) (w'' : List Sym) :
    base (List.replicate (i + 1) 1 ++ 0 :: l) y w'' <
      base l 1 (List.replicate i 1 ++ 0 :: y :: w'') := by
  simp only [base, lv_append, rv_append, lv_rep, rv_rep, lv, rv, List.length_append,
    List.length_replicate, List.length_cons, val_one, val_zero, Int.pow_add, Int.pow_one]
  have hP := pow_pos2 w''.length
  have hQ := pow_pos2 i
  have hPQ := Int.mul_nonneg (Int.le_of_lt hP) (show (0 : Int) ≤ 2 ^ i - 1 by omega)
  generalize (2 : Int) ^ w''.length = P at hP hPQ ⊢
  generalize (2 : Int) ^ i = Q at hQ hPQ ⊢
  generalize ((y.val : Nat) : Int) = X
  generalize lv l = Y
  generalize rv w'' = V
  poly

theorem base_wall (i : Nat) (l : List Sym) :
    base l.tail (hd0 l) (List.replicate i 0) < base l 1 (List.replicate i 1 ++ [0]) := by
  simp only [base, rv_append, rv_rep, rv, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil, val_one, val_zero, Int.pow_add, Int.pow_one,
    Int.pow_zero]
  rw [lv_hd_tail l]
  have hP := pow_pos2 i
  have hX := Int.mul_nonneg (Int.le_of_lt hP) (val_nonneg (hd0 l))
  have hY := Int.mul_nonneg (Int.le_of_lt hP) (lv_nonneg l.tail)
  generalize (2 : Int) ^ i = P at hP hX hY ⊢
  generalize (((hd0 l).val : Nat) : Int) = X at hX ⊢
  generalize lv l.tail = Y at hY ⊢
  poly

theorem base_zero (i : Nat) (l : List Sym) :
    base l.tail (hd0 l) (List.replicate (i + 1) 0 ++ [1, 1]) <
      4 * base l 1 (List.replicate i 1) := by
  simp only [base, rv_append, rv_rep, rv, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil, val_one, val_zero, Int.pow_add, Int.pow_one,
    Int.pow_zero]
  rw [lv_hd_tail l]
  have hP := pow_pos2 i
  generalize (2 : Int) ^ i = P at hP ⊢
  generalize (((hd0 l).val : Nat) : Int) = X
  generalize lv l.tail = Y
  poly

theorem base_one (i : Nat) (l : List Sym) :
    base (List.replicate i 1 ++ 0 :: l).tail (hd0 (List.replicate i 1 ++ 0 :: l)) [] <
      base l 1 (List.replicate i 1) := by
  have hM := lv_hd_tail (List.replicate i 1 ++ 0 :: l)
  have hM' := lv_append (List.replicate i 1) (0 :: l)
  simp only [lv, lv_rep, List.length_replicate, val_one, val_zero] at hM'
  simp only [base, rv_rep, rv, List.length_replicate, List.length_nil, val_one, Int.pow_add,
    Int.pow_one, Int.pow_zero]
  have hP := pow_pos2 i
  generalize lv (List.replicate i 1 ++ 0 :: l) = m at hM hM'
  generalize (2 : Int) ^ i = P at hP hM' ⊢
  generalize (((hd0 (List.replicate i 1 ++ 0 :: l)).val : Nat) : Int) = H at hM ⊢
  generalize lv (List.replicate i 1 ++ 0 :: l).tail = T at hM ⊢
  generalize lv l = Y at hM' ⊢
  poly

/-! ## Every Q-state halts -/

theorem toNat_lt {a b : Int} {m : Nat} (h0 : 0 < b) (h : a < b) (hm : b.toNat ≤ m) :
    a.toNat < m := by
  omega

theorem q_step (m : Nat)
    (ih : ∀ l hd w z c, (mu l hd w z).toNat < m → HaltsFrom machine 2 (qt l hd w z c))
    (l : List Sym) (hd : Sym) (w : List Sym) (z : Nat) (c : List Bool)
    (hm : (mu l hd w z).toNat ≤ m) : HaltsFrom machine 2 (qt l hd w z c) := by
  have h4 : (0 : Int) < 4 ^ z := Int.pow_pos (by decide)
  rcases sym_cases hd with rfl | rfl
  · rcases sym_cases (hd0 l) with h0 | h1
    · exact halt_C l _ h0
    · obtain ⟨k, x, l'', hsame, hlv⟩ := split_l l h1
      have hmu : mu l 0 w z = mu (List.replicate (k + 1) 1 ++ 0 :: x :: l'') 0 w z := by
        simp only [mu, base, hlv]
      have hpos : 0 < base (List.replicate (k + 1) 1 ++ 0 :: x :: l'') 0 w := by
        apply base_pos
        have := lv_nonneg (0 :: x :: l'')
        have := pow_pos2 (k + 1)
        have := Int.mul_nonneg (Int.le_of_lt (pow_pos2 (k + 1))) (lv_nonneg (0 :: x :: l''))
        rw [lv_append, lv_rep]
        simp only [val_zero, val_one, List.length_replicate]
        omega
      apply halts_left hsame 0
      apply qt_R3
      apply ih
      apply toNat_lt (Int.mul_pos h4 hpos)
        (Int.mul_lt_mul_of_pos_left (base_R3 k x l'' w) h4)
      rw [hmu] at hm
      exact hm
  · obtain ⟨i, T, rfl, hT⟩ := split_w w
    have hpos : ∀ w', 0 < base l 1 w' := fun w' => by
      apply base_pos; have := lv_nonneg l; simp only [val_one]; omega
    rcases hT with rfl | rfl | ⟨y, w'', rfl⟩
    · rw [List.append_nil] at hm ⊢
      cases z with
      | zero =>
        obtain ⟨j, c'', hc⟩ := split_c c
        apply halts_right l 1 (sameCells_append_left (List.replicate i 1)
          (sameCells_append_left (List.replicate (2 * 0 + 1) 0) ((hc.cons 1).cons 1)))
        apply qt_one i l j c''
        apply ih
        apply toNat_lt (Int.mul_pos h4 (hpos _))
          (Int.mul_lt_mul_of_pos_left (base_one i l) h4)
        exact hm
      | succ z =>
        have h4' : (0 : Int) < 4 ^ z := Int.pow_pos (by decide)
        apply qt_zero i l z c
        apply ih
        apply toNat_lt (Int.mul_pos h4 (hpos _)) _ hm
        simp only [mu]
        rw [Int.pow_succ, Int.mul_assoc]
        exact Int.mul_lt_mul_of_pos_left (base_zero i l) h4'
    · apply qt_wall i l z c
      apply ih
      apply toNat_lt (Int.mul_pos h4 (hpos _)) _ hm
      have hb := base_wall i l
      have hp := hpos (List.replicate i 1 ++ [0])
      have h1 : (1 : Int) ≤ 4 ^ z := h4
      have := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hp)
      simp only [mu, Int.pow_zero, Int.one_mul] at this ⊢
      omega
    · apply qt_R1 i l y w'' z c
      apply ih
      exact toNat_lt (Int.mul_pos h4 (hpos _))
        (Int.mul_lt_mul_of_pos_left (base_R1 i l y w'') h4) hm

theorem q_halts : ∀ (m : Nat) (l : List Sym) (hd : Sym) (w : List Sym) (z : Nat)
    (c : List Bool), (mu l hd w z).toNat ≤ m → HaltsFrom machine 2 (qt l hd w z c)
  | 0 => q_step 0 (fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _))
  | m + 1 => q_step (m + 1) (fun l hd w z c h => q_halts m l hd w z c (by omega))

/-! ## The frontier, and the machine -/

/-- `CounterC`'s open hypothesis: from `C` on a blank with only blanks to its right, the machine
    halts. One R3 leads to the Q-state `l'' [x] 0^k 0 11`. -/
theorem frontierHalts : Decidability.M4N2.Docket.CounterC.FrontierHalts := by
  intro L k
  show HaltsFrom machine 2 ⟨L, 0, List.replicate k 0⟩
  rcases sym_cases (hd0 L) with h0 | h1
  · exact halt_C L _ h0
  · obtain ⟨k', x, l'', hsame, _⟩ := split_l L h1
    apply halts_left hsame 0
    apply halts_right _ 0 (sameCells_append_replicate [] k)
    apply r3 k' x l'' []
    have e : List.replicate (k' + 1) (0 : Sym) ++ [1, 1] =
        List.replicate k' 0 ++ (List.replicate (2 * 0 + 1) 0 ++ 1 :: 1 :: pairs []) :=
      (rep_snoc k' 0 [1, 1]).symm
    rw [e]
    exact q_halts _ l'' x (List.replicate k' 0) 0 [] (Nat.le_refl _)

/-- The machine halts from every state and every finite tape. -/
theorem halts_all (q : Fin 4) (t : Tape 2) : HaltsFrom machine q t :=
  Decidability.M4N2.Docket.CounterC.halts_of_frontier frontierHalts q t

/-- The decider: every configuration halts. -/
def decider : Fin 4 → Tape 2 → Bool := fun _ _ => true

/-- `---1LB_0LC0LB_1LA0RD_1RC1RD` halts from a configuration exactly when `decider` says so. -/
theorem decided_table : MachineDecidedBy machine decider :=
  fun q t => ⟨fun _ => halts_all q t, fun _ => rfl⟩

/-- `machine` is the table of code 245,849,103, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 245849103 := by decide +kernel

/-- The same theorem for the machine of the hole's code. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 245849103) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Halters.H2
