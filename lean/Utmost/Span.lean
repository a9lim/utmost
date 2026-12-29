import Utmost.Mitm
import Utmost.Blanks
import Utmost.Pigeonhole

/-!
# Space bounds: a potential that never rises

Every other per-machine certificate of `(4, 2)` bounds time: a rank that falls
at each step (`Utmost/Rank.lean`), or a measure on visits. For a binary
counter that halts, such a measure has to count the remaining time, which is
exponential in the digits. This file bounds space instead, in the shape of
Yokoyama's decision of the reversible `(4, 2)` machines
(`yokoyama-lab/small-machine-zoo`, `Ghost.lean` without its ghost automata):
a potential that does not rise bounds the length of the tape, so the run
lives among finitely many configurations, and running the machine for as
many steps as there are of them decides it. `decidability/targets/4x2-span.md`
has the account; certificates come from `decidability/docket4x2/spancert.py`.

**The potential.** A `Mitm` supplies the side automata, read from the far end
of each half-tape toward the head, and a closed set `N` of classes that never
halt (often empty). A `Pot` gives each cell a weight from its symbol and the
state its side's automaton is in on the cells beyond it (`wL`, `wR`), and each
class a number (`g`). The value of a configuration is the sum of the weights
of both half-tapes and the number of its class (`value`).

**The check** (`check`, finite):

- `Mitm.check`: `N` is closed and halts nowhere.
- `shapeB`: a blank with nothing but blanks beyond it weighs `0`, and every
  other cell weighs at least `1`; and an automaton leaves state `0` on
  anything but a blank read in state `0`, so that state `0` is the blank
  half-tape exactly.
- `checkRight`, `checkLeft`: at every step between two unmarked classes the
  value does not rise. A step moves one cell from one side to the other, so
  the change is the weight of the cell gained, less the weight of the cell
  lost, plus the change of the class's number. That is one inequality per
  class transition, and every class transition is made by real
  configurations, so the check is exact for potentials of this shape.

**The argument.** The weights bound the half-tapes: a half-tape with its
blanks at the far end cut off (`trim`) is no longer than its weight
(`length_trim_le`). Along a run that halts no configuration is marked, so the
value never rises, and every configuration of the run is one of fewer than
`fuel m n E` tapes up to blanks at their ends, `E` the value at the start
(`code`, `code_lt`, `code_inj`). A run that halts never meets the same such
tape twice (`not_halts_of_repeat`), so it halts within `fuel m n E` steps, and
the decider runs the machine that long (`decide`, `machineDecidedBy`).

The bound is astronomical and the decider is never meant to be run; it is
computable, which is what a decider has to be. The family takes machines that
halt from every start in time exponential in the tape and space linear in it,
which a rank cannot: the binary counters of `(4, 2)` whose digits grow into
fuel left on the tape (`decidability/targets/4x2-span.md`, sections 1 and 2).
-/

namespace Utmost

namespace Span

/-! ## The potential -/

/-- Cell weights for the left and right half-tapes, `wL a x` for a cell `x`
    whose far side is in state `a`, and a number `g a q s b` for each class. -/
structure Pot where
  wL : Nat → Nat → Nat
  wR : Nat → Nat → Nat
  g : Nat → Nat → Nat → Nat → Nat

/-- A potential read from flat tables: `wL[a·n + x]`, `wR[b·n + x]` and
    `g[((a·m + q)·n + s)·kR + b]`, the indexing of `Mitm.ofTables`. -/
def Pot.ofTables (m n kR : Nat) (wL wR g : List Nat) : Pot where
  wL := fun a x => wL.getD (a * n + x) 0
  wR := fun b x => wR.getD (b * n + x) 0
  g := fun a q s b => g.getD (((a * m + q) * n + s) * kR + b) 0

/-- The weight of a left half-tape (nearest cell first). -/
def phiL {n : Nat} (A : Mitm) (P : Pot) : List (Fin n) → Nat
  | [] => 0
  | x :: xs => P.wL (A.classL xs) x.val + phiL A P xs

/-- The weight of a right half-tape (nearest cell first). -/
def phiR {n : Nat} (A : Mitm) (P : Pot) : List (Fin n) → Nat
  | [] => 0
  | x :: xs => P.wR (A.classR xs) x.val + phiR A P xs

/-- The value of a configuration: the weights of its half-tapes and the
    number of its class. -/
def value {m n : Nat} (A : Mitm) (P : Pot) (q : Fin m) (t : Tape n) : Nat :=
  phiL A P t.left + phiR A P t.right +
    P.g (A.classL t.left) q.val t.head.val (A.classR t.right)

/-! ## The check -/

/-- The weights and automata have the shape the bound needs. -/
def shapeB (A : Mitm) (P : Pot) (n : Nat) : Bool :=
  Nat.beq (P.wL 0 0) 0 && Nat.beq (P.wR 0 0) 0
    && allFin A.kL (fun a => allFin n (fun x =>
      (Nat.beq a.val 0 && Nat.beq x.val 0) ||
        (!Nat.beq (A.dL a.val x.val) 0 && Nat.blt 0 (P.wL a.val x.val))))
    && allFin A.kR (fun b => allFin n (fun x =>
      (Nat.beq b.val 0 && Nat.beq x.val 0) ||
        (!Nat.beq (A.dR b.val x.val) 0 && Nat.blt 0 (P.wR b.val x.val))))

/-- The value does not rise at a step that moves right between unmarked
    classes. The source's right half-tape is `x` on top of a half-tape of
    class `b'`, as in `Mitm.checkRight`. -/
def checkRight {m n : Nat} (A : Mitm) (P : Pot) (M : TM m n) : Bool :=
  allFin A.kL fun a => allFin m fun q => allFin n fun s =>
  allFin A.kR fun b' => allFin n fun x =>
    A.nonhalt a.val q.val s.val (A.dR b'.val x.val) ||
      match M.trans q s with
      | .halt => true
      | .step w .R q' =>
        A.nonhalt (A.dL a.val w.val) q'.val x.val b'.val ||
          Nat.ble (P.wL a.val w.val + P.g (A.dL a.val w.val) q'.val x.val b'.val)
            (P.wR b'.val x.val + P.g a.val q.val s.val (A.dR b'.val x.val))
      | .step _ .L _ => true

/-- The mirror image of `checkRight` for steps that move left. -/
def checkLeft {m n : Nat} (A : Mitm) (P : Pot) (M : TM m n) : Bool :=
  allFin A.kL fun a' => allFin n fun x => allFin m fun q => allFin n fun s =>
  allFin A.kR fun b =>
    A.nonhalt (A.dL a'.val x.val) q.val s.val b.val ||
      match M.trans q s with
      | .halt => true
      | .step w .L q' =>
        A.nonhalt a'.val q'.val x.val (A.dR b.val w.val) ||
          Nat.ble (P.wR b.val w.val + P.g a'.val q'.val x.val (A.dR b.val w.val))
            (P.wL a'.val x.val + P.g (A.dL a'.val x.val) q.val s.val b.val)
      | .step _ .R _ => true

/-- The whole check. -/
def check {m n : Nat} (A : Mitm) (P : Pot) (M : TM m n) : Bool :=
  A.check M && shapeB A P n && checkRight A P M && checkLeft A P M

theorem beq_true {a b : Nat} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

/-- What `shapeB` says. -/
theorem shapeB_spec {A : Mitm} {P : Pot} {n : Nat} (h : shapeB A P n = true) :
    P.wL 0 0 = 0 ∧ P.wR 0 0 = 0 ∧
      (∀ a, a < A.kL → ∀ x : Fin n, (a = 0 ∧ x.val = 0) ∨ (A.dL a x.val ≠ 0 ∧ 1 ≤ P.wL a x.val)) ∧
      (∀ b, b < A.kR → ∀ x : Fin n, (b = 0 ∧ x.val = 0) ∨ (A.dR b x.val ≠ 0 ∧ 1 ≤ P.wR b x.val)) := by
  simp only [shapeB, Bool.and_eq_true, allFin_eq_true_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨beq_true h1, beq_true h2, ?_, ?_⟩
  · intro a ha x
    have hc := h3 ⟨a, ha⟩ x
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hc
    rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨beq_true e1, beq_true e2⟩
    · exact Or.inr ⟨Nat.ne_of_beq_eq_false e1, e2⟩
  · intro b hb x
    have hc := h4 ⟨b, hb⟩ x
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hc
    rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨beq_true e1, beq_true e2⟩
    · exact Or.inr ⟨Nat.ne_of_beq_eq_false e1, e2⟩

/-- What `checkRight` says about one step. -/
theorem checkRight_spec {m n : Nat} {A : Mitm} {P : Pot} {M : TM m n}
    (h : checkRight A P M = true)
    (a : Nat) (ha : a < A.kL) (q : Fin m) (s : Fin n) (b' : Nat) (hb : b' < A.kR) (x : Fin n)
    (hN : A.nonhalt a q.val s.val (A.dR b' x.val) = false)
    (w : Fin n) (q' : Fin m) (htr : M.trans q s = .step w .R q')
    (hN' : A.nonhalt (A.dL a w.val) q'.val x.val b' = false) :
    P.wL a w.val + P.g (A.dL a w.val) q'.val x.val b' ≤
      P.wR b' x.val + P.g a q.val s.val (A.dR b' x.val) := by
  simp only [checkRight, allFin_eq_true_iff] at h
  have hc := h ⟨a, ha⟩ q s ⟨b', hb⟩ x
  simp only [hN, Bool.false_or, htr, hN'] at hc
  exact Nat.le_of_ble_eq_true hc

/-- What `checkLeft` says about one step. -/
theorem checkLeft_spec {m n : Nat} {A : Mitm} {P : Pot} {M : TM m n}
    (h : checkLeft A P M = true)
    (a' : Nat) (ha : a' < A.kL) (x : Fin n) (q : Fin m) (s : Fin n) (b : Nat) (hb : b < A.kR)
    (hN : A.nonhalt (A.dL a' x.val) q.val s.val b = false)
    (w : Fin n) (q' : Fin m) (htr : M.trans q s = .step w .L q')
    (hN' : A.nonhalt a' q'.val x.val (A.dR b w.val) = false) :
    P.wR b w.val + P.g a' q'.val x.val (A.dR b w.val) ≤
      P.wL a' x.val + P.g (A.dL a' x.val) q.val s.val b := by
  simp only [checkLeft, allFin_eq_true_iff] at h
  have hc := h ⟨a', ha⟩ x q s ⟨b, hb⟩
  simp only [hN, Bool.false_or, htr, hN'] at hc
  exact Nat.le_of_ble_eq_true hc

/-! ## One step does not raise the value -/

/-- Every right half-tape is a cell `x` on top of a half-tape `rs`, as far as
    its class, its weight and a move onto it can tell. -/
theorem right_decomp {n : Nat} [NeZero n] (A : Mitm) (P : Pot) (h0 : A.dR 0 0 = 0)
    (hw : P.wR 0 0 = 0) (r : List (Fin n)) :
    ∃ (x : Fin n) (rs : List (Fin n)),
      A.classR r = A.dR (A.classR rs) x.val ∧
        phiR A P r = P.wR (A.classR rs) x.val + phiR A P rs ∧
        ∀ (l : List (Fin n)) (s : Fin n),
          Tape.moveRight { left := l, head := s, right := r } =
            { left := s :: l, head := x, right := rs } := by
  cases r with
  | nil =>
    refine ⟨blank n, [], h0.symm, ?_, fun _ _ => rfl⟩
    show 0 = P.wR 0 0 + 0
    rw [hw]
  | cons x rs => exact ⟨x, rs, rfl, rfl, fun _ _ => rfl⟩

/-- Every left half-tape is a cell `x` on top of a half-tape `ls`. -/
theorem left_decomp {n : Nat} [NeZero n] (A : Mitm) (P : Pot) (h0 : A.dL 0 0 = 0)
    (hw : P.wL 0 0 = 0) (l : List (Fin n)) :
    ∃ (x : Fin n) (ls : List (Fin n)),
      A.classL l = A.dL (A.classL ls) x.val ∧
        phiL A P l = P.wL (A.classL ls) x.val + phiL A P ls ∧
        ∀ (s : Fin n) (r : List (Fin n)),
          Tape.moveLeft { left := l, head := s, right := r } =
            { left := ls, head := x, right := s :: r } := by
  cases l with
  | nil =>
    refine ⟨blank n, [], h0.symm, ?_, fun _ _ => rfl⟩
    show 0 = P.wL 0 0 + 0
    rw [hw]
  | cons x ls => exact ⟨x, ls, rfl, rfl, fun _ _ => rfl⟩

/-- **One step.** A step from an unmarked configuration to an unmarked one
    does not raise the value. -/
theorem step_le {m n : Nat} [NeZero n] {A : Mitm} {P : Pot} {M : TM m n}
    (h : check A P M = true) (q : Fin m) (t : Tape n) (hN : A.inN q t = false)
    (q' : Fin m) (t' : Tape n) (hs : step M (.running q t) = .running q' t')
    (hN' : A.inN q' t' = false) :
    value A P q' t' ≤ value A P q t := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hA, hsh⟩, hR⟩, hL⟩ := h
  have hwf : A.wellFormed n = true := by
    simp only [Mitm.check, Bool.and_eq_true] at hA
    exact hA.1.1
  obtain ⟨hkL, hkR, hdL, hdR, hL0, hR0⟩ := A.wellFormed_spec n hwf
  obtain ⟨hwL0, hwR0, _, _⟩ := shapeB_spec hsh
  cases htr : M.trans q t.head with
  | halt =>
    simp only [step, htr] at hs
    exact absurd hs nofun
  | step w d q2 =>
    cases d with
    | R =>
      obtain ⟨x, rs, hcr, hpr, hmr⟩ := right_decomp A P hR0 hwR0 t.right
      have hstep : step M (.running q t) =
          .running q2 { left := w :: t.left, head := x, right := rs } := by
        simp only [step, htr, Tape.move]
        rw [hmr]
      rw [hstep] at hs
      injection hs with hq ht
      subst hq ht
      have hsrc : A.nonhalt (A.classL t.left) q.val t.head.val
          (A.dR (A.classR rs) x.val) = false := by
        rw [← hcr]; exact hN
      have hle := checkRight_spec hR _ (A.classL_lt hkL hdL _) q t.head _
        (A.classR_lt hkR hdR _) x hsrc w q2 htr hN'
      show phiL A P (w :: t.left) + phiR A P rs +
          P.g (A.classL (w :: t.left)) q2.val x.val (A.classR rs) ≤
        phiL A P t.left + phiR A P t.right +
          P.g (A.classL t.left) q.val t.head.val (A.classR t.right)
      rw [hpr, hcr]
      show P.wL (A.classL t.left) w.val + phiL A P t.left + phiR A P rs +
          P.g (A.dL (A.classL t.left) w.val) q2.val x.val (A.classR rs) ≤ _
      omega
    | L =>
      obtain ⟨x, ls, hcl, hpl, hml⟩ := left_decomp A P hL0 hwL0 t.left
      have hstep : step M (.running q t) =
          .running q2 { left := ls, head := x, right := w :: t.right } := by
        simp only [step, htr, Tape.move]
        rw [hml]
      rw [hstep] at hs
      injection hs with hq ht
      subst hq ht
      have hsrc : A.nonhalt (A.dL (A.classL ls) x.val) q.val t.head.val
          (A.classR t.right) = false := by
        rw [← hcl]; exact hN
      have hle := checkLeft_spec hL _ (A.classL_lt hkL hdL _) x q t.head _
        (A.classR_lt hkR hdR _) hsrc w q2 htr hN'
      show phiL A P ls + phiR A P (w :: t.right) +
          P.g (A.classL ls) q2.val x.val (A.classR (w :: t.right)) ≤
        phiL A P t.left + phiR A P t.right +
          P.g (A.classL t.left) q.val t.head.val (A.classR t.right)
      rw [hpl, hcl]
      show phiL A P ls + (P.wR (A.classR t.right) w.val + phiR A P t.right) +
          P.g (A.classL ls) q2.val x.val (A.dR (A.classR t.right) w.val) ≤ _
      omega

/-! ## The weight bounds the tape -/

/-- A half-tape with the blanks at its far end cut off. -/
def trim {n : Nat} : List (Fin n) → List (Fin n)
  | [] => []
  | x :: xs => if trim xs = [] ∧ x.val = 0 then [] else x :: trim xs

/-- Cutting off blanks at the far end keeps the cells. -/
theorem sameCells_trim {n : Nat} [NeZero n] : ∀ l : List (Fin n), SameCells l (trim l)
  | [] => SameCells.refl _
  | x :: xs => by
    have ih := sameCells_trim xs
    by_cases hc : trim xs = [] ∧ x.val = 0
    · have hx : x = blank n := Fin.ext hc.2
      have e : trim (x :: xs) = [] := if_pos hc
      rw [e, hx]
      exact SameCells.blank_cons (hc.1 ▸ ih)
    · have e : trim (x :: xs) = x :: trim xs := if_neg hc
      rw [e]
      exact ih.cons x

/-- Half-tapes with the same cells up to blanks at the far end. -/
theorem sameCells_of_trim {n : Nat} [NeZero n] {l l' : List (Fin n)} (h : trim l = trim l') :
    SameCells l l' :=
  (sameCells_trim l).trans (h ▸ (sameCells_trim l').symm)

/-- With `shapeB`, state `0` of the left automaton is the blank half-tape. -/
theorem trim_of_classL {n : Nat} {A : Mitm} {P : Pot} (hsh : shapeB A P n = true)
    (hkL : 0 < A.kL) (hdL : ∀ a, a < A.kL → ∀ x : Fin n, A.dL a x.val < A.kL) :
    ∀ l : List (Fin n), A.classL l = 0 → trim l = []
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨_, _, hsL, _⟩ := shapeB_spec hsh
    rcases hsL _ (A.classL_lt hkL hdL xs) x with ⟨e1, e2⟩ | ⟨e1, _⟩
    · have ih := trim_of_classL hsh hkL hdL xs e1
      show (if trim xs = [] ∧ x.val = 0 then [] else x :: trim xs) = []
      rw [if_pos ⟨ih, e2⟩]
    · exact absurd h e1

/-- With `shapeB`, state `0` of the right automaton is the blank half-tape. -/
theorem trim_of_classR {n : Nat} {A : Mitm} {P : Pot} (hsh : shapeB A P n = true)
    (hkR : 0 < A.kR) (hdR : ∀ b, b < A.kR → ∀ x : Fin n, A.dR b x.val < A.kR) :
    ∀ r : List (Fin n), A.classR r = 0 → trim r = []
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨_, _, _, hsR⟩ := shapeB_spec hsh
    rcases hsR _ (A.classR_lt hkR hdR xs) x with ⟨e1, e2⟩ | ⟨e1, _⟩
    · have ih := trim_of_classR hsh hkR hdR xs e1
      show (if trim xs = [] ∧ x.val = 0 then [] else x :: trim xs) = []
      rw [if_pos ⟨ih, e2⟩]
    · exact absurd h e1

/-- A left half-tape, cut, is no longer than its weight. -/
theorem length_trim_le_phiL {n : Nat} {A : Mitm} {P : Pot} (hsh : shapeB A P n = true)
    (hkL : 0 < A.kL) (hdL : ∀ a, a < A.kL → ∀ x : Fin n, A.dL a x.val < A.kL) :
    ∀ l : List (Fin n), (trim l).length ≤ phiL A P l
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := length_trim_le_phiL hsh hkL hdL xs
    by_cases hc : trim xs = [] ∧ x.val = 0
    · have e : trim (x :: xs) = [] := if_pos hc
      rw [e]
      exact Nat.zero_le _
    · have e : trim (x :: xs) = x :: trim xs := if_neg hc
      rw [e]
      obtain ⟨_, _, hsL, _⟩ := shapeB_spec hsh
      have hw : 1 ≤ P.wL (A.classL xs) x.val := by
        rcases hsL _ (A.classL_lt hkL hdL xs) x with ⟨e1, e2⟩ | ⟨_, e2⟩
        · exact absurd ⟨trim_of_classL hsh hkL hdL xs e1, e2⟩ hc
        · exact e2
      show (trim xs).length + 1 ≤ P.wL (A.classL xs) x.val + phiL A P xs
      omega

/-- A right half-tape, cut, is no longer than its weight. -/
theorem length_trim_le_phiR {n : Nat} {A : Mitm} {P : Pot} (hsh : shapeB A P n = true)
    (hkR : 0 < A.kR) (hdR : ∀ b, b < A.kR → ∀ x : Fin n, A.dR b x.val < A.kR) :
    ∀ r : List (Fin n), (trim r).length ≤ phiR A P r
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := length_trim_le_phiR hsh hkR hdR xs
    by_cases hc : trim xs = [] ∧ x.val = 0
    · have e : trim (x :: xs) = [] := if_pos hc
      rw [e]
      exact Nat.zero_le _
    · have e : trim (x :: xs) = x :: trim xs := if_neg hc
      rw [e]
      obtain ⟨_, _, _, hsR⟩ := shapeB_spec hsh
      have hw : 1 ≤ P.wR (A.classR xs) x.val := by
        rcases hsR _ (A.classR_lt hkR hdR xs) x with ⟨e1, e2⟩ | ⟨_, e2⟩
        · exact absurd ⟨trim_of_classR hsh hkR hdR xs e1, e2⟩ hc
        · exact e2
      show (trim xs).length + 1 ≤ P.wR (A.classR xs) x.val + phiR A P xs
      omega

/-! ## Counting tapes up to blanks at their ends -/

/-- A list as a number in bijective base `n + 1`. -/
def enc (n : Nat) : List (Fin n) → Nat
  | [] => 0
  | x :: xs => x.val + 1 + (n + 1) * enc n xs

/-- `a + k·b` determines `a < k` and `b`. -/
theorem digit_inj {k a b a' b' : Nat} (ha : a < k) (ha' : a' < k) (h : a + k * b = a' + k * b') :
    a = a' ∧ b = b' := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  have h1 : (a + k * b) % k = (a' + k * b') % k := by rw [h]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt ha'] at h1
  subst h1
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hk (Nat.add_left_cancel h)⟩

theorem enc_inj {n : Nat} : ∀ l l' : List (Fin n), enc n l = enc n l' → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by
    simp only [enc] at h
    omega
  | _ :: _, [], h => by
    simp only [enc] at h
    omega
  | x :: xs, y :: ys, h => by
    simp only [enc] at h
    obtain ⟨e1, e2⟩ := digit_inj (k := n + 1) (by have := x.isLt; omega) (by have := y.isLt; omega) h
    have hx : x = y := Fin.ext (by omega)
    rw [hx, enc_inj xs ys e2]

theorem enc_lt {n : Nat} : ∀ l : List (Fin n), enc n l < (n + 1) ^ l.length
  | [] => Nat.one_pos
  | x :: xs => by
    have ih := enc_lt xs
    have hx := x.isLt
    show x.val + 1 + (n + 1) * enc n xs < (n + 1) ^ (xs.length + 1)
    rw [Nat.pow_succ, Nat.mul_comm ((n + 1) ^ xs.length)]
    have h2 : (n + 1) * (enc n xs + 1) ≤ (n + 1) * (n + 1) ^ xs.length :=
      Nat.mul_le_mul_left _ ih
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega

/-- A running configuration as a number, read up to blanks at the ends of its
    tape, with `B` a bound on the codes of its half-tapes. -/
def code {m n : Nat} (B : Nat) (q : Fin m) (t : Tape n) : Nat :=
  q.val + m * (t.head.val + n * (enc n (trim t.left) + B * enc n (trim t.right)))

/-- How many configurations of value at most `E` there can be. -/
def fuel (m n E : Nat) : Nat :=
  m * (n * ((n + 1) ^ E * (n + 1) ^ E))

theorem code_lt {m n B : Nat} (q : Fin m) (t : Tape n)
    (hl : enc n (trim t.left) < B) (hr : enc n (trim t.right) < B) :
    code B q t < m * (n * (B * B)) := by
  have hq := q.isLt
  have hs := t.head.isLt
  have h1 : enc n (trim t.left) + B * enc n (trim t.right) < B * B := by
    have : B * enc n (trim t.right) + B ≤ B * B := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hr
    omega
  have h2 : t.head.val + n * (enc n (trim t.left) + B * enc n (trim t.right)) < n * (B * B) := by
    have : n * (enc n (trim t.left) + B * enc n (trim t.right)) + n ≤ n * (B * B) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
    omega
  have h3 : m * (t.head.val + n * (enc n (trim t.left) + B * enc n (trim t.right))) + m ≤
      m * (n * (B * B)) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
  show q.val + m * _ < _
  omega

theorem code_inj {m n : Nat} [NeZero n] {B : Nat} {q q' : Fin m} {t t' : Tape n}
    (hl : enc n (trim t.left) < B) (hl' : enc n (trim t'.left) < B)
    (h : code B q t = code B q' t') : q = q' ∧ Tape.Same t t' := by
  obtain ⟨e1, e2⟩ := digit_inj q.isLt q'.isLt h
  obtain ⟨e3, e4⟩ := digit_inj t.head.isLt t'.head.isLt e2
  obtain ⟨e5, e6⟩ := digit_inj hl hl' e4
  exact ⟨Fin.ext e1, Fin.ext e3, sameCells_of_trim (enc_inj _ _ e5),
    sameCells_of_trim (enc_inj _ _ e6)⟩

/-! ## A run that halts does not come back -/

theorem run_succ' {m n : Nat} [NeZero n] (M : TM m n) (i : Nat) (c : Config m n) :
    run M (i + 1) c = step M (run M i c) := by
  rw [run_add]; rfl

/-- A configuration that has halted stays halted. -/
theorem isHalted_mono {m n : Nat} [NeZero n] (M : TM m n) (c : Config m n) {i j : Nat}
    (hij : i ≤ j) (h : (run M i c).isHalted = true) : (run M j c).isHalted = true := by
  have e : j = i + (j - i) := by omega
  rw [e, run_add]
  cases hc : run M i c with
  | halted t => rw [run_halted]; rfl
  | running q t => rw [hc] at h; exact absurd h Bool.false_ne_true

/-- A run that meets two configurations the machine cannot tell apart, the
    later one running, never halts. -/
theorem not_halts_of_repeat {m n : Nat} [NeZero n] (M : TM m n) (c : Config m n)
    {i j : Nat} (hij : i < j) (hj : (run M j c).isHalted = false)
    (hs : Config.Same (run M i c) (run M j c)) : ¬ Halts M c := by
  have hall : ∀ N k, k ≤ N → (run M k c).isHalted = false := by
    intro N
    induction N with
    | zero =>
      intro k hk
      cases hc : (run M k c).isHalted with
      | false => rfl
      | true => rw [isHalted_mono M c (by omega) hc] at hj; exact absurd hj (by decide)
    | succ N ih =>
      intro k hk
      by_cases hkj : k ≤ j
      · cases hc : (run M k c).isHalted with
        | false => rfl
        | true => rw [isHalted_mono M c hkj hc] at hj; exact absurd hj (by decide)
      · have e1 : run M k c = run M (k - j) (run M j c) := by
          rw [← run_add]; congr 1; omega
        have e2 : run M (k - j) (run M i c) = run M (i + (k - j)) c := by
          rw [run_add]
        have hsame := run_same M (k - j) hs
        rw [← e1, e2] at hsame
        rw [← hsame.isHalted]
        exact ih _ (by omega)
  rintro ⟨k, hk⟩
  rw [hall k k (Nat.le_refl _)] at hk
  exact Bool.false_ne_true hk

/-- A configuration that halts still halts after any number of steps. -/
theorem halts_run {m n : Nat} [NeZero n] (M : TM m n) (k : Nat) (c : Config m n)
    (h : Halts M c) : Halts M (run M k c) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, ?_⟩
  rw [← run_add, Nat.add_comm, run_add]
  cases hc : run M j c with
  | halted t => rw [run_halted]; rfl
  | running q t => rw [hc] at hj; exact absurd hj Bool.false_ne_true

/-! ## The decider -/

/-- Run the machine for as many steps as there are configurations of value at
    most the value at the start. -/
def decide {m n : Nat} [NeZero n] (A : Mitm) (P : Pot) (M : TM m n) (q : Fin m) (t : Tape n) :
    Bool :=
  (run M (fuel m n (value A P q t)) (.running q t)).isHalted

/-- **A checked potential decides the machine.** -/
theorem machineDecidedBy {m n : Nat} [NeZero n] {A : Mitm} {P : Pot} {M : TM m n}
    (h : check A P M = true) : MachineDecidedBy M (decide A P M) := by
  intro q t
  have hc := h
  simp only [check, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hA, hsh⟩, _⟩, _⟩ := hc
  have hwf : A.wellFormed n = true := by
    simp only [Mitm.check, Bool.and_eq_true] at hA
    exact hA.1.1
  obtain ⟨hkL, hkR, hdL, hdR, _, _⟩ := A.wellFormed_spec n hwf
  let c : Config m n := .running q t
  let E := value A P q t
  let B := (n + 1) ^ E
  let K := fuel m n E
  constructor
  · intro hd
    exact ⟨K, hd⟩
  · intro hh
    show (run M K c).isHalted = true
    cases hK : (run M K c).isHalted with
    | true => rfl
    | false =>
      exfalso
      -- Every configuration up to `K` runs, is unmarked, and has value at most `E`.
      have hrun : ∀ i, i ≤ K → ∃ q' t', run M i c = .running q' t' ∧
          A.inN q' t' = false ∧ value A P q' t' ≤ E := by
        intro i
        induction i with
        | zero =>
          intro _
          refine ⟨q, t, rfl, ?_, Nat.le_refl _⟩
          cases hin : A.inN q t with
          | false => rfl
          | true => exact absurd hh (A.not_halts_of_check M hA q t hin)
        | succ i ih =>
          intro hi
          obtain ⟨q1, t1, e1, hN1, hv1⟩ := ih (by omega)
          cases e2 : run M (i + 1) c with
          | halted t2 =>
            have : (run M (i + 1) c).isHalted = true := by rw [e2]; rfl
            rw [isHalted_mono M c hi this] at hK
            exact absurd hK (by decide)
          | running q2 t2 =>
            have hs : step M (.running q1 t1) = .running q2 t2 := by
              rw [← e1, ← run_succ', e2]
            have hN2 : A.inN q2 t2 = false := by
              cases hin : A.inN q2 t2 with
              | false => rfl
              | true =>
                have := halts_run M (i + 1) c hh
                rw [e2] at this
                exact absurd this (A.not_halts_of_check M hA q2 t2 hin)
            exact ⟨q2, t2, rfl, hN2, Nat.le_trans (step_le h q1 t1 hN1 q2 t2 hs hN2) hv1⟩
      -- The codes of those configurations are below `K`.
      have hlt : ∀ (q' : Fin m) (t' : Tape n), value A P q' t' ≤ E →
          enc n (trim t'.left) < B ∧ enc n (trim t'.right) < B := by
        intro q' t' hv
        have h1 := length_trim_le_phiL hsh hkL hdL t'.left
        have h2 := length_trim_le_phiR hsh hkR hdR t'.right
        have hv' : phiL A P t'.left + phiR A P t'.right ≤ E := by
          unfold value at hv; omega
        refine ⟨Nat.lt_of_lt_of_le (enc_lt _) (Nat.pow_le_pow_right (by omega) (by omega)),
          Nat.lt_of_lt_of_le (enc_lt _) (Nat.pow_le_pow_right (by omega) (by omega))⟩
      let f : Nat → Nat := fun i =>
        match run M i c with
        | .running q' t' => code B q' t'
        | .halted _ => 0
      have hf : ∀ i, i ≤ K → f i < K := by
        intro i hi
        obtain ⟨q1, t1, e1, _, hv1⟩ := hrun i hi
        obtain ⟨hl, hr⟩ := hlt q1 t1 hv1
        show (match run M i c with
          | .running q' t' => code B q' t'
          | .halted _ => 0) < K
        rw [e1]
        exact code_lt q1 t1 hl hr
      obtain ⟨i, j, hij, hj, hfe⟩ := exists_repeat_nat K f hf
      obtain ⟨q1, t1, e1, _, hv1⟩ := hrun i (by omega)
      obtain ⟨q2, t2, e2, _, hv2⟩ := hrun j hj
      have hcode : code B q1 t1 = code B q2 t2 := by
        have h1 : f i = code B q1 t1 := by
          show (match run M i c with
            | .running q' t' => code B q' t'
            | .halted _ => 0) = _
          rw [e1]
        have h2 : f j = code B q2 t2 := by
          show (match run M j c with
            | .running q' t' => code B q' t'
            | .halted _ => 0) = _
          rw [e2]
        rw [← h1, ← h2, hfe]
      obtain ⟨hq, hsame⟩ := code_inj (hlt q1 t1 hv1).1 (hlt q2 t2 hv2).1 hcode
      have hS : Config.Same (run M i c) (run M j c) := by
        rw [e1, e2]; exact ⟨hq, hsame⟩
      have hjr : (run M j c).isHalted = false := by rw [e2]; rfl
      exact not_halts_of_repeat M c hij hjr hS hh

end Span

end Utmost
