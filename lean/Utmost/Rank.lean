import Utmost.Mitm

/-!
# Ranks: halting or absorption outside a closed regular set

A `Mitm` certifies a closed regular set `N` of configurations that never halt.
That is half of a decision. For the machines this file is for, the set of
configurations that run forever is not regular, so the other half cannot be
"everything outside `N` halts". It is "every run from outside `N` halts or
enters `N`", and the decider is then simulation until one of the two happens.

A rank proves that second half. It is a list of `Level`s. A level is a
two-sided weighted automaton riding on the certificate's own side automata: it
reads the left half-tape into a row vector of naturals and the right half-tape
into a column vector, one matrix per cell, and joins the two through a matrix
chosen by the class of the configuration. The number that comes out is the
level's `Rank.value`. The tuple of values, one per level, falls
lexicographically at every step that starts and ends outside `N`.

`Rank.check` is a finite test of that: for every transition between two
unmarked classes it compares two matrix products entry by entry.
`Rank.reaches_of_check` is its soundness, `Rank.decide` the decider it
justifies, and `machineDecidedBy_of_rank` the decider's correctness.

Like the closed set, a rank is found by untrusted search and only checked
here. Its tables are functions of plain `Nat` indices; `Level.ofPacked` reads
them out of packed naturals, which the kernel shifts and reduces quickly.
-/

namespace Utmost

universe u v

/-- One level of a rank over a `Mitm` with side automata `dL` and `dR`.

    `d` is the dimension. `l0` and `r0` are the vectors of the empty left and
    right half-tapes. `aL a x` is the `d × d` matrix applied when the left
    automaton reads symbol `x` from state `a`, and `aR b x` likewise on the
    right. `w a q s b` is the matrix of the class with left state `a`, machine
    state `q`, head symbol `s` and right state `b`. A matrix is a function of
    its row and then its column; only indices below `d` are ever read. -/
structure Level where
  d : Nat
  l0 : Nat → Nat
  r0 : Nat → Nat
  aL : Nat → Nat → Nat → Nat → Nat
  aR : Nat → Nat → Nat → Nat → Nat
  w : Nat → Nat → Nat → Nat → Nat → Nat → Nat

namespace Level

/-- Field `i` of a natural number read as a row of `bits`-bit fields, lowest
    field first. -/
def field (bits T i : Nat) : Nat :=
  (T >>> (i * bits)) % 2 ^ bits

/-- A level read from packed tables, each one natural number of `bits`-bit
    fields: `l0[i]`, `r0[j]`, `aL[((a·n + x)·d + i)·d + j]`,
    `aR[((b·n + x)·d + i)·d + j]` and
    `w[((((a·m + q)·n + s)·kR + b)·d + i)·d + j]`. This is the shape the rank
    search emits. The count of left states is not needed to index anything; it
    is taken so that a level and its `Mitm.ofTables` open the same way. -/
def ofPacked (m n _kL kR d bits : Nat) (l0 r0 aL aR w : Nat) : Level where
  d := d
  l0 := fun i => field bits l0 i
  r0 := fun j => field bits r0 j
  aL := fun a x i j => field bits aL (((a * n + x) * d + i) * d + j)
  aR := fun b x i j => field bits aR (((b * n + x) * d + i) * d + j)
  w := fun a q s b i j => field bits w (((((a * m + q) * n + s) * kR + b) * d + i) * d + j)

/-- The same packed tables read in two steps: of `aL` and `w` first the row of
    the left state `a`, which is `n·d·d` and `m·n·kR·d·d` fields long, and
    then the field within that row. Where the indices are in range this is the
    level `ofPacked` reads.

    The kernel keeps what it has reduced until the declaration is checked, and
    every field `ofPacked` reads leaves behind the whole table shifted down to
    that field: for a table of `F` fields that is `F` numbers of half its
    length. Here one shifted table is left behind per left state, and the
    fields are cut from rows. For the largest certificates that is the
    difference between tens of gigabytes and tens of megabytes. -/
def ofPackedRows (m n _kL kR d bits : Nat) (l0 r0 aL aR w : Nat) : Level where
  d := d
  l0 := fun i => field bits l0 i
  r0 := fun j => field bits r0 j
  aL := fun a x i j => field bits (field (n * d * d * bits) aL a) ((x * d + i) * d + j)
  aR := fun b x i j => field bits aR (((b * n + x) * d + i) * d + j)
  w := fun a q s b i j =>
    field bits (field (m * n * kR * d * d * bits) w a) ((((q * n + s) * kR + b) * d + i) * d + j)

end Level

namespace Rank

/-! ## Sums, vectors and matrices over `Nat`

A vector is a function `Nat → Nat` and a matrix a function `Nat → Nat → Nat`,
read only below the dimension `d`. -/

/-- `f 0 + … + f (k - 1)`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumTo k f + f k

/-- Entry `j` of the row vector `l` times the matrix `P`. -/
def rowMul (d : Nat) (l : Nat → Nat) (P : Nat → Nat → Nat) (j : Nat) : Nat :=
  sumTo d fun i => l i * P i j

/-- Entry `i` of the matrix `P` times the column vector `r`. -/
def mulCol (d : Nat) (P : Nat → Nat → Nat) (r : Nat → Nat) (i : Nat) : Nat :=
  sumTo d fun j => P i j * r j

/-- Entry `(i, j)` of the matrix product `P · Q`. -/
def mul (d : Nat) (P Q : Nat → Nat → Nat) (i j : Nat) : Nat :=
  sumTo d fun k => P i k * Q k j

/-- The number `l · W · r`. -/
def form (d : Nat) (l : Nat → Nat) (W : Nat → Nat → Nat) (r : Nat → Nat) : Nat :=
  sumTo d fun i => sumTo d fun j => l i * W i j * r j

/-! ## The value of a configuration at a level -/

/-- The row vector of a left half-tape (nearest cell first): `l0` for the
    empty one, and each cell multiplies on the right by the matrix of the
    automaton transition that reads it. -/
def vecL {n : Nat} (A : Mitm) (lv : Level) : List (Fin n) → Nat → Nat
  | [] => lv.l0
  | x :: xs => rowMul lv.d (vecL A lv xs) (lv.aL (A.classL xs) x.val)

/-- The column vector of a right half-tape (nearest cell first): `r0` for the
    empty one, and each cell multiplies on the left by the matrix of the
    automaton transition that reads it. -/
def vecR {n : Nat} (A : Mitm) (lv : Level) : List (Fin n) → Nat → Nat
  | [] => lv.r0
  | x :: xs => mulCol lv.d (lv.aR (A.classR xs) x.val) (vecR A lv xs)

/-- The value of the configuration `(q, t)` at level `lv`: left vector, times
    the matrix of the configuration's class, times right vector. -/
def value {m n : Nat} (A : Mitm) (lv : Level) (q : Fin m) (t : Tape n) : Nat :=
  form lv.d (vecL A lv t.left)
    (lv.w (A.classL t.left) q.val t.head.val (A.classR t.right)) (vecR A lv t.right)

/-! ## The check -/

/-- The shape a level must have. Its dimension is positive; coordinate `0` of
    both base vectors and entry `(0, 0)` of every cell matrix are positive,
    which keeps coordinate `0` of every half-tape's vector positive; and blank
    cells at the far end of the tape change neither base vector, the vector
    form of `dL 0 0 = 0` and `dR 0 0 = 0`. -/
def wellFormed (A : Mitm) (n : Nat) (lv : Level) : Bool :=
  Nat.blt 0 lv.d && Nat.blt 0 (lv.l0 0) && Nat.blt 0 (lv.r0 0)
    && allFin A.kL (fun a => allFin n (fun x => Nat.blt 0 (lv.aL a.val x.val 0 0)))
    && allFin A.kR (fun b => allFin n (fun x => Nat.blt 0 (lv.aR b.val x.val 0 0)))
    && allFin lv.d (fun j => Nat.beq (rowMul lv.d lv.l0 (lv.aL 0 0) j.val) (lv.l0 j.val))
    && allFin lv.d (fun i => Nat.beq (mulCol lv.d (lv.aR 0 0) lv.r0 i.val) (lv.r0 i.val))

/-- `X ≥ Y` entry by entry. -/
def weak (d : Nat) (X Y : Nat → Nat → Nat) : Bool :=
  allFin d fun i => allFin d fun j => Nat.ble (Y i.val j.val) (X i.val j.val)

/-- Whether a list of levels is good on a transition, where at level `lv` the
    source configuration has value `l · X lv · r` and the target has value
    `l · Y lv · r` for the same vectors `l` and `r`. The list is nonempty, its
    first level is weak on the transition (`X lv ≥ Y lv`), and either that
    level is strict on it (`X lv 0 0 > Y lv 0 0`) or the rest of the list is
    good. Then the tuple of values falls lexicographically. -/
def good (X Y : Level → Nat → Nat → Nat) : List Level → Bool
  | [] => false
  | lv :: rest => weak lv.d (X lv) (Y lv) && (Nat.blt (Y lv 0 0) (X lv 0 0) || good X Y rest)

/-- The levels are good on every transition that moves right from an unmarked
    class to an unmarked class. As in `Mitm.checkRight`, the source's right
    half-tape is `x` followed by a half-tape of class `b'`. -/
def checkRight {m n : Nat} (A : Mitm) (levels : List Level) (M : TM m n) : Bool :=
  allFin A.kL fun a => allFin m fun q => allFin n fun s =>
  allFin A.kR fun b' => allFin n fun x =>
    A.nonhalt a.val q.val s.val (A.dR b'.val x.val) ||
      match M.trans q s with
      | .halt => true
      | .step w .R q' =>
        A.nonhalt (A.dL a.val w.val) q'.val x.val b'.val ||
          good
            (fun lv => mul lv.d (lv.w a.val q.val s.val (A.dR b'.val x.val)) (lv.aR b'.val x.val))
            (fun lv => mul lv.d (lv.aL a.val w.val) (lv.w (A.dL a.val w.val) q'.val x.val b'.val))
            levels
      | .step _ .L _ => true

/-- The mirror image of `checkRight` for transitions that move left. -/
def checkLeft {m n : Nat} (A : Mitm) (levels : List Level) (M : TM m n) : Bool :=
  allFin A.kL fun a' => allFin n fun x => allFin m fun q => allFin n fun s =>
  allFin A.kR fun b =>
    A.nonhalt (A.dL a'.val x.val) q.val s.val b.val ||
      match M.trans q s with
      | .halt => true
      | .step w .L q' =>
        A.nonhalt a'.val q'.val x.val (A.dR b.val w.val) ||
          good
            (fun lv => mul lv.d (lv.aL a'.val x.val) (lv.w (A.dL a'.val x.val) q.val s.val b.val))
            (fun lv => mul lv.d (lv.w a'.val q'.val x.val (A.dR b.val w.val)) (lv.aR b.val w.val))
            levels
      | .step _ .R _ => true

/-- Every level has the right shape, and the tuple of values falls at every
    step of `M` between unmarked classes of `A`. -/
def check {m n : Nat} (A : Mitm) (levels : List Level) (M : TM m n) : Bool :=
  levels.all (wellFormed A n) && checkRight A levels M && checkLeft A levels M

/-! ## Algebra of sums -/

private theorem sumTo_congr {d : Nat} {f g : Nat → Nat} (h : ∀ i, i < d → f i = g i) :
    sumTo d f = sumTo d g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show sumTo d f + f d = sumTo d g + g d
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h d (Nat.lt_succ_self d)]

private theorem sumTo_le {d : Nat} {f g : Nat → Nat} (h : ∀ i, i < d → f i ≤ g i) :
    sumTo d f ≤ sumTo d g := by
  induction d with
  | zero => exact Nat.le_refl 0
  | succ d ih =>
    exact Nat.add_le_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h d (Nat.lt_succ_self d))

private theorem le_sumTo {d : Nat} (f : Nat → Nat) {i : Nat} (hi : i < d) : f i ≤ sumTo d f := by
  induction d with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ d ih =>
    show f i ≤ sumTo d f + f d
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hlt => exact Nat.le_trans (ih hlt) (Nat.le_add_right _ _)
    | inr heq => rw [heq]; exact Nat.le_add_left _ _

private theorem sumTo_lt {d : Nat} {f g : Nat → Nat} (h : ∀ i, i < d → f i ≤ g i)
    {i : Nat} (hi : i < d) (hlt : f i < g i) : sumTo d f < sumTo d g := by
  induction d with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ d ih =>
    show sumTo d f + f d < sumTo d g + g d
    have hle : ∀ j, j < d → f j ≤ g j := fun j hj => h j (Nat.lt_succ_of_lt hj)
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hid => exact Nat.add_lt_add_of_lt_of_le (ih hle hid) (h d (Nat.lt_succ_self d))
    | inr hid => subst hid; exact Nat.add_lt_add_of_le_of_lt (sumTo_le hle) hlt

private theorem sumTo_add (d : Nat) (f g : Nat → Nat) :
    sumTo d (fun i => f i + g i) = sumTo d f + sumTo d g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show sumTo d (fun i => f i + g i) + (f d + g d) = sumTo d f + f d + (sumTo d g + g d)
    rw [ih, Nat.add_add_add_comm]

private theorem sumTo_mul (d : Nat) (f : Nat → Nat) (c : Nat) :
    sumTo d f * c = sumTo d fun i => f i * c := by
  induction d with
  | zero => exact Nat.zero_mul c
  | succ d ih =>
    show (sumTo d f + f d) * c = sumTo d (fun i => f i * c) + f d * c
    rw [Nat.add_mul, ih]

private theorem mul_sumTo (d : Nat) (c : Nat) (f : Nat → Nat) :
    c * sumTo d f = sumTo d fun i => c * f i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show c * (sumTo d f + f d) = sumTo d (fun i => c * f i) + c * f d
    rw [Nat.mul_add, ih]

private theorem sumTo_comm (d e : Nat) (f : Nat → Nat → Nat) :
    (sumTo d fun i => sumTo e fun j => f i j) = sumTo e fun j => sumTo d fun i => f i j := by
  induction d with
  | zero =>
    show 0 = sumTo e fun _ => 0
    induction e with
    | zero => rfl
    | succ e ih => exact ih
  | succ d ih =>
    show (sumTo d fun i => sumTo e fun j => f i j) + (sumTo e fun j => f d j) =
      sumTo e fun j => (sumTo d fun i => f i j) + f d j
    rw [sumTo_add, ih]

/-! ## Algebra of `form` -/

/-- `l · W · (R · r) = l · (W · R) · r`. -/
private theorem form_mulCol (d : Nat) (l : Nat → Nat) (W R : Nat → Nat → Nat) (r : Nat → Nat) :
    form d l W (mulCol d R r) = form d l (mul d W R) r := by
  refine sumTo_congr fun i _ => ?_
  show (sumTo d fun j => l i * W i j * sumTo d fun k => R j k * r k) =
    sumTo d fun k => l i * (sumTo d fun j => W i j * R j k) * r k
  simp only [mul_sumTo, sumTo_mul, Nat.mul_assoc]
  exact sumTo_comm d d fun j k => l i * (W i j * (R j k * r k))

/-- `(l · L) · W · r = l · (L · W) · r`. -/
private theorem form_rowMul (d : Nat) (l : Nat → Nat) (L W : Nat → Nat → Nat) (r : Nat → Nat) :
    form d (rowMul d l L) W r = form d l (mul d L W) r := by
  show (sumTo d fun j => sumTo d fun k => (sumTo d fun i => l i * L i j) * W j k * r k) =
    sumTo d fun i => sumTo d fun k => l i * (sumTo d fun j => L i j * W j k) * r k
  simp only [mul_sumTo, sumTo_mul, Nat.mul_assoc]
  calc (sumTo d fun j => sumTo d fun k => sumTo d fun i => l i * (L i j * (W j k * r k)))
      = sumTo d fun j => sumTo d fun i => sumTo d fun k => l i * (L i j * (W j k * r k)) :=
        sumTo_congr fun j _ => sumTo_comm d d fun k i => l i * (L i j * (W j k * r k))
    _ = sumTo d fun i => sumTo d fun j => sumTo d fun k => l i * (L i j * (W j k * r k)) :=
        sumTo_comm d d fun j i => sumTo d fun k => l i * (L i j * (W j k * r k))
    _ = sumTo d fun i => sumTo d fun k => sumTo d fun j => l i * (L i j * (W j k * r k)) :=
        sumTo_congr fun i _ => sumTo_comm d d fun j k => l i * (L i j * (W j k * r k))

private theorem form_congr {d : Nat} {l l' : Nat → Nat} (W : Nat → Nat → Nat) {r r' : Nat → Nat}
    (hl : ∀ i, i < d → l i = l' i) (hr : ∀ j, j < d → r j = r' j) :
    form d l W r = form d l' W r' :=
  sumTo_congr fun i hi => sumTo_congr fun j hj => by rw [hl i hi, hr j hj]

/-- `l · Y · r ≤ l · X · r` when `Y ≤ X` entry by entry. -/
private theorem form_le (d : Nat) (l : Nat → Nat) {X Y : Nat → Nat → Nat} (r : Nat → Nat)
    (h : ∀ i, i < d → ∀ j, j < d → Y i j ≤ X i j) : form d l Y r ≤ form d l X r :=
  sumTo_le fun i hi => sumTo_le fun j hj =>
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (h i hi j hj))

/-- `l · Y · r < l · X · r` when moreover `Y 0 0 < X 0 0` and coordinate `0` of
    both vectors is positive. -/
private theorem form_lt (d : Nat) (l : Nat → Nat) {X Y : Nat → Nat → Nat} (r : Nat → Nat)
    (h : ∀ i, i < d → ∀ j, j < d → Y i j ≤ X i j)
    (hd : 0 < d) (hl : 0 < l 0) (hr : 0 < r 0) (h0 : Y 0 0 < X 0 0) :
    form d l Y r < form d l X r :=
  sumTo_lt
    (fun i hi => sumTo_le fun j hj => Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (h i hi j hj)))
    hd
    (sumTo_lt (fun j hj => Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (h 0 hd j hj))) hd
      (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h0 hl) hr))

/-! ## What the checks say -/

/-- What `wellFormed` says, as propositions. -/
private theorem wellFormed_spec (A : Mitm) (n : Nat) (lv : Level)
    (h : wellFormed A n lv = true) :
    0 < lv.d ∧ 0 < lv.l0 0 ∧ 0 < lv.r0 0 ∧
      (∀ a, a < A.kL → ∀ x : Fin n, 0 < lv.aL a x.val 0 0) ∧
      (∀ b, b < A.kR → ∀ x : Fin n, 0 < lv.aR b x.val 0 0) ∧
      (∀ j, j < lv.d → rowMul lv.d lv.l0 (lv.aL 0 0) j = lv.l0 j) ∧
      (∀ i, i < lv.d → mulCol lv.d (lv.aR 0 0) lv.r0 i = lv.r0 i) := by
  simp only [wellFormed, Bool.and_eq_true, allFin_eq_true_iff, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, fun a ha x => h4 ⟨a, ha⟩ x, fun b hb x => h5 ⟨b, hb⟩ x,
    fun j hj => Nat.eq_of_beq_eq_true (h6 ⟨j, hj⟩),
    fun i hi => Nat.eq_of_beq_eq_true (h7 ⟨i, hi⟩)⟩

/-- What `weak` says, as a proposition. -/
private theorem weak_spec {d : Nat} {X Y : Nat → Nat → Nat} (h : weak d X Y = true) :
    ∀ i, i < d → ∀ j, j < d → Y i j ≤ X i j := by
  simp only [weak, allFin_eq_true_iff] at h
  exact fun i hi j hj => Nat.le_of_ble_eq_true (h ⟨i, hi⟩ ⟨j, hj⟩)

/-- What `checkRight` says about one transition between unmarked classes. -/
private theorem checkRight_spec {m n : Nat} (A : Mitm) (levels : List Level) (M : TM m n)
    (h : checkRight A levels M = true)
    (a : Nat) (ha : a < A.kL) (q : Fin m) (s : Fin n) (b' : Nat) (hb : b' < A.kR) (x : Fin n)
    (hsrc : A.nonhalt a q.val s.val (A.dR b' x.val) = false)
    (w : Fin n) (q' : Fin m) (htr : M.trans q s = .step w .R q')
    (htgt : A.nonhalt (A.dL a w.val) q'.val x.val b' = false) :
    good
      (fun lv => mul lv.d (lv.w a q.val s.val (A.dR b' x.val)) (lv.aR b' x.val))
      (fun lv => mul lv.d (lv.aL a w.val) (lv.w (A.dL a w.val) q'.val x.val b'))
      levels = true := by
  simp only [checkRight, allFin_eq_true_iff] at h
  have hc := h ⟨a, ha⟩ q s ⟨b', hb⟩ x
  simp only [hsrc, htr, htgt, Bool.false_or] at hc
  exact hc

/-- What `checkLeft` says about one transition between unmarked classes. -/
private theorem checkLeft_spec {m n : Nat} (A : Mitm) (levels : List Level) (M : TM m n)
    (h : checkLeft A levels M = true)
    (a' : Nat) (ha : a' < A.kL) (x : Fin n) (q : Fin m) (s : Fin n) (b : Nat) (hb : b < A.kR)
    (hsrc : A.nonhalt (A.dL a' x.val) q.val s.val b = false)
    (w : Fin n) (q' : Fin m) (htr : M.trans q s = .step w .L q')
    (htgt : A.nonhalt a' q'.val x.val (A.dR b w.val) = false) :
    good
      (fun lv => mul lv.d (lv.aL a' x.val) (lv.w (A.dL a' x.val) q.val s.val b))
      (fun lv => mul lv.d (lv.w a' q'.val x.val (A.dR b w.val)) (lv.aR b w.val))
      levels = true := by
  simp only [checkLeft, allFin_eq_true_iff] at h
  have hc := h ⟨a', ha⟩ x q s ⟨b, hb⟩
  simp only [hsrc, htr, htgt, Bool.false_or] at hc
  exact hc

/-! ## The lexicographic order on tuples of values -/

/-- The tuple `(μ b c')` for `b` in `bs` is lexicographically below `(μ b c)`:
    its first entry is no larger, and either it is smaller or the rest of the
    tuple is below. The empty tuple is below nothing. -/
def LexFalls {α : Type u} {β : Type v} (μ : β → α → Nat) : List β → α → α → Prop
  | [], _, _ => False
  | b :: bs, c', c => μ b c' ≤ μ b c ∧ (μ b c' < μ b c ∨ LexFalls μ bs c' c)

/-- Tuples of naturals of one fixed length have no infinite lexicographic
    descent. -/
theorem lexFalls_wf {α : Type u} {β : Type v} (μ : β → α → Nat) (bs : List β) :
    WellFounded (LexFalls μ bs) := by
  induction bs with
  | nil => exact ⟨fun c => ⟨c, fun _ h => h.elim⟩⟩
  | cons b bs ih =>
    have key : ∀ (v : Nat) (c : α), μ b c = v → Acc (LexFalls μ (b :: bs)) c := by
      intro v
      induction v using Nat.strongRecOn with
      | _ v ihv =>
        intro c
        refine ih.induction (C := fun c => μ b c = v → Acc (LexFalls μ (b :: bs)) c) c ?_
        intro c ihc hv
        refine ⟨c, fun c' h => ?_⟩
        obtain ⟨hle, hor⟩ := h
        cases Nat.lt_or_eq_of_le hle with
        | inl hlt => exact ihv (μ b c') (hv ▸ hlt) c' rfl
        | inr heq =>
          cases hor with
          | inl hlt => exact absurd heq (Nat.ne_of_lt hlt)
          | inr hfall => exact ihc c' hfall (heq.trans hv)
    exact ⟨fun c => key (μ b c) c rfl⟩

/-- A good list of well-formed levels makes the tuple of values fall, given
    that at each level the two values are `l · X · r` and `l · Y · r` for
    vectors with positive coordinate `0`. -/
private theorem falls_of_good {α : Type u} (A : Mitm) (n : Nat) (μ : Level → α → Nat) (c' c : α)
    (X Y : Level → Nat → Nat → Nat)
    (hval : ∀ lv, wellFormed A n lv = true → ∃ l r : Nat → Nat, 0 < l 0 ∧ 0 < r 0 ∧
      μ lv c = form lv.d l (X lv) r ∧ μ lv c' = form lv.d l (Y lv) r) :
    ∀ levels : List Level, levels.all (wellFormed A n) = true → good X Y levels = true →
      LexFalls μ levels c' c := by
  intro levels
  induction levels with
  | nil => intro _ h; exact absurd h Bool.false_ne_true
  | cons lv rest ih =>
    intro hshape hgood
    simp only [List.all_cons, Bool.and_eq_true] at hshape
    simp only [good, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hgood
    obtain ⟨hweak, hor⟩ := hgood
    obtain ⟨hd, _⟩ := wellFormed_spec A n lv hshape.1
    obtain ⟨l, r, hl, hr, hc, hc'⟩ := hval lv hshape.1
    have hle := weak_spec hweak
    show μ lv c' ≤ μ lv c ∧ (μ lv c' < μ lv c ∨ LexFalls μ rest c' c)
    rw [hc, hc']
    refine ⟨form_le lv.d l r hle, ?_⟩
    cases hor with
    | inl hstrict => exact Or.inl (form_lt lv.d l r hle hd hl hr hstrict)
    | inr hrest => exact Or.inr (ih hshape.2 hrest)

/-! ## One step outside the marked set -/

/-- Coordinate `0` of the vector of every left half-tape is positive. -/
private theorem vecL_pos {n : Nat} (A : Mitm) (lv : Level) (hd : 0 < lv.d) (h0 : 0 < lv.l0 0)
    (hk : 0 < A.kL) (hdL : ∀ a, a < A.kL → ∀ x : Fin n, A.dL a x.val < A.kL)
    (ha : ∀ a, a < A.kL → ∀ x : Fin n, 0 < lv.aL a x.val 0 0) (l : List (Fin n)) :
    0 < vecL A lv l 0 := by
  induction l with
  | nil => exact h0
  | cons x xs ih =>
    exact Nat.lt_of_lt_of_le (Nat.mul_pos ih (ha _ (A.classL_lt hk hdL xs) x))
      (le_sumTo (fun i => vecL A lv xs i * lv.aL (A.classL xs) x.val i 0) hd)

/-- Coordinate `0` of the vector of every right half-tape is positive. -/
private theorem vecR_pos {n : Nat} (A : Mitm) (lv : Level) (hd : 0 < lv.d) (h0 : 0 < lv.r0 0)
    (hk : 0 < A.kR) (hdR : ∀ b, b < A.kR → ∀ x : Fin n, A.dR b x.val < A.kR)
    (ha : ∀ b, b < A.kR → ∀ x : Fin n, 0 < lv.aR b x.val 0 0) (r : List (Fin n)) :
    0 < vecR A lv r 0 := by
  induction r with
  | nil => exact h0
  | cons x xs ih =>
    exact Nat.lt_of_lt_of_le (Nat.mul_pos (ha _ (A.classR_lt hk hdR xs) x) ih)
      (le_sumTo (fun j => lv.aR (A.classR xs) x.val 0 j * vecR A lv xs j) hd)

/-- Every left half-tape is a cell `x` on top of a half-tape `ls`, as far as
    its class, its vector at every well-formed level and a move onto it can
    tell. -/
private theorem left_decomp {n : Nat} [NeZero n] (A : Mitm) (h0 : A.dL 0 0 = 0)
    (l : List (Fin n)) :
    ∃ (x : Fin n) (ls : List (Fin n)),
      A.classL l = A.dL (A.classL ls) x.val ∧
        (∀ lv : Level, wellFormed A n lv = true → ∀ j, j < lv.d →
          vecL A lv l j = rowMul lv.d (vecL A lv ls) (lv.aL (A.classL ls) x.val) j) ∧
        ∀ (s : Fin n) (r : List (Fin n)),
          Tape.moveLeft { left := l, head := s, right := r } =
            { left := ls, head := x, right := s :: r } := by
  cases l with
  | nil =>
    refine ⟨blank n, [], h0.symm, ?_, fun _ _ => rfl⟩
    intro lv hlv j hj
    obtain ⟨_, _, _, _, _, hl, _⟩ := wellFormed_spec A n lv hlv
    exact (hl j hj).symm
  | cons x ls => exact ⟨x, ls, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

/-- Every right half-tape is a cell `x` on top of a half-tape `rs`, as far as
    its class, its vector at every well-formed level and a move onto it can
    tell. -/
private theorem right_decomp {n : Nat} [NeZero n] (A : Mitm) (h0 : A.dR 0 0 = 0)
    (r : List (Fin n)) :
    ∃ (x : Fin n) (rs : List (Fin n)),
      A.classR r = A.dR (A.classR rs) x.val ∧
        (∀ lv : Level, wellFormed A n lv = true → ∀ i, i < lv.d →
          vecR A lv r i = mulCol lv.d (lv.aR (A.classR rs) x.val) (vecR A lv rs) i) ∧
        ∀ (l : List (Fin n)) (s : Fin n),
          Tape.moveRight { left := l, head := s, right := r } =
            { left := s :: l, head := x, right := rs } := by
  cases r with
  | nil =>
    refine ⟨blank n, [], h0.symm, ?_, fun _ _ => rfl⟩
    intro lv hlv i hi
    obtain ⟨_, _, _, _, _, _, hr⟩ := wellFormed_spec A n lv hlv
    exact (hr i hi).symm
  | cons x rs => exact ⟨x, rs, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

/-- Where the decider stops: a halted configuration, or a running one in a
    marked class. -/
def settled {m n : Nat} (A : Mitm) : Config m n → Bool
  | .halted _ => true
  | .running q t => A.inN q t

/-- The value of a configuration at a level. Halted configurations are never
    compared and get `0`. -/
def configValue {m n : Nat} (A : Mitm) (lv : Level) : Config m n → Nat
  | .halted _ => 0
  | .running q t => value A lv q t

/-- One step from a running configuration in an unmarked class either settles
    or lowers the tuple of values. Of the marked set this uses only which
    classes it holds, not that it is closed, so it serves any set of classes
    exempted from the rank (`Utmost/Exempt.lean`). -/
theorem step_falls {m n : Nat} [NeZero n] (A : Mitm) (levels : List Level) (M : TM m n)
    (hA : A.wellFormed n = true) (hR : check A levels M = true)
    (q : Fin m) (t : Tape n) (hN : A.inN q t = false) :
    settled A (step M (.running q t)) = true ∨
      LexFalls (configValue A) levels (step M (.running q t)) (.running q t) := by
  obtain ⟨hkL, hkR, hdL, hdR, hL0, hR0⟩ := A.wellFormed_spec n hA
  simp only [check, Bool.and_eq_true] at hR
  obtain ⟨⟨hshape, hRight⟩, hLeft⟩ := hR
  cases htr : M.trans q t.head with
  | halt =>
    refine Or.inl ?_
    simp only [step, htr]
    rfl
  | step w d q' =>
    cases d with
    | R =>
      obtain ⟨x, rs, hcr, hvr, hmr⟩ := right_decomp A hR0 t.right
      have hstep : step M (.running q t) =
          .running q' { left := w :: t.left, head := x, right := rs } := by
        simp only [step, htr, Tape.move]
        rw [hmr]
      rw [hstep]
      cases htgt : A.nonhalt (A.dL (A.classL t.left) w.val) q'.val x.val (A.classR rs) with
      | true => exact Or.inl htgt
      | false =>
        refine Or.inr ?_
        have hsrc : A.nonhalt (A.classL t.left) q.val t.head.val
            (A.dR (A.classR rs) x.val) = false := by
          rw [← hcr]
          exact hN
        refine falls_of_good A n (configValue A) _ _ _ _ ?_ levels hshape
          (checkRight_spec A levels M hRight _ (A.classL_lt hkL hdL _) q t.head _
            (A.classR_lt hkR hdR _) x hsrc w q' htr htgt)
        intro lv hlv
        obtain ⟨hd, hl0, hr0, haL, haR, _, _⟩ := wellFormed_spec A n lv hlv
        refine ⟨vecL A lv t.left, vecR A lv rs, vecL_pos A lv hd hl0 hkL hdL haL _,
          vecR_pos A lv hd hr0 hkR hdR haR _, ?_, ?_⟩
        · show form lv.d (vecL A lv t.left)
              (lv.w (A.classL t.left) q.val t.head.val (A.classR t.right)) (vecR A lv t.right) = _
          rw [hcr, form_congr _ (fun _ _ => rfl) (hvr lv hlv)]
          exact form_mulCol _ _ _ _ _
        · exact form_rowMul _ _ _ _ _
    | L =>
      obtain ⟨x, ls, hcl, hvl, hml⟩ := left_decomp A hL0 t.left
      have hstep : step M (.running q t) =
          .running q' { left := ls, head := x, right := w :: t.right } := by
        simp only [step, htr, Tape.move]
        rw [hml]
      rw [hstep]
      cases htgt : A.nonhalt (A.classL ls) q'.val x.val (A.dR (A.classR t.right) w.val) with
      | true => exact Or.inl htgt
      | false =>
        refine Or.inr ?_
        have hsrc : A.nonhalt (A.dL (A.classL ls) x.val) q.val t.head.val
            (A.classR t.right) = false := by
          rw [← hcl]
          exact hN
        refine falls_of_good A n (configValue A) _ _ _ _ ?_ levels hshape
          (checkLeft_spec A levels M hLeft _ (A.classL_lt hkL hdL _) x q t.head _
            (A.classR_lt hkR hdR _) hsrc w q' htr htgt)
        intro lv hlv
        obtain ⟨hd, hl0, hr0, haL, haR, _, _⟩ := wellFormed_spec A n lv hlv
        refine ⟨vecL A lv ls, vecR A lv t.right, vecL_pos A lv hd hl0 hkL hdL haL _,
          vecR_pos A lv hd hr0 hkR hdR haR _, ?_, ?_⟩
        · show form lv.d (vecL A lv t.left)
              (lv.w (A.classL t.left) q.val t.head.val (A.classR t.right)) (vecR A lv t.right) = _
          rw [hcl, form_congr _ (hvl lv hlv) (fun _ _ => rfl)]
          exact form_rowMul _ _ _ _ _
        · exact form_mulCol _ _ _ _ _

/-! ## Reaching the stopping set, and simulating until then -/

/-- `M` run from `c` reaches a configuration at which `stop` holds. -/
def Reaches {m n : Nat} [NeZero n] (M : TM m n) (stop : Config m n → Bool)
    (c : Config m n) : Prop :=
  ∃ k, stop (run M k c) = true

/-- Soundness of `check`: from every configuration, the machine reaches in
    finitely many steps a halted configuration or a running one in a marked
    class. -/
theorem reaches_of_check {m n : Nat} [NeZero n] {A : Mitm} {levels : List Level} {M : TM m n}
    (hA : A.check M = true) (hR : check A levels M = true) (c : Config m n) :
    Reaches M (settled A) c := by
  refine (lexFalls_wf (configValue A) levels).induction
    (C := fun c : Config m n => Reaches M (settled A) c) c ?_
  have hwf : A.wellFormed n = true := by
    simp only [Mitm.check, Bool.and_eq_true] at hA
    exact hA.1.1
  intro c ih
  cases hs : settled A c with
  | true => exact ⟨0, hs⟩
  | false =>
    cases c with
    | halted t => exact Bool.noConfusion hs
    | running q t =>
      cases step_falls A levels M hwf hR q t hs with
      | inl hnext => exact ⟨1, hnext⟩
      | inr hfall =>
        obtain ⟨k, hk⟩ := ih _ hfall
        exact ⟨k + 1, hk⟩

/-- A configuration that reaches `stop` without being there yet has a
    successor that reaches it. -/
private theorem reaches_step {m n : Nat} [NeZero n] (M : TM m n) (stop : Config m n → Bool)
    (c : Config m n) (hs : stop c = false) (h : Reaches M stop c) :
    Reaches M stop (step M c) := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero =>
    rw [show run M 0 c = c from rfl, hs] at hk
    exact absurd hk Bool.false_ne_true
  | succ k => exact ⟨k, hk⟩

/-- One step of simulation, as a relation on the configurations that reach
    `stop`: `x` is the successor of `y`, and `y` is not at `stop` yet. -/
private def StepToward {m n : Nat} [NeZero n] (M : TM m n) (stop : Config m n → Bool)
    (x y : { c : Config m n // Reaches M stop c }) : Prop :=
  stop y.val = false ∧ x.val = step M y.val

/-- Simulation toward `stop` cannot go on forever from a configuration that
    reaches it: the number of steps still to go falls. -/
private theorem stepToward_wf {m n : Nat} [NeZero n] (M : TM m n) (stop : Config m n → Bool) :
    WellFounded (StepToward M stop) := by
  have key : ∀ (k : Nat) (x : { c : Config m n // Reaches M stop c }),
      stop (run M k x.val) = true → Acc (StepToward M stop) x := by
    intro k
    induction k with
    | zero =>
      intro x hk
      refine ⟨x, fun y hy => ?_⟩
      rw [show run M 0 x.val = x.val from rfl, hy.1] at hk
      exact absurd hk Bool.false_ne_true
    | succ k ih =>
      intro x hk
      refine ⟨x, fun y hy => ih y ?_⟩
      rw [hy.2]
      exact hk
  exact ⟨fun x => x.property.elim fun k hk => key k x hk⟩

private instance {m n : Nat} [NeZero n] (M : TM m n) (stop : Config m n → Bool) :
    WellFoundedRelation { c : Config m n // Reaches M stop c } :=
  ⟨StepToward M stop, stepToward_wf M stop⟩

/-- Simulate `M` from `c` until `stop` holds, and return the configuration
    where it does. The proof that `c` reaches `stop` is what makes this total;
    it is not consulted while running. -/
def runUntil {m n : Nat} [NeZero n] (M : TM m n) (stop : Config m n → Bool)
    (c : Config m n) (h : Reaches M stop c) : Config m n :=
  match hs : stop c with
  | true => c
  | false => runUntil M stop (step M c) (reaches_step M stop c hs h)
termination_by (⟨c, h⟩ : { c : Config m n // Reaches M stop c })
decreasing_by exact ⟨hs, rfl⟩

/-- `runUntil` returns a configuration on the run from `c` at which `stop`
    holds. -/
theorem runUntil_spec {m n : Nat} [NeZero n] (M : TM m n) (stop : Config m n → Bool)
    (c : Config m n) (h : Reaches M stop c) :
    stop (runUntil M stop c h) = true ∧ ∃ k, runUntil M stop c h = run M k c := by
  have key : ∀ (k : Nat) (c : Config m n) (h : Reaches M stop c), stop (run M k c) = true →
      stop (runUntil M stop c h) = true ∧ ∃ j, runUntil M stop c h = run M j c := by
    intro k
    induction k with
    | zero =>
      intro c h hk
      rw [runUntil]
      split
      · exact ⟨hk, 0, rfl⟩
      · next hs =>
        rw [show run M 0 c = c from rfl, hs] at hk
        exact absurd hk Bool.false_ne_true
    | succ k ih =>
      intro c h hk
      rw [runUntil]
      split
      · next hs => exact ⟨hs, 0, rfl⟩
      · obtain ⟨hstop, j, hj⟩ := ih (step M c) (reaches_step M stop c ‹_› h) hk
        exact ⟨hstop, j + 1, hj⟩
  obtain ⟨k, hk⟩ := h
  exact key k c ⟨k, hk⟩ hk

/-! ## The check in pieces

`checkRight` and `checkLeft` are conjunctions over the classes, like the
checks of the classification, and are cut into pieces the same way
(`Pieces` in `Utmost/Mitm.lean`): a piece is a range of pairs of a left state
`a` and a right state `b`, the pair numbered `a * A.kR + b`. -/

/-- `wellFormed` with the states counted up from `0`. -/
def shapeB (A : Mitm) (n : Nat) (lv : Level) : Bool :=
  Nat.blt 0 lv.d && Nat.blt 0 (lv.l0 0) && Nat.blt 0 (lv.r0 0)
    && allFrom (fun a => allFin n (fun x => Nat.blt 0 (lv.aL a x.val 0 0))) 0 A.kL
    && allFrom (fun b => allFin n (fun x => Nat.blt 0 (lv.aR b x.val 0 0))) 0 A.kR
    && allFin lv.d (fun j => Nat.beq (rowMul lv.d lv.l0 (lv.aL 0 0) j.val) (lv.l0 j.val))
    && allFin lv.d (fun i => Nat.beq (mulCol lv.d (lv.aR 0 0) lv.r0 i.val) (lv.r0 i.val))

theorem wellFormed_of_shapeB {A : Mitm} {n : Nat} {lv : Level} (h : shapeB A n lv = true) :
    wellFormed A n lv = true := by
  simp only [shapeB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  simp only [wellFormed, Bool.and_eq_true, allFin_eq_true_iff]
  exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, fun a x => allFin_eq_true_iff.mp (allFrom_zero h4 a.val a.isLt) x⟩,
    fun b x => allFin_eq_true_iff.mp (allFrom_zero h5 b.val b.isLt) x⟩,
    allFin_eq_true_iff.mp h6⟩, allFin_eq_true_iff.mp h7⟩

theorem all_wellFormed_of_shapeB {A : Mitm} {n : Nat} :
    ∀ {levels : List Level}, levels.all (shapeB A n) = true →
      levels.all (wellFormed A n) = true
  | [], _ => rfl
  | lv :: rest, h => by
    have h' : (shapeB A n lv && rest.all (shapeB A n)) = true := h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h'
    show (wellFormed A n lv && rest.all (wellFormed A n)) = true
    rw [wellFormed_of_shapeB h1, all_wellFormed_of_shapeB h2]
    rfl

/-- The part of `checkRight` for the left state `a` and the right state `b'`. -/
def rightAt {m n : Nat} (A : Mitm) (levels : List Level) (M : TM m n) (a b' : Nat) : Bool :=
  allFin m fun q => allFin n fun s => allFin n fun x =>
    A.nonhalt a q.val s.val (A.dR b' x.val) ||
      match M.trans q s with
      | .halt => true
      | .step w .R q' =>
        A.nonhalt (A.dL a w.val) q'.val x.val b' ||
          good
            (fun lv => mul lv.d (lv.w a q.val s.val (A.dR b' x.val)) (lv.aR b' x.val))
            (fun lv => mul lv.d (lv.aL a w.val) (lv.w (A.dL a w.val) q'.val x.val b'))
            levels
      | .step _ .L _ => true

/-- The part of `checkLeft` for the left state `a'` and the right state `b`. -/
def leftAt {m n : Nat} (A : Mitm) (levels : List Level) (M : TM m n) (a' b : Nat) : Bool :=
  allFin n fun x => allFin m fun q => allFin n fun s =>
    A.nonhalt (A.dL a' x.val) q.val s.val b ||
      match M.trans q s with
      | .halt => true
      | .step w .L q' =>
        A.nonhalt a' q'.val x.val (A.dR b w.val) ||
          good
            (fun lv => mul lv.d (lv.aL a' x.val) (lv.w (A.dL a' x.val) q.val s.val b))
            (fun lv => mul lv.d (lv.w a' q'.val x.val (A.dR b w.val)) (lv.aR b w.val))
            levels
      | .step _ .R _ => true

/-- `rightAt` at the pair numbered `i`. -/
def rightCell {m n : Nat} (A : Mitm) (levels : List Level) (M : TM m n) (i : Nat) : Bool :=
  rightAt A levels M (i / A.kR) (i % A.kR)

/-- `leftAt` at the pair numbered `i`. -/
def leftCell {m n : Nat} (A : Mitm) (levels : List Level) (M : TM m n) (i : Nat) : Bool :=
  leftAt A levels M (i / A.kR) (i % A.kR)

/-- One piece of `checkRight`: the pairs numbered `lo` up to `hi - 1`. -/
def rightOn {m n : Nat} (A : Mitm) (levels : List Level) (M : TM m n) (lo hi : Nat) : Bool :=
  allFrom (rightCell A levels M) lo (hi - lo)

/-- One piece of `checkLeft`: the pairs numbered `lo` up to `hi - 1`. -/
def leftOn {m n : Nat} (A : Mitm) (levels : List Level) (M : TM m n) (lo hi : Nat) : Bool :=
  allFrom (leftCell A levels M) lo (hi - lo)

/-- **The check from its pieces.** The levels have the right shape, and
    pieces of `checkRight` and of `checkLeft` (`rightOn`, `leftOn`) cover
    every pair of a left state and a right state. -/
theorem check_of_pieces {m n : Nat} {A : Mitm} {levels : List Level} {M : TM m n}
    (hwf : levels.all (shapeB A n) = true)
    (cutsR cutsL : List Nat)
    (hR : Pieces (rightOn A levels M) 0 cutsR) (hRend : A.kL * A.kR ≤ endOf 0 cutsR)
    (hL : Pieces (leftOn A levels M) 0 cutsL) (hLend : A.kL * A.kR ≤ endOf 0 cutsL) :
    check A levels M = true := by
  have hright : checkRight A levels M = true := by
    simp only [checkRight, allFin_eq_true_iff]
    intro a q s b' x
    obtain ⟨hlt, hdiv, hmod⟩ := pair_spec a.isLt b'.isLt
    have h := Pieces.spec (p := rightCell A levels M) (fun _ _ h => allFrom_range h) cutsR 0 hR (a.val * A.kR + b'.val) (Nat.zero_le _)
      (Nat.lt_of_lt_of_le hlt hRend)
    simp only [rightCell, hdiv, hmod, rightAt, allFin_eq_true_iff] at h
    exact h q s x
  have hleft : checkLeft A levels M = true := by
    simp only [checkLeft, allFin_eq_true_iff]
    intro a' x q s b
    obtain ⟨hlt, hdiv, hmod⟩ := pair_spec a'.isLt b.isLt
    have h := Pieces.spec (p := leftCell A levels M) (fun _ _ h => allFrom_range h) cutsL 0 hL (a'.val * A.kR + b.val) (Nat.zero_le _)
      (Nat.lt_of_lt_of_le hlt hLend)
    simp only [leftCell, hdiv, hmod, leftAt, allFin_eq_true_iff] at h
    exact h x q s
  show (levels.all (wellFormed A n) && checkRight A levels M && checkLeft A levels M) = true
  rw [all_wellFormed_of_shapeB hwf, hright, hleft]
  rfl

/-! ## The decider -/

/-- Decide halting of `M` from `(q, t)`: simulate until the machine halts or
    enters a marked class, and report which. Both checks are tested first, and
    the answer is `false` if either fails; `reaches_of_check` is why the
    simulation ends when they pass. -/
def decide {m n : Nat} [NeZero n] (A : Mitm) (levels : List Level) (M : TM m n)
    (q : Fin m) (t : Tape n) : Bool :=
  if h : A.check M = true ∧ check A levels M = true then
    (runUntil M (settled A) (.running q t) (reaches_of_check h.1 h.2 _)).isHalted
  else
    false

end Rank

/-- A configuration that halts still halts after any number of steps. -/
private theorem halts_run {m n : Nat} [NeZero n] (M : TM m n) (k : Nat) (c : Config m n)
    (h : Halts M c) : Halts M (run M k c) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, ?_⟩
  rw [← run_add, Nat.add_comm, run_add]
  cases hc : run M j c with
  | halted t => rw [run_halted]; rfl
  | running q t =>
    rw [hc] at hj
    exact absurd hj Bool.false_ne_true

/-- How the halves assemble: a checked closed set and a checked rank over it
    decide the machine, by simulation until it halts or enters the set. -/
theorem machineDecidedBy_of_rank {m n : Nat} [NeZero n] {A : Mitm} {levels : List Level}
    {M : TM m n} (hA : A.check M = true) (hR : Rank.check A levels M = true) :
    MachineDecidedBy M (Rank.decide A levels M) := by
  intro q t
  have hdec : Rank.decide A levels M q t =
      (Rank.runUntil M (Rank.settled A) (.running q t)
        (Rank.reaches_of_check hA hR _)).isHalted := by
    unfold Rank.decide
    rw [dif_pos ⟨hA, hR⟩]
  rw [hdec]
  obtain ⟨hstop, k, hk⟩ :=
    Rank.runUntil_spec M (Rank.settled A) (.running q t) (Rank.reaches_of_check hA hR _)
  rw [hk] at hstop ⊢
  constructor
  · intro h
    exact ⟨k, h⟩
  · intro hh
    cases hc : run M k (.running q t) with
    | halted t' => rfl
    | running q' t' =>
      rw [hc] at hstop
      have hrun : Halts M (.running q' t') := hc ▸ halts_run M k _ hh
      exact absurd hrun (A.not_halts_of_check M hA q' t' hstop)

end Utmost
