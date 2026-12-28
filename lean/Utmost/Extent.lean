import Utmost.WalkW

/-!
# The extent family

`decidability/targets/4x2-extent.md`; certificates come from
`decidability/docket4x2/extcert.py`, which is the prototype `gtli.py` with
these definitions. The walk family (`Utmost/Walk.lean`) ends visits by
induction on the cells of a word before a tail from a finite set; this file
ends visits on tails by induction on the *extent* of the word, one past its
last nonblank cell, with the blank word as the only base case, and lets the
set of tails be infinite (any set of classes of a finite automaton). Visits
go to the left; with `mirror` set the certificate is for `M.reflect`.

- **Classes.** A reverse automaton (`DFA`) reads a word from its far end:
  the class of `x :: u` is `step (class u) x`, the blank word alone in
  class `0`. The certificate names the classes of the *tails* (`tl`, with
  `0`), a set closed under taking the tail (`rOK`) and under visits
  (`closedOK`). With the automaton `DFA.two` (blank or not) and every class
  a tail, this is the extent family as first written.
- **Words.** An abstract word `(p, l)` (`AW`) describes the words equal to
  `p` up to blanks (`l = 0`), or with prefix `p` and the cells past it a
  word of class `l` (`l ≠ 0`); `ma` says which. A *full* key is what a word
  looks like at precision `K` (`full`): the word itself if its extent is at
  most `K`, otherwise its first `K` cells and the class of the rest.
- **The table.** Keys are a state and an abstract word; outcomes are `none`
  (a halt) or `(r, a', g)`: the visit comes back in `r` leaving a word `a'`
  describes, and if `g < cap` its extent grew by at most `g`. Escapes are
  left out. Keys that describe the blank word hold its visits, simulated
  (`blankOK`, with Walk's `bsim`, escapes and translated cyclers); the
  others are closed under `proc`, the cell process with sub-visits looked up
  in the table, which carries the growth of the word below (`keyOK`).
- **Weights.** Each outcome also carries a bound `d` (`none`: no bound) on
  how the *weight* of the part of the word past the prefix changes: the
  weight past the outcome's prefix in the word left is at most that past
  the key's prefix in the word found, plus `d` (`WB`). A word weighs what
  its cells do, each on top of the class of the rest (`muW`, weights `wt`
  per class and symbol, nothing for a blank on the blank word), so the
  weight ignores blanks at the end and adds up along the cell process:
  sub-visits add their bounds, a step right adds what it moves past the
  prefix (`cutW`), and reading the first cell of an empty prefix takes that
  cell's weight off (`hw`). With `wt = []` every weight is zero and the
  bounds say nothing.
- **Visits on tails end** (`visitR`), by induction on the stratum of the
  full key (`rk`), and within a stratum on `ext L * B + pot (q, full L)`. A
  visit on a nonblank word is the cell process of its first cell, whose
  sub-visits are on the rest, of extent one less, plus whatever the
  sub-visits before grew it by. For each full key of a tail, `trefs` reads
  the cell process through the table and asks, at each sub-visit, that its
  word is a tail and, for each full key it can have (`refine`), that it is
  in a lower stratum, or in the same or a lower one with a smaller measure:
  `pot f + g * B < pot k + B` with `g < cap` the growth so far, or, for an
  exact `f`, `ext f * B + pot f < lo k * B + pot k`, `lo k` the least extent
  of a word with key `k`. With `wv` the measure weighs the word first
  (`visitRW`): `trefs` carries a bound on the weight past the prefix of the
  word below, as the table's outcomes add it up, and a sub-visit in the same
  stratum is on a word at least one lighter (`wdl`), or on one no heavier
  with the smaller measure above.
- **Simulated short words.** With `sim`, a full key of a tail that describes
  one word up to blanks, of extent at most `sim` (`isSimA`), is a base case
  as the blank word is: `vOK` simulates the visit on that word (`simAt`,
  Walk's `bsim` started on the word, its translated cyclers in `tcs`) in
  place of `keyT`, and `edgeOK` lets a sub-visit onto such a key through
  with no measure. The keys stay closed under `proc`, so the table still
  covers them. This is for visits that go down for ever as a translated
  cycler from a short word, such as `1`: read through the table, such a
  visit calls its own key after growth, a call cycle no measure takes.
  With `sim = 0` (the default) `isSimA` is `isBlankA`, and the checks are
  the old ones.
- **Visits on other words end** (`visitV`), by induction on the number of
  cells before the longest tail at the end of the word (`vlen`): the first
  sub-visit is on the rest, which has one fewer, and no visit adds to it (a
  visit on a tail leaves a tail; on another word, the cell it rewrites in
  front adds at most the one it took), so neither does any later sub-visit.
- **The walk.** As in Walk: the cell process of any cell ends within the
  fuel (`procOK`), so the run is a walk to the right; over blanks it is a
  walk on abstract left words, with a `glider` that it keeps inside it and
  no halt, and `nodes` outside it, each with a level and a potential. A
  step from a node goes into the glider, to a lower level, or along its
  level with a bound `d` and a potential `φ'` with `φ' + scale * d < φ`
  (`stepOK`, as in `Utmost.WalkW`), so along a level `scale * weight + φ`
  falls (`walk_blank`). A walk graph without cycles outside the glider
  needs no weights: levels by depth.

`decided` is the theorem: a machine whose certificate passes `check` is
decided by `decide`, which simulates until the run halts, escapes or meets
the glider.
-/

namespace Utmost

namespace Extent

open Walk (cell pre ez BT code entR entL cell_nil cell_cons_zero cell_cons_succ cell_tail
  headD_eq_cell ez_iff ez_trans ez_head ez_tail ez_cons ez_refl pre_ez ez_nil pre_take pre_cons
  entR_of entL_of step_left step_right step_halt)

variable {m n : Nat} [NeZero n]

/-! ## Extent -/

/-- One past the last nonblank cell. -/
def ext : List (Fin n) → Nat
  | [] => 0
  | x :: l => match ext l with
    | 0 => if x = blank n then 0 else 1
    | k + 1 => k + 2

theorem ext_cons_cases (x : Fin n) (l : List (Fin n)) :
    (ext (x :: l) = 0 ∧ ext l = 0) ∨ ext (x :: l) = ext l + 1 := by
  simp only [ext]
  split
  · rename_i h0
    split
    · exact Or.inl ⟨rfl, h0⟩
    · exact Or.inr (by omega)
  · rename_i k hk
    exact Or.inr (by omega)

theorem ext_cons_pos {x : Fin n} {l : List (Fin n)} (h : 0 < ext l) : ext (x :: l) = ext l + 1 := by
  rcases ext_cons_cases x l with h1 | h1
  · omega
  · exact h1

theorem ext_cons_le (x : Fin n) (l : List (Fin n)) : ext (x :: l) ≤ ext l + 1 := by
  rcases ext_cons_cases x l with h1 | h1 <;> omega

theorem ext_le_cons (x : Fin n) (l : List (Fin n)) : ext l ≤ ext (x :: l) := by
  rcases ext_cons_cases x l with h1 | h1 <;> omega

theorem ext_le_tail (l : List (Fin n)) : ext l ≤ ext l.tail + 1 := by
  cases l with
  | nil => simp [ext]
  | cons x l => exact ext_cons_le x l

theorem ext_tail_le (l : List (Fin n)) : ext l.tail ≤ ext l := by
  cases l with
  | nil => simp [ext]
  | cons x l => exact ext_le_cons x l

theorem ext_tail_pos {l : List (Fin n)} (h : 0 < ext l) : ext l = ext l.tail + 1 := by
  cases l with
  | nil => simp [ext] at h
  | cons x l =>
    simp only [List.tail_cons]
    rcases ext_cons_cases x l with h1 | h1 <;> omega

theorem ext_le_length : ∀ l : List (Fin n), ext l ≤ l.length
  | [] => by simp [ext]
  | x :: l => by
    have := ext_le_length l
    have := ext_cons_le x l
    simp only [List.length_cons]
    omega

/-- A nonblank cell lies before the extent. -/
theorem lt_ext_of_cell : ∀ (l : List (Fin n)) (i : Nat), cell l i ≠ blank n → i < ext l
  | [], i, h => by simp [cell_nil] at h
  | x :: l, 0, h => by
    rw [cell_cons_zero] at h
    simp only [ext]
    split
    · simp [h]
    · omega
  | x :: l, i + 1, h => by
    rw [cell_cons_succ] at h
    have := lt_ext_of_cell l i h
    rw [ext_cons_pos (by omega)]
    omega

/-- The cells from the extent on are blank. -/
theorem cell_of_ext_le : ∀ (l : List (Fin n)) (i : Nat), ext l ≤ i → cell l i = blank n
  | [], i, _ => cell_nil i
  | x :: l, 0, h => by
    rw [cell_cons_zero]
    simp only [ext] at h
    split at h
    · split at h
      · assumption
      · omega
    · omega
  | x :: l, i + 1, h => by
    rw [cell_cons_succ]
    exact cell_of_ext_le l i (by rcases ext_cons_cases x l with h1 | h1 <;> omega)

/-- The last cell before the extent is nonblank. -/
theorem cell_ext_pred : ∀ (l : List (Fin n)), 0 < ext l → cell l (ext l - 1) ≠ blank n
  | [], h => by simp [ext] at h
  | x :: l, h => by
    by_cases h0 : ext l = 0
    · have he : ext (x :: l) = if x = blank n then 0 else 1 := by simp only [ext, h0]
      rw [he] at h ⊢
      split
      · rename_i hx; rw [if_pos hx] at h; omega
      · rename_i hx; simpa [cell_cons_zero] using hx
    · rw [ext_cons_pos (by omega)]
      have := cell_ext_pred l (by omega)
      have e : ext l + 1 - 1 = (ext l - 1) + 1 := by omega
      rw [e, cell_cons_succ]
      exact this

theorem ext_eq_of_cells {a b : List (Fin n)} (h : ∀ i, cell a i = cell b i) : ext a = ext b := by
  rcases Nat.lt_trichotomy (ext a) (ext b) with hc | hc | hc
  · have := cell_ext_pred b (by omega)
    rw [← h, cell_of_ext_le a _ (by omega)] at this
    exact absurd rfl this
  · exact hc
  · have := cell_ext_pred a (by omega)
    rw [h, cell_of_ext_le b _ (by omega)] at this
    exact absurd rfl this

theorem ext_ez {a b : List (Fin n)} (h : ez a b = true) : ext a = ext b :=
  ext_eq_of_cells ((ez_iff a b).1 h)

theorem ext_nil_of_ez {l : List (Fin n)} (h : ez [] l = true) : ext l = 0 := by
  have := ext_ez h
  simpa [ext] using this.symm

theorem ez_nil_of_ext {l : List (Fin n)} (h : ext l = 0) : ez [] l = true :=
  (ez_iff [] l).2 fun i => by rw [cell_nil, cell_of_ext_le l i (by omega)]

/-! ## Lists -/

theorem pre_self : ∀ l : List (Fin n), pre l l = true
  | [] => rfl
  | _ :: l => pre_cons (pre_self l)

theorem pre_cell : ∀ (p L : List (Fin n)) (i : Nat), pre p L = true → i < p.length →
    cell p i = cell L i
  | [], _, _, _, h => by simp at h
  | x :: p, L, 0, h, _ => by
    simp only [pre, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [cell_cons_zero, h.1]
  | x :: p, L, i + 1, h, hi => by
    simp only [pre, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [cell_cons_succ, pre_cell p L.tail i h.2 (by simpa using hi), cell_tail]

/-- Lists that agree on their first `k` cells and have at least `k` each
    have the same first `k`. -/
theorem take_eq_of_cells : ∀ (k : Nat) (a b : List (Fin n)), (∀ i < k, cell a i = cell b i) →
    k ≤ a.length → k ≤ b.length → a.take k = b.take k
  | 0, _, _, _, _, _ => by simp
  | _ + 1, [], _, _, h, _ => by simp at h
  | _ + 1, _ :: _, [], _, _, h => by simp at h
  | k + 1, x :: a, y :: b, h, ha, hb => by
    have h0 := h 0 (by omega)
    rw [cell_cons_zero, cell_cons_zero] at h0
    simp only [List.take_succ_cons, h0, List.cons.injEq, true_and]
    refine take_eq_of_cells k a b (fun i hi => ?_) (by simpa using ha) (by simpa using hb)
    have := h (i + 1) (by omega)
    rwa [cell_cons_succ, cell_cons_succ] at this

theorem take_of_pre {p L : List (Fin n)} (h : pre p L = true) (hl : p.length ≤ L.length) :
    L.take p.length = p := by
  have := take_eq_of_cells p.length L p (fun i hi => (pre_cell p L i h hi).symm) hl (Nat.le_refl _)
  rw [this, List.take_length]

theorem cell_take {l : List (Fin n)} {k i : Nat} (h : i < k) : cell (l.take k) i = cell l i := by
  simp only [cell, List.getD_eq_getElem?_getD, List.getElem?_take, h, if_true]

theorem ez_take_ext (l : List (Fin n)) : ez (l.take (ext l)) l = true :=
  (ez_iff _ _).2 fun i => by
    by_cases hi : i < ext l
    · exact cell_take hi
    · rw [cell_of_ext_le l i (by omega)]
      simp only [cell, List.getD_eq_getElem?_getD, List.getElem?_take]
      simp [hi, blank]

theorem pre_snoc {p L : List (Fin n)} (h : pre p L = true) : pre (p ++ [cell L p.length]) L = true := by
  induction p generalizing L with
  | nil => simp [pre]
  | cons x p ih =>
    simp only [pre, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.cons_append, pre, Bool.and_eq_true, decide_eq_true_eq, List.length_cons]
    refine ⟨h.1, ?_⟩
    have := ih h.2
    rwa [cell_tail] at this

theorem cell_drop (l : List (Fin n)) (k i : Nat) : cell (l.drop k) i = cell l (k + i) := by
  simp only [cell, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem ext_drop_pos {L : List (Fin n)} {k : Nat} : 0 < ext (L.drop k) ↔ k < ext L := by
  constructor
  · intro h
    have := cell_ext_pred _ h
    rw [cell_drop] at this
    have := lt_ext_of_cell _ _ this
    omega
  · intro h
    have h1 := cell_ext_pred L (by omega)
    rw [show ext L - 1 = k + (ext L - 1 - k) by omega, ← cell_drop] at h1
    have := lt_ext_of_cell _ _ h1
    omega

theorem ext_cons_eq_zero (x : Fin n) (u : List (Fin n)) :
    ext (x :: u) = 0 ↔ ext u = 0 ∧ x = blank n := by
  simp only [ext]
  split
  · rename_i h; split <;> simp_all
  · rename_i k h; simp [h]

theorem split_of_pre {p L : List (Fin n)} (h : pre p L = true) (hl : p.length ≤ L.length) :
    L = p ++ L.drop p.length := by
  conv => lhs; rw [← List.take_append_drop p.length L]
  rw [take_of_pre h hl]

/-! ## Classes -/

/-- A reverse automaton on words: the class of `x :: u` is `step (class u) x`,
    and the blank word is alone in class `0`. `rows` lists, for each class
    `l`, the classes of `x :: u` for `u` in class `l`; `step` clamps them to
    `1 .. nc - 1` (and `0` for a blank in front of the blank word), so that
    this holds whatever the rows say. -/
structure DFA where
  rows : List (List Nat)

/-- `$` and `+`: the blank word, and the others. -/
def DFA.two : DFA := ⟨[[0, 1], [1, 1]]⟩

namespace DFA

variable (D : DFA)

/-- The number of classes, at least two. -/
def nc : Nat := max 2 D.rows.length

def step (l : Nat) (x : Fin n) : Nat :=
  if l = 0 ∧ x = blank n then 0 else max 1 (min (D.nc - 1) ((D.rows.getD l []).getD x.val 1))

/-- The class of a word. -/
def cls : List (Fin n) → Nat
  | [] => 0
  | x :: u => D.step (cls u) x

/-- The class of `v ++ u`, for `u` in class `l`. -/
def clsFrom : List (Fin n) → Nat → Nat
  | [], l => l
  | x :: v, l => D.step (clsFrom v l) x

variable {D}

theorem two_le_nc : 2 ≤ D.nc := Nat.le_max_left _ _

theorem step_lt (l : Nat) (x : Fin n) : D.step l x < D.nc := by
  have h2 := D.two_le_nc
  unfold step
  split
  · omega
  · have : max 1 (min (D.nc - 1) ((D.rows.getD l []).getD x.val 1)) ≤ D.nc - 1 :=
      Nat.max_le.mpr ⟨by omega, Nat.min_le_left _ _⟩
    omega

theorem step_eq_zero {l : Nat} {x : Fin n} : D.step l x = 0 ↔ l = 0 ∧ x = blank n := by
  unfold step
  split
  · rename_i h; simp [h]
  · rename_i h
    have := Nat.le_max_left 1 (min (D.nc - 1) ((D.rows.getD l []).getD x.val 1))
    constructor
    · intro h0; omega
    · intro h0; exact absurd h0 h

theorem cls_append : ∀ v u : List (Fin n), D.cls (v ++ u) = D.clsFrom v (D.cls u)
  | [], _ => rfl
  | x :: v, u => by simp only [List.cons_append, cls, clsFrom, cls_append v u]

theorem cls_lt : ∀ u : List (Fin n), D.cls u < D.nc
  | [] => by have := D.two_le_nc; simp only [cls]; omega
  | _ :: _ => step_lt _ _

theorem cls_eq_zero : ∀ u : List (Fin n), D.cls u = 0 ↔ ext u = 0
  | [] => by simp [cls, ext]
  | x :: u => by rw [cls, step_eq_zero, cls_eq_zero u, ext_cons_eq_zero]

theorem cls_pos {u : List (Fin n)} : D.cls u ≠ 0 ↔ 0 < ext u := by
  rw [Ne, cls_eq_zero]; exact Nat.pos_iff_ne_zero.symm

theorem clsFrom_ne_zero : ∀ (v : List (Fin n)) {l : Nat}, l ≠ 0 → D.clsFrom v l ≠ 0
  | [], _, h => h
  | _ :: v, _, h => fun h0 => clsFrom_ne_zero v h (step_eq_zero.mp h0).1

theorem cls_cells : ∀ {u v : List (Fin n)}, (∀ i, cell u i = cell v i) → D.cls u = D.cls v
  | [], v, h => by
    have := ext_eq_of_cells h
    simp only [ext] at this
    exact ((cls_eq_zero v).2 this.symm).symm
  | x :: u, [], h => by
    have := ext_eq_of_cells h
    simp only [ext] at this
    exact (cls_eq_zero _).2 this
  | x :: u, y :: v, h => by
    have h0 := h 0
    rw [cell_cons_zero, cell_cons_zero] at h0
    simp only [cls, h0, cls_cells (u := u) (v := v) fun i => by
      have := h (i + 1); rwa [cell_cons_succ, cell_cons_succ] at this]

theorem cls_ez {u v : List (Fin n)} (h : ez u v = true) : D.cls u = D.cls v :=
  cls_cells ((ez_iff u v).1 h)

theorem cls_drop_ez {u v : List (Fin n)} (h : ez u v = true) (k : Nat) :
    D.cls (u.drop k) = D.cls (v.drop k) :=
  cls_cells fun i => by rw [cell_drop, cell_drop, (ez_iff u v).1 h]

end DFA

/-! ## Abstract words -/

/-- An abstract word: `(p, 0)`, equal to `p` up to blanks; `(p, l + 1)`,
    with prefix `p` and the cells past it a word of class `l + 1`, not
    blank. -/
abbrev AW (n : Nat) := List (Fin n) × Nat

variable (D : DFA)

/-- `L` is a word `a` describes. -/
def ma : AW n → List (Fin n) → Bool
  | (p, 0), L => ez p L
  | (p, l + 1), L => pre p L && decide (D.cls (L.drop p.length) = l + 1)

/-- The class of the words `a` describes. -/
def clsA (a : AW n) : Nat := D.clsFrom a.1 a.2

variable {D}

theorem lt_ext_of_ma_succ {p L : List (Fin n)} {l : Nat} (h : ma D (p, l + 1) L = true) :
    p.length < ext L := by
  simp only [ma, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, hc⟩ := h
  exact ext_drop_pos.1 (DFA.cls_pos.1 (by rw [hc]; omega))

theorem ma_succ {p L : List (Fin n)} {l : Nat} (h : ma D (p, l + 1) L = true) :
    pre p L = true ∧ D.cls (L.drop p.length) = l + 1 := by
  simpa only [ma, Bool.and_eq_true, decide_eq_true_eq] using h

theorem ma_ez {a : AW n} {L L' : List (Fin n)} (h : ez L L' = true) : ma D a L = ma D a L' := by
  obtain ⟨p, e⟩ := a
  cases e with
  | zero =>
    simp only [ma]
    cases h1 : ez p L <;> cases h2 : ez p L'
    · rfl
    · exact absurd (ez_trans h2 ((ez_iff _ _).2 fun i => ((ez_iff _ _).1 h i).symm)) (by simp [h1])
    · exact absurd (ez_trans h1 h) (by simp [h2])
    · rfl
  | succ l => simp only [ma, pre_ez p h, DFA.cls_drop_ez h]

theorem ext_of_ma_zero {p L : List (Fin n)} (h : ma D (p, 0) L = true) : ext L = ext p :=
  (ext_ez h).symm

theorem cls_ma {a : AW n} {L : List (Fin n)} (h : ma D a L = true) : D.cls L = clsA D a := by
  obtain ⟨p, e⟩ := a
  cases e with
  | zero =>
    simp only [ma] at h
    have := DFA.cls_append (D := D) p []
    rw [List.append_nil] at this
    rw [← DFA.cls_ez h, clsA, this]
    rfl
  | succ l =>
    have hl := lt_ext_of_ma_succ h
    obtain ⟨hp, hc⟩ := ma_succ h
    have := ext_le_length L
    have hs := split_of_pre hp (by omega)
    calc D.cls L = D.cls (p ++ L.drop p.length) := by rw [← hs]
      _ = D.clsFrom p (D.cls (L.drop p.length)) := DFA.cls_append _ _
      _ = clsA D (p, l + 1) := by rw [hc]; rfl

/-- Describes the blank word only. -/
def isBlankA : AW n → Bool
  | (p, 0) => decide (ext p = 0)
  | (_, _ + 1) => false

theorem ext_of_isBlankA {a : AW n} {L : List (Fin n)} (hm : ma D a L = true)
    (hb : isBlankA a = true) : ext L = 0 := by
  obtain ⟨p, e⟩ := a
  cases e with
  | zero =>
    simp only [isBlankA, decide_eq_true_eq] at hb
    rw [ext_of_ma_zero hm, hb]
  | succ => simp [isBlankA] at hb

variable (D)

/-- What a word looks like at precision `K`. -/
def full (K : Nat) (L : List (Fin n)) : AW n :=
  if ext L ≤ K then (L.take (ext L), 0) else (L.take K, D.cls (L.drop K))

variable {D}

/-- `(p, l)` with `l` the class of the cells of `L` past `p`, not blank. -/
theorem ma_of_cls {p L : List (Fin n)} (hp : pre p L = true) (hl : p.length < ext L) :
    ma D (p, D.cls (L.drop p.length)) L = true := by
  have h0 : D.cls (L.drop p.length) ≠ 0 := DFA.cls_pos.2 (ext_drop_pos.2 hl)
  generalize hc : D.cls (L.drop p.length) = c at h0
  cases c with
  | zero => exact absurd rfl h0
  | succ c => simp only [ma, hp, hc, decide_true, Bool.and_self]

theorem ma_full (K : Nat) (L : List (Fin n)) : ma D (full D K L) L = true := by
  unfold full
  split
  · exact ez_take_ext L
  · rename_i h
    have hL := ext_le_length L
    have := ma_of_cls (D := D) (pre_take K L L (pre_self L))
      (by rw [List.length_take]; omega)
    rwa [List.length_take, Nat.min_eq_left (by omega)] at this

theorem full_ez {K : Nat} {a b : List (Fin n)} (h : ez a b = true) : full D K a = full D K b := by
  have he := ext_ez h
  have hc := (ez_iff a b).1 h
  have la := ext_le_length a
  have lb := ext_le_length b
  unfold full
  rw [he]
  split
  · rw [take_eq_of_cells (ext b) a b (fun i _ => hc i) (by omega) lb]
  · rw [take_eq_of_cells K a b (fun i _ => hc i) (by omega) (by omega), DFA.cls_drop_ez h]

variable (D)

/-- The word with `w` in front, at precision `K`. -/
def consA (K : Nat) (w : Fin n) : AW n → AW n
  | (p, 0) => full D K (w :: p)
  | (p, l + 1) => ((w :: p).take K, D.clsFrom ((w :: p).drop K) (l + 1))

variable {D}

theorem ma_consA (K : Nat) (w : Fin n) {a : AW n} {L : List (Fin n)} (h : ma D a L = true) :
    ma D (consA D K w a) (w :: L) = true := by
  obtain ⟨p, e⟩ := a
  cases e with
  | zero =>
    simp only [consA]
    rw [← ma_ez (ez_cons w h)]
    exact ma_full K (w :: p)
  | succ l =>
    have hl := lt_ext_of_ma_succ h
    obtain ⟨hp, hc⟩ := ma_succ h
    have hL := ext_le_length L
    simp only [consA]
    have hpre : pre ((w :: p).take K) (w :: L) = true := pre_take K _ _ (pre_cons hp)
    have hlen : ((w :: p).take K).length < ext (w :: L) := by
      rw [List.length_take, List.length_cons, ext_cons_pos (by omega)]; omega
    have := ma_of_cls (D := D) hpre hlen
    suffices e : D.cls ((w :: L).drop ((w :: p).take K).length) =
        D.clsFrom ((w :: p).drop K) (l + 1) by rwa [e] at this
    have hs : w :: L = (w :: p) ++ L.drop p.length := by
      rw [List.cons_append, ← split_of_pre hp (by omega)]
    rw [hs, List.length_take]
    by_cases hK : K ≤ (w :: p).length
    · rw [Nat.min_eq_left hK, List.drop_append_of_le_length hK, DFA.cls_append, hc]
    · rw [Nat.min_eq_right (by omega), List.drop_append_of_le_length (Nat.le_refl _),
        List.drop_length, List.nil_append, List.drop_eq_nil_of_le (as := w :: p) (i := K) (by omega)]
      exact hc

variable (D)

/-- The first cell of a word `a` describes, with what describes the rest. -/
def headsA : AW n → List (Fin n × AW n)
  | (x :: p, l) => [(x, (p, l))]
  | ([], 0) => [(blank n, ([], 0))]
  | ([], l + 1) => (List.finRange n).flatMap fun x =>
      ((List.range D.nc).filter fun l2 => decide (D.step l2 x = l + 1)).map fun l2 => (x, ([], l2))

variable {D}

theorem ma_nil_cls (u : List (Fin n)) : ma D ([], D.cls u) u = true := by
  generalize hc : D.cls u = c
  cases c with
  | zero => exact ez_nil_of_ext ((DFA.cls_eq_zero u).1 hc)
  | succ c => simp [ma, pre, hc]

theorem headsA_spec {a : AW n} {L : List (Fin n)} (h : ma D a L = true) :
    ∃ a', (cell L 0, a') ∈ headsA D a ∧ ma D a' L.tail = true := by
  obtain ⟨p, e⟩ := a
  cases p with
  | cons x p =>
    refine ⟨(p, e), ?_, ?_⟩
    · cases e with
      | zero =>
        simp only [ma] at h
        simp [headsA, ← ez_head h, cell_cons_zero]
      | succ l =>
        simp only [ma, Bool.and_eq_true, decide_eq_true_eq, pre] at h
        simp [headsA, ← h.1.1]
    · cases e with
      | zero => exact ez_tail h
      | succ l =>
        obtain ⟨hp, hc⟩ := ma_succ h
        simp only [pre, Bool.and_eq_true] at hp
        simp only [ma, hp.2, Bool.true_and, decide_eq_true_eq, List.drop_tail]
        simpa only [List.length_cons] using hc
  | nil =>
    cases e with
    | zero =>
      simp only [ma] at h
      refine ⟨([], 0), ?_, ez_tail h⟩
      simp [headsA, ez_nil h 0]
    | succ l =>
      obtain ⟨-, hc⟩ := ma_succ h
      simp only [List.length_nil, List.drop_zero] at hc
      cases L with
      | nil => exact absurd hc.symm (Nat.succ_ne_zero l)
      | cons x u =>
        refine ⟨([], D.cls u), ?_, ma_nil_cls u⟩
        simp only [DFA.cls] at hc
        rw [cell_cons_zero]
        exact List.mem_flatMap.2 ⟨x, List.mem_finRange x, List.mem_map.2 ⟨D.cls u,
          List.mem_filter.2 ⟨List.mem_range.2 (DFA.cls_lt u), decide_eq_true hc⟩, rfl⟩⟩

variable (D)

/-- `P` holds of every full key of the words with prefix `p` and the cells
    past it in class `l`, not blank, `d` cells short of `K`. -/
def allRef (P : AW n → Bool) : Nat → List (Fin n) → Nat → Bool
  | 0, p, l => P (p, l)
  | d + 1, p, l => (List.finRange n).all fun y => (List.range D.nc).all fun l2 =>
      !decide (D.step l2 y = l) ||
        (if l2 = 0 then P (p ++ [y], 0) else allRef P d (p ++ [y]) l2)

variable {D}

theorem allRef_spec {K : Nat} {P : AW n → Bool} : ∀ (d : Nat) (p L : List (Fin n)) (l : Nat),
    p.length + d = K → pre p L = true → D.cls (L.drop p.length) = l → l ≠ 0 →
    allRef D P d p l = true → P (full D K L) = true
  | 0, p, L, l, hK, hp, hc, hl, h => by
    have hlt : p.length < ext L := ext_drop_pos.1 ((DFA.cls_pos (D := D)).1 (by rw [hc]; exact hl))
    have hL := ext_le_length L
    unfold full
    rw [if_neg (by omega), show K = p.length by omega, take_of_pre hp (by omega), hc]
    exact h
  | d + 1, p, L, l, hK, hp, hc, hl, h => by
    obtain ⟨y, u, hyu⟩ : ∃ y u, L.drop p.length = y :: u := by
      cases h' : L.drop p.length with
      | nil => rw [h'] at hc; exact absurd hc.symm hl
      | cons y u => exact ⟨y, u, rfl⟩
    have hy : cell L p.length = y := by
      have := cell_drop L p.length 0
      rw [hyu, cell_cons_zero, Nat.add_zero] at this
      exact this.symm
    have hu : L.drop (p.length + 1) = u := by
      rw [← List.drop_drop, hyu]; rfl
    rw [hyu] at hc
    simp only [DFA.cls] at hc
    have hm := List.all_eq_true.mp (List.all_eq_true.mp h y (List.mem_finRange y)) (D.cls u)
      (List.mem_range.mpr (DFA.cls_lt u))
    simp only [hc, decide_true, Bool.not_true, Bool.false_or] at hm
    have hp' : pre (p ++ [y]) L = true := hy ▸ pre_snoc hp
    split at hm
    · rename_i h0
      have hyb : y ≠ blank n := fun hb => hl (by rw [← hc, h0, hb]; exact DFA.step_eq_zero.2 ⟨rfl, rfl⟩)
      have hu0 : ext u = 0 := (DFA.cls_eq_zero u).1 h0
      have h1 : p.length < ext L := lt_ext_of_cell L p.length (hy ▸ hyb)
      have he : ext L = p.length + 1 := by
        rcases Nat.lt_or_ge (p.length + 1) (ext L) with h3 | h3
        · exfalso
          have := cell_ext_pred L (by omega)
          rw [show ext L - 1 = (p.length + 1) + (ext L - 1 - (p.length + 1)) by omega,
            ← cell_drop, hu] at this
          exact this (cell_of_ext_le u _ (by omega))
        · omega
      have hL := ext_le_length L
      unfold full
      rw [if_pos (by omega), he]
      have := take_of_pre hp' (by rw [List.length_append, List.length_singleton]; omega)
      simp only [List.length_append, List.length_singleton] at this
      rw [this]
      exact hm
    · rename_i h0
      exact allRef_spec d (p ++ [y]) L (D.cls u)
        (by rw [List.length_append, List.length_singleton]; omega) hp'
        (by simp only [List.length_append, List.length_singleton, hu]) h0 hm

variable (D)

/-- `P` holds of every full key a word `a` describes can have. -/
def refine (K : Nat) (P : AW n → Bool) : AW n → Bool
  | (p, 0) => P (full D K p)
  | (p, l + 1) => if K ≤ p.length then P (p.take K, D.clsFrom (p.drop K) (l + 1))
      else allRef D P (K - p.length) p (l + 1)

variable {D}

theorem refine_spec {K : Nat} {P : AW n → Bool} {a : AW n} {L : List (Fin n)}
    (hm : ma D a L = true) (h : refine D K P a = true) : P (full D K L) = true := by
  obtain ⟨p, e⟩ := a
  cases e with
  | zero =>
    simp only [refine] at h
    simp only [ma] at hm
    rwa [← full_ez hm]
  | succ l =>
    have hl := lt_ext_of_ma_succ hm
    obtain ⟨hp, hc⟩ := ma_succ hm
    simp only [refine] at h
    split at h
    · rename_i hK
      have hL := ext_le_length L
      unfold full
      rw [if_neg (by omega)]
      have h1 := take_of_pre (pre_take K p L hp) (by have := List.length_take_le K p; omega)
      rw [List.length_take, Nat.min_eq_left hK] at h1
      have h2 : D.cls (L.drop K) = D.clsFrom (p.drop K) (l + 1) := by
        rw [split_of_pre hp (by omega), List.drop_append_of_le_length hK, DFA.cls_append, hc]
      rw [h1, h2]
      exact h
    · exact allRef_spec (K - p.length) p L (l + 1) (by omega) hp hc (by omega) h

/-- The least extent of a word `a` describes. -/
def lo : AW n → Nat
  | (p, 0) => ext p
  | (p, _ + 1) => p.length + 1

theorem lo_le {a : AW n} {L : List (Fin n)} (h : ma D a L = true) : lo a ≤ ext L := by
  obtain ⟨p, e⟩ := a
  cases e with
  | zero => exact Nat.le_of_eq (ext_of_ma_zero h).symm
  | succ l => simp only [lo]; have := lt_ext_of_ma_succ h; omega

/-! ## Growth -/

/-- Growth bounds add, up to `cap`, which stands for any growth. -/
def gadd (cap a b : Nat) : Nat := min cap (a + b)

/-- `x` is at most `y + g`, if `g` is a bound (below `cap`). -/
def GB (cap g x y : Nat) : Prop := g < cap → x ≤ y + g

theorem GB.zero {cap x : Nat} : GB cap 0 x x := fun _ => by omega

theorem GB.add {cap g1 g2 x y z : Nat} (h1 : GB cap g1 x y) (h2 : GB cap g2 z x) :
    GB cap (gadd cap g1 g2) z y := by
  intro h
  simp only [gadd] at h
  have h3 : g1 + g2 < cap := by omega
  have := h1 (by omega)
  have := h2 (by omega)
  simp only [gadd]
  omega

/-! ## Weights -/

/-- What a cell `x` weighs on top of a word of class `l`, from the rows of
    `W`: nothing for a blank on the blank word, whatever the rows say. -/
def wtAt (W : List (List Nat)) (l : Nat) (x : Fin n) : Nat :=
  if l = 0 ∧ x = blank n then 0 else (W.getD l []).getD x.val 0

variable (D : DFA) (W : List (List Nat))

/-- The weight of a word: each cell weighs what `wtAt` says on top of the
    class of the rest. -/
def muW : List (Fin n) → Nat
  | [] => 0
  | x :: u => muW u + wtAt W (D.cls u) x

/-- The weight of `v` on top of a word of class `l`. -/
def muFrom : List (Fin n) → Nat → Nat
  | [], _ => 0
  | x :: v, l => muFrom v l + wtAt W (D.clsFrom v l) x

variable {D W}

theorem wtAt_blank (W : List (List Nat)) : wtAt W 0 (blank n) = 0 := by
  unfold wtAt; exact if_pos ⟨rfl, rfl⟩

theorem muW_append : ∀ v u : List (Fin n), muW D W (v ++ u) = muFrom D W v (D.cls u) + muW D W u
  | [], u => (Nat.zero_add _).symm
  | x :: v, u => by
    simp only [List.cons_append, muW, muFrom, DFA.cls_append, muW_append v u]
    omega

theorem muW_eq_muFrom (v : List (Fin n)) : muW D W v = muFrom D W v 0 := by
  have := muW_append (D := D) (W := W) v []
  rw [List.append_nil] at this
  exact this

theorem muW_of_ext : ∀ {u : List (Fin n)}, ext u = 0 → muW D W u = 0
  | [], _ => rfl
  | x :: u, h => by
    obtain ⟨h1, h2⟩ := (ext_cons_eq_zero x u).1 h
    have h3 : D.cls u = 0 := (DFA.cls_eq_zero u).2 h1
    show muW D W u + wtAt W (D.cls u) x = 0
    rw [muW_of_ext h1, h3, h2, wtAt_blank]

theorem muW_cells : ∀ {a b : List (Fin n)}, (∀ i, cell a i = cell b i) → muW D W a = muW D W b
  | [], b, h => by
    have := ext_eq_of_cells h
    exact (muW_of_ext this.symm).symm
  | x :: a, [], h => by
    have := ext_eq_of_cells h
    exact muW_of_ext this
  | x :: a, y :: b, h => by
    have h0 := h 0
    rw [cell_cons_zero, cell_cons_zero] at h0
    have ht : ∀ i, cell a i = cell b i := fun i => by
      have := h (i + 1); rwa [cell_cons_succ, cell_cons_succ] at this
    simp only [muW, h0, muW_cells ht, DFA.cls_cells ht]

theorem muW_drop_ez {a b : List (Fin n)} (h : ez a b = true) (k : Nat) :
    muW D W (a.drop k) = muW D W (b.drop k) :=
  muW_cells fun i => by rw [cell_drop, cell_drop, (ez_iff a b).1 h]

/-- The weight of a word `a` describes: its prefix's, on top of the class of
    the rest, and the rest's. -/
theorem muW_ma {a : AW n} {L : List (Fin n)} (h : ma D a L = true) :
    muW D W L = muFrom D W a.1 a.2 + muW D W (L.drop a.1.length) := by
  obtain ⟨p, e⟩ := a
  cases e with
  | zero =>
    have hz : ext (L.drop p.length) = 0 := by
      have h1 := ext_of_ma_zero h
      have h2 := ext_le_length p
      cases h4 : ext (L.drop p.length) with
      | zero => rfl
      | succ j =>
        have := (ext_drop_pos (L := L) (k := p.length)).1 (by omega)
        omega
    have h1 : muW D W L = muW D W p := muW_cells fun i => ((ez_iff p L).1 h i).symm
    rw [h1, muW_eq_muFrom, muW_of_ext hz, Nat.add_zero]
  | succ l =>
    obtain ⟨hp, hc⟩ := ma_succ h
    have hl : p.length ≤ L.length := by
      have := lt_ext_of_ma_succ h
      have := ext_le_length L
      omega
    show muW D W L = muFrom D W p (l + 1) + muW D W (L.drop p.length)
    conv => lhs; rw [split_of_pre hp hl]
    rw [muW_append, hc]

variable (W)

/-- What reading the first cell `x` of a word `A` describes does to the
    weight past the prefix, the rest described by `a1`: it moves into the
    prefix if the prefix is empty. -/
def hw (A : AW n) (x : Fin n) (a1 : AW n) : Int :=
  match A.1 with
  | [] => -(wtAt W a1.2 x : Int)
  | _ :: _ => 0

variable {W}

theorem headsA_nil {e : Nat} {x : Fin n} {a1 : AW n} (h : (x, a1) ∈ headsA D ([], e)) :
    a1.1 = [] := by
  cases e with
  | zero =>
    simp only [headsA, List.mem_singleton, Prod.mk.injEq] at h
    rw [h.2]
  | succ l =>
    simp only [headsA, List.mem_flatMap, List.mem_map] at h
    obtain ⟨y, -, l2, -, he⟩ := h
    cases he
    rfl

theorem hw_spec {A a1 : AW n} {L : List (Fin n)} (hm : (cell L 0, a1) ∈ headsA D A)
    (ha1 : ma D a1 L.tail = true) :
    (muW D W (L.tail.drop a1.1.length) : Int) = muW D W (L.drop A.1.length) + hw W A (cell L 0) a1 := by
  obtain ⟨p, e⟩ := A
  cases p with
  | cons y p =>
    have : a1 = (p, e) := by
      simp only [headsA, List.mem_singleton, Prod.mk.injEq] at hm
      exact hm.2
    subst this
    simp only [hw, List.drop_tail, List.length_cons]
    omega
  | nil =>
    have h1 := headsA_nil hm
    have hc := cls_ma ha1
    obtain ⟨p1, l1⟩ := a1
    simp only at h1
    subst h1
    change D.cls L.tail = l1 at hc
    simp only [List.length_nil, List.drop_zero, hw]
    cases L with
    | nil =>
      have : wtAt W l1 (cell ([] : List (Fin n)) 0) = 0 := by
        rw [← hc, cell_nil]; exact wtAt_blank W
      rw [this]; rfl
    | cons x u =>
      simp only [List.tail_cons, cell_cons_zero] at hc ⊢
      show (muW D W u : Int) = ((muW D W u + wtAt W (D.cls u) x : Nat) : Int) + -(wtAt W l1 x : Int)
      rw [hc]
      push_cast
      omega

variable (D W)

/-- What a step right writing `w` over a word `a` describes moves past the
    prefix of the new key. -/
def cutW (K : Nat) (w : Fin n) (a : AW n) : Nat :=
  muFrom D W ((w :: a.1).drop (consA D K w a).1.length) a.2

variable {D W}

theorem cut_spec (K : Nat) (w : Fin n) {a : AW n} {Lb : List (Fin n)} (h : ma D a Lb = true) :
    muW D W ((w :: Lb).drop (consA D K w a).1.length) = muW D W (Lb.drop a.1.length) + cutW D W K w a := by
  obtain ⟨p, e⟩ := a
  cases e with
  | zero =>
    simp only [ma] at h
    have h1 := muW_drop_ez (D := D) (W := W) (ez_cons w h) (consA D K w (p, 0)).1.length
    have h2 := muW_drop_ez (D := D) (W := W) h p.length
    rw [List.drop_length] at h2
    simp only [cutW]
    rw [← h1, ← muW_eq_muFrom, ← h2, show muW D W ([] : List (Fin n)) = 0 from rfl, Nat.zero_add]
  | succ l =>
    have hl := lt_ext_of_ma_succ h
    obtain ⟨hp, hc⟩ := ma_succ h
    have hL := ext_le_length Lb
    have hs : w :: Lb = (w :: p) ++ Lb.drop p.length := by
      rw [List.cons_append, ← split_of_pre hp (by omega)]
    have hj : ((w :: p).take K).length ≤ (w :: p).length := by
      rw [List.length_take]; exact Nat.min_le_right _ _
    show muW D W ((w :: Lb).drop ((w :: p).take K).length) = muW D W (Lb.drop p.length) +
      muFrom D W ((w :: p).drop ((w :: p).take K).length) (l + 1)
    rw [hs, List.drop_append_of_le_length hj, muW_append, hc]
    omega

/-! ## Certificates -/

/-- How a visit comes back: halted (`none`), or in a state, with what
    describes the word it leaves and a bound on its growth. -/
abbrev Outcome (m n : Nat) := Option (Fin m × AW n × Nat)

/-- A number for a state and an abstract word, different for different pairs
    of class below `w`. -/
def acode (w : Nat) (q : Fin m) (a : AW n) : Nat := code q a.1 * w + a.2

/-- A number for an outcome, different for different outcomes of class below
    `w` and growth at most `cap`. -/
def ocode (w cap : Nat) : Outcome m n → Nat
  | none => 0
  | some (r, a, g) => acode w r a * (cap + 1) + g + 1

/-- Outcomes with a bound on how the weight past the prefix changes (`none`:
    no bound), each at its outcome's `ocode`. -/
abbrev WOuts (m n : Nat) := BT (Outcome m n × Option Int)

/-- A certificate for a machine whose visits go to the left, or with
    `mirror`, for its mirror image. -/
structure Cert (m n : Nat) where
  mirror : Bool
  /-- The number of cells a full key keeps. -/
  K : Nat
  /-- Growth bounds below `cap`; `cap` is any growth. -/
  cap : Nat
  /-- The fuel of the cell processes read through the table. -/
  fuel : Nat
  /-- States whose moves on blanks go left for ever. -/
  esc : List (Fin m)
  /-- Translated cyclers, as in `Walk.Cert`. -/
  tcs : List (Fin m × List (Fin n) × Nat)
  /-- The fuel of the simulated visits on the blank word. -/
  bfuel : Nat
  /-- The weight of one cell of extent against the potential. -/
  B : Nat
  /-- The classes of the cells past a prefix. -/
  dfa : DFA
  /-- The classes of the tails besides the blank word's: closed under taking
      the tail (`rOK`) and under visits (`closedOK`). -/
  tl : List Nat
  /-- What a cell weighs on top of a word of each class (`wtAt`). -/
  wt : List (List Nat)
  /-- Whether the measure of visits on tails weighs the word first: then a
      sub-visit in the same stratum is on a lighter word, or on one no
      heavier with a smaller `ext * B + pot`. -/
  wv : Bool
  /-- How visits end, by key, each outcome with a bound on the weight past
      its prefix against the key's. -/
  table : BT (Fin m × AW n × WOuts m n)
  /-- The potential of each full key of a tail; `0` for a key left out. -/
  pot : BT (Fin m × AW n × Nat)
  /-- The stratum of each full key of a tail; `0` for a key left out. -/
  rk : BT (Fin m × AW n × Nat)
  /-- Arrivals over blanks that the walk never leaves. -/
  glider : BT (Fin m × AW n)
  /-- The other walk nodes, each with a level and a potential. -/
  nodes : BT (Fin m × AW n × Nat × Nat)
  /-- What a unit of weight past a node's prefix counts against its
      potential. -/
  scale : Nat
  /-- Visits on the words a key of extent at most `sim` describes exactly
      are simulated, as the blank word's are (`simAt`), and need no measure. -/
  sim : Nat := 0

variable (M : TM m n) (c : Cert m n)

/-- What the escapes and the simulation of visits on the blank word need, as
    a walk certificate. -/
def Cert.toWalk : Walk.Cert m n where
  mirror := false
  K := 0
  esc := c.esc
  tcs := c.tcs
  bfuel := c.bfuel
  tails := [[]]
  table := .leaf
  glider := .leaf
  nodes := .leaf

/-- `o` is in `t`, at its code; unless it is a halt, with a bound at least
    `d`. -/
def memW (o : Outcome m n) (d : Option Int) (t : WOuts m n) : Bool :=
  match t.find? (ocode c.dfa.nc c.cap o) with
  | some e => decide (e.1 = o) && (o.isNone || WalkW.wle d e.2)
  | none => false

omit [NeZero n] in
theorem memW_spec {o : Outcome m n} {d : Option Int} {t : WOuts m n} (h : memW c o d t = true) :
    ∃ d', (o, d') ∈ t.toList ∧ (o.isNone = true ∨ WalkW.wle d d' = true) := by
  unfold memW at h
  split at h
  · rename_i e he
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    exact ⟨e.2, by rw [← h1]; exact BT.find?_mem _ _ _ he, h2⟩
  · exact absurd h Bool.false_ne_true

/-- The outcomes the table gives at a key's code. -/
def get (q : Fin m) (a : AW n) : WOuts m n :=
  match c.table.find? (acode c.dfa.nc q a) with
  | some e => e.2.2
  | none => .leaf

/-- The key is in the table, at its code. -/
def has (q : Fin m) (a : AW n) : Bool :=
  match c.table.find? (acode c.dfa.nc q a) with
  | some e => decide (e.1 = q) && decide (e.2.1 = a)
  | none => false

/-- The potential of a full key; `0` for a key the certificate leaves out. -/
def potAt (q : Fin m) (a : AW n) : Nat :=
  match c.pot.find? (acode c.dfa.nc q a) with
  | some e => cond (decide (e.1 = q) && decide (e.2.1 = a)) e.2.2 0
  | none => 0

/-- The stratum of a full key; `0` for a key the certificate leaves out. -/
def rkAt (q : Fin m) (a : AW n) : Nat :=
  match c.rk.find? (acode c.dfa.nc q a) with
  | some e => cond (decide (e.1 = q) && decide (e.2.1 = a)) e.2.2 0
  | none => 0

/-- A class of tails: the blank word's, or one the certificate lists. -/
def inR (l : Nat) : Bool := l == 0 || c.tl.contains l

/-- The number of cells before the longest tail at the end of `L`. -/
def vlen : List (Fin n) → Nat
  | [] => 0
  | x :: u => if inR c (c.dfa.cls (x :: u)) then 0 else vlen u + 1

/-- The abstract cell process: how a visit in state `q` onto a cell holding
    `x`, with a word below that `a` describes and that has grown by at most
    `g`, comes back, given the outcomes the table holds for the visits one
    cell further on. A come-back carries the growth of the word below, and a
    bound on how the weight past its prefix changed: the bounds of the
    sub-visits, and what the step right moves past the prefix (`cutW`). -/
def proc : Nat → Fin m → Fin n → AW n → Nat → List (Outcome m n × Option Int)
  | 0, _, _, _, _ => []
  | f + 1, q, x, a, g =>
    match M.trans q x with
    | .halt => [(none, none)]
    | .step w .R q2 => [(some (q2, consA c.dfa c.K w a, g), some (cutW c.dfa c.wt c.K w a))]
    | .step w .L q2 => (get c q2 a).toList.flatMap fun od =>
        match od.1 with
        | none => [(none, none)]
        | some (r, a', g') => (proc f r w a' (gadd c.cap g g')).map fun e => (e.1, WalkW.wadd od.2 e.2)

/-- The keys `proc` looks up are in the table. -/
def refs : Nat → Fin m → Fin n → AW n → Bool
  | 0, _, _, _ => false
  | f + 1, q, x, a =>
    match M.trans q x with
    | .step w .L q2 => has c q2 a && (get c q2 a).toList.all fun od =>
        match od.1 with
        | none => true
        | some (r, a', _) => refs f r w a'
    | _ => true

/-- `a` describes one word up to blanks, of extent at most `sim`: a key whose
    visits are simulated. With `sim = 0`, the blank word's. -/
def isSimA (a : AW n) : Bool := decide (a.2 = 0) && decide (ext a.1 ≤ c.sim)

/-- The measure part of `edgeOK`: a smaller `ext * B + pot`. -/
def muOK (v l : Nat) (q2 : Fin m) (g : Nat) (f : AW n) : Bool :=
  (decide (g < c.cap) && decide (potAt c q2 f + g * c.B < v + c.B)) ||
    (decide (f.2 = 0) && decide (ext f.1 * c.B + potAt c q2 f < l * c.B + v))

/-- A sub-visit from `q2` after growth `g`, on a word with full key `f` and a
    weight at most `dl` more than the visit's, comes before a visit of
    stratum `k` with potential `v` on a word of extent at least `l`: in a
    lower stratum, or in the same or a lower one with a smaller measure. With
    `wv` the measure weighs the word first. -/
def edgeOK (k v l : Nat) (q2 : Fin m) (g : Nat) (dl : Option Int) (f : AW n) : Bool :=
  isSimA c f || decide (rkAt c q2 f < k) || (decide (rkAt c q2 f ≤ k) &&
    ((c.wv && WalkW.wle dl (some (-1))) ||
      ((!c.wv || WalkW.wle dl (some 0)) && muOK c v l q2 g f)))

/-- The bound on the weight of a word `a` describes against that of the
    visit's word, from a bound `z` on the weight past `a`'s prefix against
    the visit's past its key's, which weighs `mf`. -/
def wdl (a : AW n) (mf : Int) : Option Int → Option Int
  | none => none
  | some z => some ((muFrom c.dfa c.wt a.1 a.2 : Int) + z - mf)

/-- `refs`, and every sub-visit is on a tail and comes before the visit of
    stratum `k` with potential `v` on a word of extent at least `l`, whose
    key's prefix weighs `mf`; `z` bounds the weight past the prefix of the
    word below against the visit's. -/
def trefs (k v l : Nat) (mf : Int) : Nat → Fin m → Fin n → AW n → Nat → Option Int → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, q, x, a, g, z =>
    match M.trans q x with
    | .step w .L q2 => has c q2 a && inR c (clsA c.dfa a) &&
        refine c.dfa c.K (edgeOK c k v l q2 g (wdl c a mf z)) a &&
        (get c q2 a).toList.all fun od =>
          match od.1 with
          | none => true
          | some (r, a', g') => trefs k v l mf f r w a' (gadd c.cap g g') (WalkW.wadd z od.2)
    | _ => true

/-! ## The checks -/

/-- The growth bound of a come-back of the visit on a word `A` describes,
    from the cell process on its first cell `x` over `a0`: exact for exact
    words, otherwise the growth of the word below, and one more if the word
    may have been blank. -/
def wgrow (A : AW n) (x : Fin n) (a0 : AW n) : Outcome m n → Outcome m n
  | none => none
  | some (r, A', g) => some (r, A',
      if decide (A.2 = 0) && decide (A'.2 = 0) then min c.cap (ext A'.1 - ext A.1)
      else min c.cap (g + cond (decide (x = blank n) && isBlankA a0) 1 0))

/-- A key that does not describe the blank word is closed: the keys its cell
    processes look up are in the table, and its outcomes contain what they
    compute. -/
def keyOK (q : Fin m) (A : AW n) : Bool :=
  isBlankA A || (headsA c.dfa A).all fun xa => refs M c c.fuel q xa.1 xa.2 &&
    (proc M c c.fuel q xa.1 xa.2 0).all fun od =>
      memW c (wgrow c A xa.1 xa.2 od.1) (WalkW.wadd (some (hw c.wt A xa.1 xa.2)) od.2) (get c q A)

def tableOK : Bool := c.table.toList.all fun e => keyOK M c e.1 e.2.1

/-- The visit from `q` on the blank word: it ends, and the table covers how,
    at every key that describes the blank word. -/
def blankAt (q : Fin m) : Bool :=
  match Walk.bsim M c.toWalk c.bfuel q ⟨[], blank n, []⟩ with
  | .fail => false
  | .esc => true
  | .halt => c.table.toList.all fun e =>
      !(decide (e.1 = q) && ma c.dfa e.2.1 []) || memW c none none (get c q e.2.1)
  | .back r w => c.table.toList.all fun e =>
      !(decide (e.1 = q) && ma c.dfa e.2.1 []) || (get c q e.2.1).toList.any fun od =>
        match od.1 with
        | some (r', a, g) => decide (r' = r) && ma c.dfa a w && (decide (c.cap ≤ g) || decide (ext w ≤ g)) &&
            WalkW.okB (muW c.dfa c.wt (w.drop a.1.length)) 0 od.2
        | none => false

def blankOK : Bool := (List.finRange m).all fun q => !entL M q || blankAt M c q

/-- The visit from `q` on the word `p`, simulated: it ends, and the table
    covers how, at every key that describes `p`. -/
def simAt (q : Fin m) (p : List (Fin n)) : Bool :=
  match Walk.bsim M c.toWalk c.bfuel q ⟨p.tail, p.headD (blank n), []⟩ with
  | .fail => false
  | .esc => true
  | .halt => c.table.toList.all fun e =>
      !(decide (e.1 = q) && ma c.dfa e.2.1 p) || memW c none none (get c q e.2.1)
  | .back r w => c.table.toList.all fun e =>
      !(decide (e.1 = q) && ma c.dfa e.2.1 p) || (get c q e.2.1).toList.any fun od =>
        match od.1 with
        | some (r', a, g) => decide (r' = r) && ma c.dfa a w &&
            (decide (c.cap ≤ g) || decide (ext w ≤ ext p + g)) &&
            WalkW.okB (muW c.dfa c.wt (w.drop a.1.length)) (muW c.dfa c.wt (p.drop e.2.1.1.length)) od.2
        | none => false

/-- The visit from `q` on a tail with full key `f` ends: the cell processes of
    its first cell make sub-visits on tails that come before it only. -/
def keyT (q : Fin m) (f : AW n) : Bool :=
  (headsA c.dfa f).all fun xa => trefs M c (rkAt c q f) (potAt c q f) (lo f)
    (muFrom c.dfa c.wt f.1 f.2) c.fuel q xa.1 xa.2 0 (some (hw c.wt f xa.1 xa.2))

/-- The full key of a word of extent at most `sim` is simulated (`simAt`);
    every other full key of a tail meets `keyT`. -/
def keyV (q : Fin m) (f : AW n) : Bool := cond (isSimA c f) (simAt M c q f.1) (keyT M c q f)

/-- Every full key of a nonblank tail, in every state a move to the left
    enters. -/
def vOK : Bool := (List.finRange m).all fun q => !entL M q ||
  (List.range c.dfa.nc).all fun l => decide (l = 0) || !inR c l || allRef c.dfa (keyV M c q) c.K [] l

/-- The tails are closed under taking the tail. -/
def rOK : Bool := (List.range c.dfa.nc).all fun l => (List.finRange n).all fun x =>
  !inR c (c.dfa.step l x) || inR c l

/-- A visit on a tail leaves a tail. -/
def closedOK : Bool := c.table.toList.all fun e => !inR c (clsA c.dfa e.2.1) ||
  e.2.2.toList.all fun od =>
    match od.1 with
    | none => true
    | some (_, a, _) => inR c (clsA c.dfa a)

/-- Every cell process, read through the table, ends within the fuel. -/
def procOK : Bool :=
  (List.finRange m).all fun q => (List.finRange n).all fun x =>
    (List.range c.dfa.nc).all fun l => refs M c c.fuel q x ([], l)

def inG (q : Fin m) (a : AW n) : Bool :=
  match c.glider.find? (acode c.dfa.nc q a) with
  | some g => decide (g.1 = q) && decide (g.2 = a)
  | none => false

/-- From the glider, the walk over blanks neither halts nor leaves it. -/
def gliderOK : Bool :=
  c.glider.toList.all fun g => refs M c c.fuel g.1 (blank n) g.2 &&
    (proc M c c.fuel g.1 (blank n) g.2 0).all fun od =>
      match od.1 with
      | none => false
      | some (r, a, _) => inG c r a

/-- The level and potential of a walk node. -/
def nodeAt (q : Fin m) (a : AW n) : Option (Nat × Nat) :=
  match c.nodes.find? (acode c.dfa.nc q a) with
  | some e => cond (decide (e.1 = q) && decide (e.2.1 = a)) (some e.2.2) none
  | none => none

/-- A step of the walk from a node of level `l` and potential `φ` to `(r, a)`
    with bound `d`: into the glider, down a level, or along the level with
    `scale * weight + potential` falling. -/
def stepOK (l φ : Nat) (r : Fin m) (a : AW n) (d : Option Int) : Bool :=
  inG c r a || match nodeAt c r a with
    | some (l', φ') => decide (l' < l) || (decide (l' = l) && match d with
        | some d => decide ((φ' : Int) + c.scale * d < φ)
        | none => false)
    | none => false

/-- Each step of the walk from a node is one `stepOK` allows. -/
def nodesOK : Bool :=
  c.nodes.toList.all fun e => refs M c c.fuel e.1 (blank n) e.2.1 &&
    (proc M c c.fuel e.1 (blank n) e.2.1 0).all fun od =>
      match od.1 with
      | none => true
      | some (r, a, _) => stepOK c e.2.2.1 e.2.2.2 r a od.2

/-- The walk over blanks starts at a node: an empty prefix of any class, in
    every state a move to the right enters. -/
def startOK : Bool :=
  (List.finRange m).all fun q => !entR M q || (List.range c.dfa.nc).all fun l =>
    inG c q ([], l) || (nodeAt c q ([], l)).isSome

def checkL : Bool :=
  Walk.escOK M c.toWalk && procOK M c && blankOK M c && tableOK M c && vOK M c &&
    gliderOK M c && nodesOK M c && startOK M c && rOK c && closedOK c

/-! ## Specs of the lookups -/

omit [NeZero n] in
theorem has_spec {q : Fin m} {a : AW n} (h : has c q a = true) :
    ∃ e ∈ c.table.toList, e.1 = q ∧ e.2.1 = a ∧ get c q a = e.2.2 := by
  unfold has at h
  unfold get
  split at h
  · rename_i e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨e, BT.find?_mem _ _ _ he, h.1, h.2, rfl⟩
  · exact absurd h Bool.false_ne_true

theorem pos_of_not_isBlankA {D : DFA} {a : AW n} {L : List (Fin n)} (hm : ma D a L = true)
    (hb : isBlankA a = false) : 0 < ext L := by
  obtain ⟨p, e⟩ := a
  cases e with
  | succ l => have := lt_ext_of_ma_succ hm; omega
  | zero =>
    simp only [isBlankA, decide_eq_false_iff_not] at hb
    rw [ext_of_ma_zero hm]
    omega

theorem isBlankA_false {D : DFA} {a : AW n} {L : List (Fin n)} (hm : ma D a L = true) (hL : 0 < ext L) :
    isBlankA a = false := by
  cases hb : isBlankA a with
  | false => rfl
  | true => have := ext_of_isBlankA hm hb; omega

/-! ## How a visit ends -/

/-- The run from `s` reaches an escape. -/
def Esc (s : Config m n) : Prop :=
  ∃ q' t', Reaches M s (.running q' t') ∧ Walk.escB c.toWalk q' t' = true

/-- How the run from `s`, a visit with `R` on its right, ends: it escapes;
    or it halts, and `H` holds; or it comes back onto `R`, in a state a move
    to the right enters, leaving a word of which `B` holds. -/
def Lands (s : Config m n) (R : List (Fin n)) (H : Prop) (B : Fin m → List (Fin n) → Prop) :
    Prop :=
  Esc M c s ∨ ((∃ t', Reaches M s (.halted t')) ∧ H) ∨
    (∃ r L', Reaches M s (.running r (Tape.atR L' R)) ∧ entR M r = true ∧ B r L')

/-- `Lands`, coming back after at least one step. -/
def LandsC (s : Config m n) (R : List (Fin n)) (H : Prop) (B : Fin m → List (Fin n) → Prop) :
    Prop :=
  Esc M c s ∨ ((∃ t', Reaches M s (.halted t')) ∧ H) ∨
    (∃ r L' j, run M (j + 1) s = .running r (Tape.atR L' R) ∧ entR M r = true ∧ B r L')

/-- The table covers a halt of the visit from `q` on `L`. -/
def CovH (q : Fin m) (L : List (Fin n)) : Prop :=
  ∀ A, has c q A = true → ma c.dfa A L = true → ∃ d, (none, d) ∈ (get c q A).toList

/-- The weight bound of an outcome on `A'` and `L'` against a key `A` on `L`. -/
def WB (A : AW n) (L : List (Fin n)) (A' : AW n) (L' : List (Fin n)) (d : Option Int) : Prop :=
  WalkW.Ok (muW c.dfa c.wt (L'.drop A'.1.length)) (muW c.dfa c.wt (L.drop A.1.length)) d

/-- The table covers the visit from `q` on `L` coming back in `r` and
    leaving `L'`. -/
def CovB (q : Fin m) (L : List (Fin n)) (r : Fin m) (L' : List (Fin n)) : Prop :=
  ∀ A, has c q A = true → ma c.dfa A L = true →
    ∃ A' g d, (some (r, A', g), d) ∈ (get c q A).toList ∧ ma c.dfa A' L' = true ∧
      GB c.cap g (ext L') (ext L) ∧ WB c A L A' L' d

/-- The visit from `q` on `L` ends, as the table says. -/
def VisitAt (q : Fin m) (L : List (Fin n)) : Prop :=
  ∀ R, Lands M c (.running q (Tape.atL L R)) R (CovH c q L) (CovB c q L)

/-- The cell process covers a halt from `q` on `x` with `L` below. -/
def PH (f : Nat) (q : Fin m) (x : Fin n) (L : List (Fin n)) : Prop :=
  ∀ a g, ma c.dfa a L = true → refs M c f q x a = true → ∃ d, (none, d) ∈ proc M c f q x a g

/-- The cell process covers coming back in `r` and leaving `L'`, with the
    word below grown by no more than its bound. -/
def PB (f : Nat) (q : Fin m) (x : Fin n) (L : List (Fin n)) (r : Fin m) (L' : List (Fin n)) :
    Prop :=
  ∀ a g b, ma c.dfa a L = true → refs M c f q x a = true → GB c.cap g (ext L) b →
    ∃ a' g' d, (some (r, a', g'), d) ∈ proc M c f q x a g ∧ ma c.dfa a' L' = true ∧
      GB c.cap g' (ext L'.tail) b ∧ WB c a L a' L' d

variable {M c}

theorem Esc.pre {s s' : Config m n} (h : Reaches M s s') (h' : Esc M c s') : Esc M c s := by
  obtain ⟨q', t', h1, h2⟩ := h'
  exact ⟨q', t', h.trans h1, h2⟩

theorem LandsC.pre {s s' : Config m n} {R : List (Fin n)} {H : Prop}
    {B : Fin m → List (Fin n) → Prop} (h : Reaches M s s') (h' : LandsC M c s' R H B) :
    LandsC M c s R H B := by
  rcases h' with h1 | ⟨⟨t', h1⟩, h2⟩ | ⟨r, L', j, h1, h2, h3⟩
  · exact Or.inl (Esc.pre h h1)
  · exact Or.inr (Or.inl ⟨⟨t', h.trans h1⟩, h2⟩)
  · obtain ⟨k, rfl⟩ := h
    refine Or.inr (Or.inr ⟨r, L', k + j, ?_, h2, h3⟩)
    rw [show k + j + 1 = k + (j + 1) by omega, run_add, h1]

theorem LandsC.mono {s : Config m n} {R : List (Fin n)} {H H' : Prop}
    {B B' : Fin m → List (Fin n) → Prop} (h : LandsC M c s R H B) (hH : H → H')
    (hB : ∀ r L, B r L → B' r L) : LandsC M c s R H' B' := by
  rcases h with h | ⟨h1, h2⟩ | ⟨r, L, j, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h1, hH h2⟩)
  · exact Or.inr (Or.inr ⟨r, L, j, h1, h2, hB _ _ h3⟩)

theorem LandsC.lands {s : Config m n} {R : List (Fin n)} {H : Prop}
    {B : Fin m → List (Fin n) → Prop} (h : LandsC M c s R H B) : Lands M c s R H B := by
  rcases h with h | h | ⟨r, L, j, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨r, L, ⟨j + 1, h1⟩, h2, h3⟩)

theorem Lands.mono {s : Config m n} {R : List (Fin n)} {H : Prop}
    {B B' : Fin m → List (Fin n) → Prop} (h : Lands M c s R H B)
    (hB : ∀ r L, B r L → B' r L) : Lands M c s R H B' := by
  rcases h with h | h | ⟨r, L, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨r, L, h1, h2, hB _ _ h3⟩)

/-! ## Cells -/

/-- A run onto a cell holding `x`, with `Lb` below, ends as the cell process
    says, given that the sub-visits it makes end: by induction on the fuel of
    `T`, a check that follows the cell process through the table (`refs`, or
    `trefs`) and holds at a word describing `Lb`, with the word's growth
    since `b0` bounded; an invariant `I` of the word below that the
    sub-visits keep holds of the word below at the end. -/
theorem cell_gen (b0 : Nat) (w0 : Int) (T : Nat → Fin m → Fin n → AW n → Nat → Option Int → Bool)
    (I : List (Fin n) → Prop)
    (h0 : ∀ q x a g z, T 0 q x a g z = false)
    (hs : ∀ f q x a g z w q2, M.trans q x = .step w .L q2 → T (f + 1) q x a g z = true →
      has c q2 a = true ∧ ∀ r a' g' d, (some (r, a', g'), d) ∈ (get c q2 a).toList →
        T f r w a' (gadd c.cap g g') (WalkW.wadd z d) = true)
    (hsub : ∀ f q x a g z w q2 Lb, M.trans q x = .step w .L q2 → T (f + 1) q x a g z = true →
      ma c.dfa a Lb = true → GB c.cap g (ext Lb) b0 →
      WalkW.Ok (muW c.dfa c.wt (Lb.drop a.1.length)) w0 z → I Lb → ∀ R,
        Lands M c (.running q2 (Tape.atL Lb R)) R (CovH c q2 Lb)
          (fun r L' => CovB c q2 Lb r L' ∧ I L')) :
    ∀ f q x Lb R, I Lb →
      (∃ a0 g0 z0, ma c.dfa a0 Lb = true ∧ GB c.cap g0 (ext Lb) b0 ∧
        WalkW.Ok (muW c.dfa c.wt (Lb.drop a0.1.length)) w0 z0 ∧ T f q x a0 g0 z0 = true) →
      LandsC M c (.running q ⟨Lb, x, R⟩) R (PH M c f q x Lb)
        (fun r L' => PB M c f q x Lb r L' ∧ I L'.tail)
  | 0, q, x, _, _, _, ⟨a0, g0, z0, _, _, _, h⟩ => by
    rw [h0 q x a0 g0 z0] at h; exact absurd h Bool.false_ne_true
  | f + 1, q, x, Lb, R, hI, ⟨a0, g0, z0, hm0, hg0, hz0, hT⟩ => by
    cases hT' : M.trans q x with
    | halt =>
      refine Or.inr (Or.inl ⟨⟨_, Reaches.of_step (step_halt hT' _ _)⟩, fun a g _ _ => ⟨none, ?_⟩⟩)
      simp [proc, hT']
    | step w d q2 =>
      cases d with
      | R =>
        refine Or.inr (Or.inr ⟨q2, w :: Lb, 0, step_right hT' _ _, entR_of hT',
          ⟨fun a g b hm _ hg => ⟨consA c.dfa c.K w a, g, some (cutW c.dfa c.wt c.K w a),
            by simp [proc, hT'], ma_consA c.K w hm, hg, ?_⟩, hI⟩⟩)
        simp only [WB, WalkW.Ok]
        rw [cut_spec c.K w hm]
        push_cast
        omega
      | L =>
        have s1 := Reaches.of_step (step_left (M := M) hT' Lb R)
        obtain ⟨hh0, hrec⟩ := hs f q x a0 g0 z0 w q2 hT' hT
        rcases hsub f q x a0 g0 z0 w q2 Lb hT' hT hm0 hg0 hz0 hI (w :: R) with he | ⟨⟨t', hh⟩, hc⟩ |
            ⟨r, L1, hr, _, hc, hI1⟩
        · exact Or.inl (Esc.pre s1 he)
        · refine Or.inr (Or.inl ⟨⟨t', s1.trans hh⟩, fun a g hm hrefs => ?_⟩)
          simp only [refs, hT', Bool.and_eq_true] at hrefs
          obtain ⟨d0, hd0⟩ := hc a hrefs.1 hm
          refine ⟨none, ?_⟩
          simp only [proc, hT', List.mem_flatMap]
          exact ⟨(none, d0), hd0, List.mem_singleton_self _⟩
        · obtain ⟨A1, g1, d1, hm1, hA1, hg1, hw1⟩ := hc a0 hh0 hm0
          have ih := cell_gen b0 w0 T I h0 hs hsub f r w L1 R hI1
            ⟨A1, gadd c.cap g0 g1, WalkW.wadd z0 d1, hA1, hg0.add hg1, WalkW.Ok.trans hz0 hw1,
              hrec r A1 g1 d1 hm1⟩
          refine LandsC.pre (s1.trans hr) (LandsC.mono ih ?_ ?_)
          · intro hph a g hm hrefs
            simp only [refs, hT', Bool.and_eq_true, List.all_eq_true] at hrefs
            obtain ⟨A', g', d', hm', hA', -, -⟩ := hc a hrefs.1 hm
            obtain ⟨d2, hd2⟩ := hph A' (gadd c.cap g g') hA' (hrefs.2 _ hm')
            refine ⟨WalkW.wadd d' d2, ?_⟩
            simp only [proc, hT', List.mem_flatMap]
            exact ⟨(some (r, A', g'), d'), hm', List.mem_map.mpr ⟨(none, d2), hd2, rfl⟩⟩
          · rintro r' L' ⟨hpb, hI'⟩
            refine ⟨fun a g b hm hrefs hg => ?_, hI'⟩
            simp only [refs, hT', Bool.and_eq_true, List.all_eq_true] at hrefs
            obtain ⟨A', g', d', hm', hA', hg', hw'⟩ := hc a hrefs.1 hm
            obtain ⟨a'', g'', d'', hm'', hA'', hg'', hw''⟩ :=
              hpb A' (gadd c.cap g g') b hA' (hrefs.2 _ hm') (hg.add hg')
            simp only [proc, hT', List.mem_flatMap]
            exact ⟨a'', g'', WalkW.wadd d' d'', ⟨(some (r, A', g'), d'), hm',
              List.mem_map.mpr ⟨(some (r', a'', g''), d''), hm'', rfl⟩⟩, hA'', hg'',
              WalkW.Ok.trans hw' hw''⟩

/-! ## Visits -/

/-- What `checkL` checks, one by one. -/
structure Spec (M : TM m n) (c : Cert m n) : Prop where
  esc : Walk.escOK M c.toWalk = true
  proc : procOK M c = true
  blank : blankOK M c = true
  table : tableOK M c = true
  v : vOK M c = true
  glider : gliderOK M c = true
  nodes : nodesOK M c = true
  start : startOK M c = true
  r : rOK c = true
  closed : closedOK c = true

theorem checkL_spec (h : checkL M c = true) : Spec M c := by
  simp only [checkL, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- Visits on the blank word end as the table says: by the kernel's
    simulation. -/
theorem blank_visit (h : checkL M c = true) {q : Fin m} (hq : entL M q = true)
    {L : List (Fin n)} (hL : ext L = 0) : VisitAt M c q L := by
  intro R
  have hb := List.all_eq_true.mp (checkL_spec h).blank q (List.mem_finRange q)
  simp only [hq, Bool.not_true, Bool.false_or] at hb
  have hez : ez [] L = true := ez_nil_of_ext hL
  have hspec := Walk.bsim_spec (M := M) (c := c.toWalk) c.bfuel q ⟨[], blank n, []⟩ L.tail R
    (Walk.ez_nil_tail hez)
  have htape : Tape.atL L R = ⟨L.tail, blank n, [] ++ R⟩ := by
    simp only [Tape.atL, List.nil_append, headD_eq_cell, ez_nil hez 0]
  have hma : ∀ A : AW n, ma c.dfa A [] = ma c.dfa A L := fun A => ma_ez hez
  rw [htape]
  unfold blankAt at hb
  generalize Walk.bsim M c.toWalk c.bfuel q ⟨[], blank n, []⟩ = b at hb hspec
  cases b with
  | fail => exact absurd hb Bool.false_ne_true
  | esc => exact Or.inl hspec
  | halt =>
    refine Or.inr (Or.inl ⟨hspec, fun A hA hm => ?_⟩)
    obtain ⟨e, he, rfl, rfl, -⟩ := has_spec c hA
    have h1 := List.all_eq_true.mp hb e he
    rw [hma, hm] at h1
    simp only [decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at h1
    obtain ⟨d', hd', -⟩ := memW_spec c h1
    exact ⟨d', hd'⟩
  | back r w =>
    obtain ⟨w', hw, hreach, hent⟩ := hspec
    refine Or.inr (Or.inr ⟨r, w', hreach, hent, fun A hA hm => ?_⟩)
    obtain ⟨e, he, rfl, rfl, -⟩ := has_spec c hA
    have h1 := List.all_eq_true.mp hb e he
    rw [hma, hm] at h1
    simp only [decide_true, Bool.and_true, Bool.not_true, Bool.false_or,
      List.any_eq_true] at h1
    obtain ⟨⟨o, d⟩, ho, h2⟩ := h1
    dsimp only at h2
    match o, ho, h2 with
    | some (r', a, g), ho, h2 =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
      obtain ⟨⟨⟨rfl, h3⟩, h4⟩, h5⟩ := h2
      refine ⟨a, g, d, ho, by rw [← ma_ez hw]; exact h3, fun hg => ?_, ?_⟩
      · rw [← ext_ez hw, hL]
        omega
      · have h6 := WalkW.ok_of_okB h5
        have h7 : ext (L.drop e.2.1.1.length) = 0 := by
          rcases Nat.eq_zero_or_pos (ext (L.drop e.2.1.1.length)) with h | h
          · exact h
          · have := ext_drop_pos.1 h; omega
        unfold WB
        rw [← muW_drop_ez hw, muW_of_ext h7]
        exact h6

/-- Visits on a word `p` describes up to blanks end as the table says, when
    `simAt` passes on `p`: by the kernel's simulation. -/
theorem word_visit {q : Fin m} {p L : List (Fin n)} (hez : ez p L = true)
    (hb : simAt M c q p = true) : VisitAt M c q L := by
  intro R
  have hspec := Walk.bsim_spec (M := M) (c := c.toWalk) c.bfuel q ⟨p.tail, p.headD (blank n), []⟩
    L.tail R (ez_tail hez)
  have htape : Tape.atL L R = ⟨L.tail, p.headD (blank n), [] ++ R⟩ := by
    simp only [Tape.atL, List.nil_append, headD_eq_cell, ez_head hez]
  have hma : ∀ A : AW n, ma c.dfa A p = ma c.dfa A L := fun A => ma_ez hez
  rw [htape]
  unfold simAt at hb
  generalize Walk.bsim M c.toWalk c.bfuel q ⟨p.tail, p.headD (blank n), []⟩ = b at hb hspec
  cases b with
  | fail => exact absurd hb Bool.false_ne_true
  | esc => exact Or.inl hspec
  | halt =>
    refine Or.inr (Or.inl ⟨hspec, fun A hA hm => ?_⟩)
    obtain ⟨e, he, rfl, rfl, -⟩ := has_spec c hA
    have h1 := List.all_eq_true.mp hb e he
    rw [hma, hm] at h1
    simp only [decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at h1
    obtain ⟨d', hd', -⟩ := memW_spec c h1
    exact ⟨d', hd'⟩
  | back r w =>
    obtain ⟨w', hw, hreach, hent⟩ := hspec
    refine Or.inr (Or.inr ⟨r, w', hreach, hent, fun A hA hm => ?_⟩)
    obtain ⟨e, he, rfl, rfl, -⟩ := has_spec c hA
    have h1 := List.all_eq_true.mp hb e he
    rw [hma, hm] at h1
    simp only [decide_true, Bool.and_true, Bool.not_true, Bool.false_or,
      List.any_eq_true] at h1
    obtain ⟨⟨o, d⟩, ho, h2⟩ := h1
    dsimp only at h2
    match o, ho, h2 with
    | some (r', a, g), ho, h2 =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
      obtain ⟨⟨⟨rfl, h3⟩, h4⟩, h5⟩ := h2
      refine ⟨a, g, d, ho, by rw [← ma_ez hw]; exact h3, fun hg => ?_, ?_⟩
      · rw [← ext_ez hw, ← ext_ez hez]
        omega
      · have h6 := WalkW.ok_of_okB h5
        unfold WB
        rw [← muW_drop_ez hw, ← muW_drop_ez hez]
        exact h6

/-- A visit on a tail whose full key is simulated ends as the table says. -/
theorem sim_case (h : checkL M c = true) {q : Fin m} (hq : entL M q = true) {L : List (Fin n)}
    (hL : 0 < ext L) (hR : inR c (c.dfa.cls L) = true)
    (hs : isSimA c (full c.dfa c.K L) = true) : VisitAt M c q L := by
  have hv := List.all_eq_true.mp (checkL_spec h).v q (List.mem_finRange q)
  simp only [hq, Bool.not_true, Bool.false_or] at hv
  have hc0 : c.dfa.cls L ≠ 0 := DFA.cls_pos.2 hL
  have hv2 := List.all_eq_true.mp hv (c.dfa.cls L) (List.mem_range.mpr (DFA.cls_lt L))
  simp only [hc0, hR, decide_false, Bool.not_true, Bool.false_or] at hv2
  have hk : keyV M c q (full c.dfa c.K L) = true :=
    allRef_spec c.K [] L (c.dfa.cls L) (by simp) (by simp [pre]) (by simp) hc0 hv2
  have hf := ma_full (D := c.dfa) c.K L
  unfold keyV at hk
  rw [hs] at hk
  generalize full c.dfa c.K L = F at hf hs hk
  obtain ⟨p, e⟩ := F
  simp only [isSimA, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨he, -⟩ := hs
  subst he
  exact word_visit hf hk

/-- The growth of a word whose first cell's process comes back with the word
    below grown by at most `g`. -/
theorem wgrow_GB {A a0 a' : AW n} {L L' : List (Fin n)} {g : Nat} (hA : ma c.dfa A L = true)
    (ha0 : ma c.dfa a0 L.tail = true) (ha' : ma c.dfa a' L' = true)
    (hg : GB c.cap g (ext L'.tail) (ext L.tail)) :
    GB c.cap (if decide (A.2 = 0) && decide (a'.2 = 0) then min c.cap (ext a'.1 - ext A.1)
      else min c.cap (g + cond (decide (cell L 0 = blank n) && isBlankA a0) 1 0)) (ext L') (ext L) := by
  intro hlt
  split at hlt
  · rename_i he
    rw [if_pos he]
    obtain ⟨p, e⟩ := A
    obtain ⟨p', e'⟩ := a'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [ext_of_ma_zero hA, ext_of_ma_zero ha']
    simp only at hlt ⊢
    omega
  · rename_i he
    rw [if_neg he]
    have h1 := ext_le_tail L'
    have h2 := ext_tail_le L
    cases hd : (decide (cell L 0 = blank n) && isBlankA a0) with
    | true =>
      simp only [cond_true] at hlt ⊢
      have := hg (by omega)
      omega
    | false =>
      simp only [cond_false, Nat.add_zero] at hlt ⊢
      have := hg (by omega)
      have hpos : 0 < ext L := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hd
        rcases hd with hx | hx
        · exact lt_ext_of_cell L 0 hx
        · have := pos_of_not_isBlankA ha0 hx
          omega
      have := ext_tail_pos hpos
      omega

/-- The measure of the visit from `q` on `L`. -/
def mu (c : Cert m n) (q : Fin m) (L : List (Fin n)) : Nat :=
  ext L * c.B + potAt c q (full c.dfa c.K L)

/-- The weight the measure of visits puts first: the word's with `wv`, else
    none. -/
def wm (c : Cert m n) (L : List (Fin n)) : Nat :=
  if c.wv then muW c.dfa c.wt L else 0

theorem trefs_step {k v l : Nat} {mf : Int} {f : Nat} {q : Fin m} {x : Fin n} {a : AW n}
    {g : Nat} {z : Option Int} {w : Fin n} {q2 : Fin m} (hT : M.trans q x = .step w .L q2)
    (h : trefs M c k v l mf (f + 1) q x a g z = true) :
    has c q2 a = true ∧ inR c (clsA c.dfa a) = true ∧
      refine c.dfa c.K (edgeOK c k v l q2 g (wdl c a mf z)) a = true ∧
      ∀ r a' g' d, (some (r, a', g'), d) ∈ (get c q2 a).toList →
        trefs M c k v l mf f r w a' (gadd c.cap g g') (WalkW.wadd z d) = true := by
  simp only [trefs, hT, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, fun r a' g' d hm => h.2 _ hm⟩

/-- `wdl` bounds the weight of the word below against the visit's word. -/
theorem wdl_spec {a : AW n} {Lb L : List (Fin n)} {mf w0 : Int} {z : Option Int}
    (hm : ma c.dfa a Lb = true) (hz : WalkW.Ok (muW c.dfa c.wt (Lb.drop a.1.length)) w0 z)
    (hL : (muW c.dfa c.wt L : Int) = mf + w0) :
    WalkW.Ok (muW c.dfa c.wt Lb) (muW c.dfa c.wt L) (wdl c a mf z) := by
  cases z with
  | none => trivial
  | some z =>
    simp only [wdl, WalkW.Ok] at hz ⊢
    rw [muW_ma hm]
    push_cast
    omega

omit [NeZero n] in
theorem refs_step {f : Nat} {q : Fin m} {x : Fin n} {a : AW n} {w : Fin n}
    {q2 : Fin m} (hT : M.trans q x = .step w .L q2) (h : refs M c (f + 1) q x a = true) :
    has c q2 a = true ∧ ∀ r a' g' d, (some (r, a', g'), d) ∈ (get c q2 a).toList →
        refs M c f r w a' = true := by
  simp only [refs, hT, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1, fun r a' g' d hm => h.2 _ hm⟩

/-- A sub-visit that the check lets through is in a lower stratum, or in the
    same or a lower one with a smaller measure. -/
theorem edge_cases {k v l g : Nat} {q2 : Fin m} {L Lb : List (Fin n)} {a : AW n}
    {dl : Option Int} (hl : l ≤ ext L) (hL : 0 < ext L) (hb : isSimA c (full c.dfa c.K Lb) = false)
    (hm : ma c.dfa a Lb = true) (hg : GB c.cap g (ext Lb) (ext L.tail))
    (hd : WalkW.Ok (muW c.dfa c.wt Lb) (muW c.dfa c.wt L) dl)
    (hr : refine c.dfa c.K (edgeOK c k v l q2 g dl) a = true) :
    rkAt c q2 (full c.dfa c.K Lb) < k ∨
      (rkAt c q2 (full c.dfa c.K Lb) ≤ k ∧ wm c Lb < wm c L) ∨
      (rkAt c q2 (full c.dfa c.K Lb) ≤ k ∧ wm c Lb ≤ wm c L ∧ mu c q2 Lb < ext L * c.B + v) := by
  have he := refine_spec hm hr
  simp only [edgeOK, muOK, hb, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at he
  rcases he with hlt | ⟨hle, ⟨hv, hw⟩ | ⟨hw, he⟩⟩
  · exact Or.inl hlt
  · have h1 := WalkW.Ok.mono hd hw
    simp only [WalkW.Ok] at h1
    refine Or.inr (Or.inl ⟨hle, ?_⟩)
    simp only [wm, hv, if_true]
    omega
  refine Or.inr (Or.inr ⟨hle, ?_, ?_⟩)
  · unfold wm
    cases hv : c.wv
    · exact Nat.le_refl _
    · rw [hv] at hw
      have h1 := WalkW.Ok.mono hd (by simpa using hw)
      simp only [WalkW.Ok] at h1
      simp only [if_true]
      omega
  unfold mu
  rcases he with ⟨hg1, h2⟩ | ⟨hx, h2⟩
  · have h3 := hg hg1
    have h4 : ext Lb * c.B ≤ (ext L.tail + g) * c.B := Nat.mul_le_mul_right _ h3
    rw [Nat.add_mul] at h4
    have h5 : ext L * c.B = ext L.tail * c.B + c.B := by
      rw [ext_tail_pos hL, Nat.add_mul, Nat.one_mul]
    omega
  · have hf := ma_full (D := c.dfa) c.K Lb
    generalize full c.dfa c.K Lb = f at hf hx h2
    obtain ⟨p, e⟩ := f
    simp only at hx h2
    subst hx
    rw [ext_of_ma_zero hf]
    have h4 : l * c.B ≤ ext L * c.B := Nat.mul_le_mul_right _ hl
    omega

omit [NeZero n] in
theorem inR_zero : inR c 0 = true := rfl

/-- The words a key that describes a tail describes are tails. -/
theorem inR_cls {a : AW n} {L : List (Fin n)} (hm : ma c.dfa a L = true)
    (h : inR c (clsA c.dfa a) = true) : inR c (c.dfa.cls L) = true := by
  rw [cls_ma hm]; exact h

theorem inR_tail (h : checkL M c = true) {L : List (Fin n)} (hL : inR c (c.dfa.cls L) = true) :
    inR c (c.dfa.cls L.tail) = true := by
  cases L with
  | nil => exact hL
  | cons x u =>
    have hr := List.all_eq_true.mp (List.all_eq_true.mp (checkL_spec h).r (c.dfa.cls u)
      (List.mem_range.mpr (DFA.cls_lt u))) x (List.mem_finRange x)
    simp only [DFA.cls] at hL
    simp only [hL, Bool.not_true, Bool.false_or] at hr
    exact hr

theorem vlen_le_tail (L : List (Fin n)) : vlen c L ≤ vlen c L.tail + 1 := by
  cases L with
  | nil => simp [vlen]
  | cons x u => simp only [vlen, List.tail_cons]; split <;> omega

theorem vlen_of_inR {L : List (Fin n)} (h : inR c (c.dfa.cls L) = true) : vlen c L = 0 := by
  cases L with
  | nil => rfl
  | cons x u => simp only [vlen, h, if_true]

theorem vlen_of_not_inR {L : List (Fin n)} (h : inR c (c.dfa.cls L) = false) :
    vlen c L = vlen c L.tail + 1 := by
  cases L with
  | nil => rw [show c.dfa.cls ([] : List (Fin n)) = 0 from rfl, inR_zero] at h; exact absurd h (by decide)
  | cons x u => simp only [vlen, h, Bool.false_eq_true, if_false, List.tail_cons]

/-- The visit on a tail from a key the table has comes back with a tail. -/
theorem back_inR (h : checkL M c = true) {q : Fin m} {a A' : AW n} {g : Nat} {r : Fin m}
    {d : Option Int} (ha : has c q a = true) (hR : inR c (clsA c.dfa a) = true)
    (ho : (some (r, A', g), d) ∈ (get c q a).toList) : inR c (clsA c.dfa A') = true := by
  obtain ⟨e, he, rfl, rfl, hg⟩ := has_spec c ha
  have hc := List.all_eq_true.mp (checkL_spec h).closed e he
  simp only [hR, Bool.not_true, Bool.false_or, List.all_eq_true] at hc
  rw [hg] at ho
  exact hc _ ho

/-- How the visit from `q` on a nonblank word `L` ends, from the cell process
    of its first cell over `a0`, given that the table covers it at `L`. -/
theorem cover (h : checkL M c = true) {q : Fin m} {L : List (Fin n)} (hL : 0 < ext L) {R : List (Fin n)}
    {I : List (Fin n) → Prop}
    (hc : LandsC M c (.running q ⟨L.tail, cell L 0, R⟩) R (PH M c c.fuel q (cell L 0) L.tail)
      (fun r L' => PB M c c.fuel q (cell L 0) L.tail r L' ∧ I L'.tail)) :
    Lands M c (.running q (Tape.atL L R)) R (CovH c q L) (fun r L' => CovB c q L r L' ∧ I L'.tail) := by
  have hs := checkL_spec h
  have htape : Tape.atL L R = ⟨L.tail, cell L 0, R⟩ := by
    simp only [Tape.atL, headD_eq_cell]
  rw [htape]
  refine (LandsC.mono hc (fun hph A hA hm => ?_) (fun r L' hpb => ⟨fun A hA hm => ?_, hpb.2⟩)).lands
  · obtain ⟨e, he, rfl, rfl, -⟩ := has_spec c hA
    have hk := List.all_eq_true.mp hs.table e he
    simp only [keyOK, isBlankA_false hm hL, Bool.false_or, List.all_eq_true,
      Bool.and_eq_true] at hk
    obtain ⟨a1, hmem1, hm1⟩ := headsA_spec hm
    have hk1 := hk _ hmem1
    obtain ⟨d, hd⟩ := hph a1 0 hm1 hk1.1
    obtain ⟨d', hd', -⟩ := memW_spec c (hk1.2 _ hd)
    exact ⟨d', by simpa [wgrow] using hd'⟩
  · obtain ⟨e, he, rfl, rfl, -⟩ := has_spec c hA
    have hk := List.all_eq_true.mp hs.table e he
    simp only [keyOK, isBlankA_false hm hL, Bool.false_or, List.all_eq_true,
      Bool.and_eq_true] at hk
    obtain ⟨a1, hmem1, hm1⟩ := headsA_spec hm
    have hk1 := hk _ hmem1
    obtain ⟨a', g', d, hmp, hma', hg', hw'⟩ := hpb.1 a1 0 (ext L.tail) hm1 hk1.1 GB.zero
    obtain ⟨d', hd', hle⟩ := memW_spec c (hk1.2 _ hmp)
    refine ⟨a', _, d', hd', hma', wgrow_GB hm hm1 hma' hg', ?_⟩
    rcases hle with hn | hle
    · exact absurd hn (by simp [wgrow])
    · have hs' := hw_spec (W := c.wt) hmem1 hm1
      unfold WB at hw' ⊢
      rw [hs'] at hw'
      exact (WalkW.Ok.shift _ hw').mono hle

/-- Every visit on a tail of stratum at most `ρ` ends as the table says, given
    that those of lower strata do: by induction on the measure. -/
theorem visitR_in (h : checkL M c = true) (ρ ω : Nat)
    (ih : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) < ρ → VisitAt M c q L)
    (ihw : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) ≤ ρ → wm c L < ω → VisitAt M c q L) :
    ∀ N q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) ≤ ρ → wm c L ≤ ω → mu c q L < N → VisitAt M c q L
  | 0, _, _, _, _, _, _, hN => absurd hN (Nat.not_lt_zero _)
  | N + 1, q, L, hq, hR, hρ, hω, hN => by
    by_cases hL0 : ext L = 0
    · exact blank_visit h hq hL0
    have hL : 0 < ext L := by omega
    have hs := checkL_spec h
    have hv := List.all_eq_true.mp hs.v q (List.mem_finRange q)
    simp only [hq, Bool.not_true, Bool.false_or] at hv
    have hc0 : c.dfa.cls L ≠ 0 := DFA.cls_pos.2 hL
    have hv2 := List.all_eq_true.mp hv (c.dfa.cls L) (List.mem_range.mpr (DFA.cls_lt L))
    simp only [hc0, hR, decide_false, Bool.not_true, Bool.false_or] at hv2
    have hkv : keyV M c q (full c.dfa c.K L) = true :=
      allRef_spec c.K [] L (c.dfa.cls L) (by simp) (by simp [pre]) (by simp) hc0 hv2
    by_cases hsim : isSimA c (full c.dfa c.K L) = true
    · exact sim_case h hq hL hR hsim
    have hk : keyT M c q (full c.dfa c.K L) = true := by
      unfold keyV at hkv
      rw [Bool.eq_false_iff.mpr hsim] at hkv
      exact hkv
    obtain ⟨a0, hmem, hm0⟩ := headsA_spec (ma_full (D := c.dfa) c.K L)
    have ht := List.all_eq_true.mp hk _ hmem
    simp only at ht
    intro R
    have hmL : (muW c.dfa c.wt L : Int) = (muFrom c.dfa c.wt (full c.dfa c.K L).1 (full c.dfa c.K L).2 : Int) +
        (muW c.dfa c.wt (L.drop (full c.dfa c.K L).1.length) : Int) := by
      exact_mod_cast muW_ma (W := c.wt) (ma_full (D := c.dfa) c.K L)
    have hz0 : WalkW.Ok (muW c.dfa c.wt (L.tail.drop a0.1.length))
        (muW c.dfa c.wt (L.drop (full c.dfa c.K L).1.length))
        (some (hw c.wt (full c.dfa c.K L) (cell L 0) a0)) := by
      simp only [WalkW.Ok]
      rw [hw_spec (W := c.wt) hmem hm0]
      exact Int.le_refl _
    have hc := cell_gen (ext L.tail) (muW c.dfa c.wt (L.drop (full c.dfa c.K L).1.length))
      (trefs M c (rkAt c q (full c.dfa c.K L)) (potAt c q (full c.dfa c.K L)) (lo (full c.dfa c.K L))
        (muFrom c.dfa c.wt (full c.dfa c.K L).1 (full c.dfa c.K L).2))
      (fun _ => True)
      (fun _ _ _ _ _ => rfl)
      (fun f q x a g z w q2 hT h => let t := trefs_step hT h; ⟨t.1, t.2.2.2⟩)
      (fun f q' x a g z w q2 Lb hT ht hm hg hz _ R' => by
        refine Lands.mono ?_ fun r L' h => ⟨h, trivial⟩
        by_cases hLb : ext Lb = 0
        · exact blank_visit h (entL_of hT) hLb R'
        have hRb := inR_cls hm (trefs_step hT ht).2.1
        by_cases hsb : isSimA c (full c.dfa c.K Lb) = true
        · exact sim_case h (entL_of hT) (by omega) hRb hsb R'
        have hd := wdl_spec hm hz hmL
        rcases edge_cases (lo_le (ma_full (D := c.dfa) c.K L)) hL (Bool.eq_false_iff.mpr hsb) hm hg hd
            (trefs_step hT ht).2.2.1 with hlt | ⟨hle, hwm⟩ | ⟨hle, hwm, hmu⟩
        · exact ih q2 Lb (entL_of hT) hRb (by omega) R'
        · exact ihw q2 Lb (entL_of hT) hRb (by omega) (by omega) R'
        · refine visitR_in h ρ ω ih ihw N q2 Lb (entL_of hT) hRb (by omega) (by omega) ?_ R'
          unfold mu at hN
          omega)
      c.fuel q (cell L 0) L.tail R trivial
      ⟨a0, 0, some (hw c.wt (full c.dfa c.K L) (cell L 0) a0), hm0, GB.zero, hz0, ht⟩
    exact (cover (I := fun _ => True) h hL hc).mono fun r L' h => h.1

/-- Every visit on a tail of stratum at most `ρ` and weight below `ω` ends as
    the table says, given that those of lower strata do: by induction on the
    weight. -/
theorem visitRW (h : checkL M c = true) (ρ : Nat)
    (ih : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) < ρ → VisitAt M c q L) :
    ∀ ω q L, entL M q = true → inR c (c.dfa.cls L) = true →
      rkAt c q (full c.dfa c.K L) ≤ ρ → wm c L < ω → VisitAt M c q L
  | 0, _, _, _, _, _, hω => absurd hω (Nat.not_lt_zero _)
  | ω + 1, q, L, hq, hR, hρ, hω =>
    visitR_in h ρ ω ih (visitRW h ρ ih ω) _ q L hq hR hρ (by omega) (Nat.lt_succ_self _)

/-- Every visit on a tail ends as the table says: by induction on the stratum. -/
theorem visitR (h : checkL M c = true) : ∀ ρ q L, entL M q = true → inR c (c.dfa.cls L) = true →
    rkAt c q (full c.dfa c.K L) < ρ → VisitAt M c q L
  | 0, _, _, _, _, hρ => absurd hρ (Nat.not_lt_zero _)
  | ρ + 1, q, L, hq, hR, hρ =>
    visitRW h ρ (visitR h ρ) _ q L hq hR (by omega) (Nat.lt_succ_self _)

variable (M c) in
/-- The visit from `q` on `L` ends as the table says, and leaves a word with no
    more cells before its tail. -/
def VisitV (q : Fin m) (L : List (Fin n)) : Prop :=
  ∀ R, Lands M c (.running q (Tape.atL L R)) R (CovH c q L)
    (fun r L' => CovB c q L r L' ∧ vlen c L' ≤ vlen c L)

/-- A sub-visit, through a key the table has, on a word with at most `j` cells
    before its tail leaves a word with at most `j`, given that the visits on
    words with fewer than `j` cells before their tail do. -/
theorem sub_vlen (h : checkL M c = true) {j : Nat}
    (ih : ∀ q L, entL M q = true → inR c (c.dfa.cls L) = false → vlen c L ≤ j → VisitV M c q L)
    {q2 : Fin m} {a : AW n} {Lb : List (Fin n)} (hq : entL M q2 = true) (ha : has c q2 a = true)
    (hm : ma c.dfa a Lb = true) (hj : vlen c Lb ≤ j) (R : List (Fin n)) :
    Lands M c (.running q2 (Tape.atL Lb R)) R (CovH c q2 Lb)
      (fun r L' => CovB c q2 Lb r L' ∧ vlen c L' ≤ vlen c Lb) := by
  cases hR : inR c (c.dfa.cls Lb)
  · exact ih q2 Lb hq hR hj R
  · refine (visitR h _ q2 Lb hq hR (Nat.lt_succ_self _) R).mono fun r L' hb => ⟨hb, ?_⟩
    obtain ⟨A', g, d, ho, hA', -, -⟩ := hb a ha hm
    rw [cls_ma hm] at hR
    rw [vlen_of_inR (inR_cls hA' (back_inR h ha hR ho))]
    exact Nat.zero_le _

/-- Every visit on a word that is not a tail ends as the table says: by
    induction on the cells before its tail, which no visit adds to. -/
theorem visitV (h : checkL M c = true) : ∀ j q L, entL M q = true → inR c (c.dfa.cls L) = false →
    vlen c L ≤ j → VisitV M c q L
  | j, q, L, hq, hR, hj => by
    have hv := vlen_of_not_inR hR
    have hL : 0 < ext L := by
      have : c.dfa.cls L ≠ 0 := fun h0 => by rw [h0, inR_zero] at hR; exact absurd hR (by decide)
      exact DFA.cls_pos.1 this
    have hp := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (checkL_spec h).proc q
      (List.mem_finRange q)) (cell L 0) (List.mem_finRange _)) (c.dfa.cls L.tail)
      (List.mem_range.mpr (DFA.cls_lt _))
    intro R
    have hc := cell_gen (ext L.tail) 0 (fun f q x a _ _ => refs M c f q x a)
      (fun Lb => vlen c Lb ≤ vlen c L.tail)
      (fun _ _ _ _ _ => rfl)
      (fun f q x a g z w q2 hT h => refs_step hT h)
      (fun f q' x a g z w q2 Lb hT hr hm _ _ hI R' => by
        cases j with
        | zero => exfalso; omega
        | succ j =>
          refine (sub_vlen h (visitV h j) (entL_of hT) (refs_step hT hr).1 hm (by omega) R').mono
            fun r L' hb => ⟨hb.1, Nat.le_trans hb.2 hI⟩)
      c.fuel q (cell L 0) L.tail R (Nat.le_refl _)
      ⟨([], c.dfa.cls L.tail), 0, none, ma_nil_cls _, GB.zero, trivial, hp⟩
    refine (cover (I := fun Lb => vlen c Lb ≤ vlen c L.tail) h hL hc).mono fun r L' hb => ⟨hb.1, ?_⟩
    have := vlen_le_tail (c := c) L'
    omega

theorem visit (h : checkL M c = true) {q : Fin m} (hq : entL M q = true) (L : List (Fin n)) :
    VisitAt M c q L := by
  cases hR : inR c (c.dfa.cls L)
  · intro R
    exact (visitV h _ q L hq hR (Nat.le_refl _) R).mono fun r L' h => h.1
  · exact visitR h _ q L hq hR (Nat.lt_succ_self _)

/-- A run onto any cell, with any word on its left, ends as the cell process
    says. -/
theorem cellAt (h : checkL M c = true) (q : Fin m) (x : Fin n) (L R : List (Fin n)) :
    LandsC M c (.running q ⟨L, x, R⟩) R (PH M c c.fuel q x L) (PB M c c.fuel q x L) := by
  have hp := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (checkL_spec h).proc q
    (List.mem_finRange q)) x (List.mem_finRange x)) (c.dfa.cls L) (List.mem_range.mpr (DFA.cls_lt _))
  refine LandsC.mono (cell_gen (ext L) 0 (fun f q x a _ _ => refs M c f q x a) (fun _ => True)
    (fun _ _ _ _ _ => rfl)
    (fun f q x a g z w q2 hT h => refs_step hT h)
    (fun f q x a g z w q2 Lb hT _ _ _ _ _ R' => (visit h (entL_of hT) Lb R').mono fun r L' h => ⟨h, trivial⟩)
    c.fuel q x L R trivial ⟨([], c.dfa.cls L), 0, none, ma_nil_cls _, GB.zero, trivial, hp⟩) id
    fun r L' h => h.1

/-! ## The walk -/

/-- The glider: the head on the blank past the right end, in a state and
    with a left word that the glider holds. -/
def glideB (c : Cert m n) (q : Fin m) (t : Tape n) : Bool :=
  decide (t.head = blank n) && decide (t.right = []) &&
    c.glider.toList.any fun g => decide (g.1 = q) && ma c.dfa g.2 t.left

def stopB (c : Cert m n) (q : Fin m) (t : Tape n) : Bool :=
  Walk.escB c.toWalk q t || glideB c q t

variable (M c)

/-- The run from `s` halts, escapes or meets the glider. -/
abbrev Settles (s : Config m n) : Prop := Rank.Reaches M (stopAt (stopB c)) s

variable {M c}

theorem settles_of_landsC {s : Config m n} {R : List (Fin n)} {H : Prop}
    {B : Fin m → List (Fin n) → Prop} (h : LandsC M c s R H B)
    (hb : ∀ r L', entR M r = true → B r L' → Settles M c (.running r (Tape.atR L' R))) :
    Settles M c s := by
  rcases h with ⟨q', t', h1, h2⟩ | ⟨⟨t', h1⟩, -⟩ | ⟨r, L', j, h1, h2, h3⟩
  · exact Rank.reaches_of_reaches h1 ⟨0, by simp [stopAt, stopB, h2, run]⟩
  · exact reaches_stop_of_halts _ M s (h1.halts rfl)
  · exact Rank.reaches_of_reaches ⟨j + 1, h1⟩ (hb r L' h2 h3)

omit [NeZero n] in
theorem inG_spec {q : Fin m} {a : AW n} (h : inG c q a = true) :
    ∃ g ∈ c.glider.toList, g.1 = q ∧ g.2 = a := by
  unfold inG at h
  split at h
  · rename_i g hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨g, BT.find?_mem _ _ _ hg, h⟩
  · exact absurd h Bool.false_ne_true

omit [NeZero n] in
theorem nodeAt_spec {q : Fin m} {a : AW n} {d : Nat × Nat} (h : nodeAt c q a = some d) :
    ∃ e ∈ c.nodes.toList, e.1 = q ∧ e.2.1 = a ∧ e.2.2 = d := by
  unfold nodeAt at h
  split at h
  · rename_i e he
    cases hb : (decide (e.1 = q) && decide (e.2.1 = a)) <;> rw [hb] at h
    · exact absurd h (by simp)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      simp only [cond_true, Option.some.injEq] at h
      exact ⟨e, BT.find?_mem _ _ _ he, hb.1, hb.2, h⟩
  · exact absurd h (by simp)

theorem glide_settles {q : Fin m} {a : AW n} {L : List (Fin n)} (hg : inG c q a = true)
    (hm : ma c.dfa a L = true) : Settles M c (.running q ⟨L, blank n, []⟩) := by
  refine ⟨0, ?_⟩
  obtain ⟨g, hgm, rfl, rfl⟩ := inG_spec hg
  show stopB c g.1 ⟨L, blank n, []⟩ = true
  simp only [stopB, glideB, Bool.or_eq_true, Bool.and_eq_true, decide_true, true_and,
    List.any_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨g, hgm, rfl, hm⟩

/-- Over blanks the walk meets the glider, or halts or escapes: by induction
    on the level, and along a level on `scale * weight + φ`, the weight past
    the node's prefix. -/
theorem walk_blank (h : checkL M c = true) : ∀ (l μ : Nat) (q : Fin m) (a : AW n) (L : List (Fin n))
    (l0 φ : Nat), nodeAt c q a = some (l0, φ) → l0 ≤ l →
    c.scale * muW c.dfa c.wt (L.drop a.1.length) + φ ≤ μ → ma c.dfa a L = true →
    Settles M c (.running q ⟨L, blank n, []⟩) := by
  intro l
  induction l using Nat.strongRecOn with
  | _ l ihl =>
  intro μ
  induction μ using Nat.strongRecOn with
  | _ μ ihμ =>
  intro q a L l0 φ hna hl hμ hm
  obtain ⟨e, he, rfl, rfl, he2⟩ := nodeAt_spec hna
  have hn := List.all_eq_true.mp (checkL_spec h).nodes e he
  simp only [Bool.and_eq_true, List.all_eq_true] at hn
  refine settles_of_landsC (cellAt h e.1 (blank n) L []) fun r L' _ hpb => ?_
  obtain ⟨a', g', d, hmp, hma', -, hok⟩ := hpb e.2.1 0 (ext L) hm hn.1 GB.zero
  have hst : stepOK c e.2.2.1 e.2.2.2 r a' d = true := by
    have := hn.2 _ hmp
    simpa using this
  rw [he2] at hst
  unfold stepOK at hst
  simp only [Bool.or_eq_true] at hst
  rcases hst with hg | hst
  · exact glide_settles hg hma'
  · cases hnb : nodeAt c r a' with
    | none => rw [hnb] at hst; exact absurd hst (by simp)
    | some e' =>
      obtain ⟨l', φ'⟩ := e'
      rw [hnb] at hst
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hst
      rcases hst with hlt | ⟨rfl, hd⟩
      · exact ihl l' (by omega) _ r a' L' l' φ' hnb (Nat.le_refl _) (Nat.le_refl _) hma'
      · cases d with
        | none => exact absurd hd (by simp)
        | some d =>
          simp only [decide_eq_true_eq] at hd
          simp only [WB, WalkW.Ok] at hok
          have hmul : (c.scale : Int) * muW c.dfa c.wt (L'.drop a'.1.length) ≤
              c.scale * (muW c.dfa c.wt (L.drop e.2.1.1.length) + d) :=
            Int.mul_le_mul_of_nonneg_left hok (Int.natCast_nonneg _)
          rw [Int.mul_add] at hmul
          have hlt : c.scale * muW c.dfa c.wt (L'.drop a'.1.length) + φ' < μ := by
            have : ((c.scale * muW c.dfa c.wt (L'.drop a'.1.length) + φ' : Nat) : Int) < μ := by
              push_cast
              omega
            omega
          exact ihμ _ hlt r a' L' l' φ' hnb hl (Nat.le_refl _) hma'

/-- A head that has just stepped right onto the first cell of `R` halts,
    escapes or meets the glider: by induction on `R`. -/
theorem arrive (h : checkL M c = true) : ∀ (R : List (Fin n)) (q : Fin m) (L : List (Fin n)),
    entR M q = true → Settles M c (.running q (Tape.atR L R))
  | [], q, L, hq => by
    have hs := List.all_eq_true.mp (checkL_spec h).start q (List.mem_finRange q)
    simp only [hq, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.or_eq_true] at hs
    have key : ∀ a : AW n, ma c.dfa a L = true → (inG c q a = true ∨ (nodeAt c q a).isSome = true) →
        Settles M c (.running q (Tape.atR L [])) := by
      intro a hm hs
      rcases hs with hg | hn
      · exact glide_settles hg hm
      · cases hna : nodeAt c q a with
        | none => rw [hna] at hn; exact absurd hn (by simp)
        | some e =>
          exact walk_blank h e.1 _ q a L e.1 e.2 hna (Nat.le_refl _) (Nat.le_refl _) hm
    exact key _ (ma_nil_cls L) (hs _ (List.mem_range.mpr (DFA.cls_lt L)))
  | x :: R, q, L, _ =>
    settles_of_landsC (cellAt h q x L R) fun r L' hr _ => arrive h R r L' hr

/-- Every run halts, escapes or meets the glider. -/
theorem settles (h : checkL M c = true) : ∀ s : Config m n, Settles M c s
  | .halted _ => ⟨0, rfl⟩
  | .running q ⟨L, x, R⟩ =>
    settles_of_landsC (cellAt h q x L R) fun r L' hr _ => arrive h R r L' hr

/-! ## Nothing in the glider halts -/

theorem glider_runs (h : checkL M c = true) : ∀ (T : Nat) (q : Fin m) (L : List (Fin n)),
    (c.glider.toList.any fun g => decide (g.1 = q) && ma c.dfa g.2 L) = true →
    (run M T (.running q ⟨L, blank n, []⟩)).isHalted = false := by
  intro T
  induction T using Nat.strongRecOn with
  | _ T ih =>
    intro q L hg
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨g, hgm, rfl, hm⟩ := hg
    have hs := checkL_spec h
    have hgl := List.all_eq_true.mp hs.glider g hgm
    simp only [Bool.and_eq_true, List.all_eq_true] at hgl
    cases hT : (run M T (.running g.1 ⟨L, blank n, []⟩)).isHalted with
    | false => rfl
    | true =>
      exfalso
      rcases cellAt h g.1 (blank n) L [] with ⟨q', t', ⟨j, hj⟩, he⟩ | ⟨-, hph⟩ |
          ⟨r, L', j, hj, -, hpb⟩
      · by_cases hjT : T ≤ j
        · have := isHalted_run_mono M hjT hT
          rw [hj] at this
          exact Bool.false_ne_true this
        · obtain ⟨i, rfl⟩ : ∃ i, T = j + i := ⟨T - j, by omega⟩
          rw [run_add, hj] at hT
          exact Walk.esc_not_halts hs.esc q' t' he ⟨i, hT⟩
      · obtain ⟨d, hd⟩ := hph g.2 0 hm hgl.1
        have := hgl.2 _ hd
        exact Bool.false_ne_true this
      · obtain ⟨a', g', d, hmp, hma', -, -⟩ := hpb g.2 0 (ext L) hm hgl.1 GB.zero
        have hin : inG c r a' = true := by simpa using hgl.2 _ hmp
        obtain ⟨g'', hg'', rfl, rfl⟩ := inG_spec hin
        by_cases hjT : T < j + 1
        · have := isHalted_run_mono M (Nat.le_of_lt hjT) hT
          rw [hj] at this
          exact Bool.false_ne_true this
        · obtain ⟨i, rfl⟩ : ∃ i, T = j + 1 + i := ⟨T - (j + 1), by omega⟩
          rw [run_add, hj] at hT
          have := ih i (by omega) g''.1 L'
            (List.any_eq_true.mpr ⟨g'', hg'', by simp [hma']⟩)
          rw [show Tape.atR L' [] = ⟨L', blank n, []⟩ from rfl, this] at hT
          exact Bool.false_ne_true hT

theorem stop_not_halts (h : checkL M c = true) (q : Fin m) (t : Tape n)
    (hs : stopB c q t = true) : ¬ HaltsFrom M q t := by
  simp only [stopB, Bool.or_eq_true] at hs
  rcases hs with he | hg
  · exact Walk.esc_not_halts (checkL_spec h).esc q t he
  · obtain ⟨L, x, R⟩ := t
    simp only [glideB, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨rfl, rfl⟩, hg⟩ := hg
    rintro ⟨k, hk⟩
    rw [glider_runs h k q L hg] at hk
    exact Bool.false_ne_true hk

/-! ## The decider -/

variable (M c)

/-- With the checks passed, simulate until the machine halts, escapes or
    meets the glider. -/
def decideL (h : checkL M c = true) : Fin m → Tape n → Bool :=
  decideByStop M (stopB c) (settles h)

variable {M c}

theorem decidedL (h : checkL M c = true) : MachineDecidedBy M (decideL M c h) :=
  machineDecidedBy_of_stop (stop_not_halts h) (settles h)

variable (M c)

/-- The checks, on the machine or on its mirror image. -/
def check : Bool := if c.mirror then checkL M.reflect c else checkL M c

/-- The decider of a certificate that passes its checks. -/
def decide (h : check M c = true) : Fin m → Tape n → Bool :=
  if hm : c.mirror = true then
    fun q t => decideL M.reflect c (by rw [check, if_pos hm] at h; exact h) q t.reflect
  else decideL M c (by rw [check, if_neg hm] at h; exact h)

variable {M c}

/-- A machine with an extent certificate that passes its checks is decided. -/
theorem decided (h : check M c = true) : MachineDecidedBy M (decide M c h) := by
  intro q t
  unfold decide
  by_cases hm : c.mirror = true
  · rw [dif_pos hm]
    exact (decidedL _ q t.reflect).trans (haltsFrom_reflect M q t)
  · rw [dif_neg hm]
    exact decidedL _ q t

end Extent

end Utmost
