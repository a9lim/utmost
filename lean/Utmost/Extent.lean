import Utmost.Walk

/-!
# The extent family

`decidability/targets/4x2-extent.md`; certificates come from
`decidability/docket4x2/extcert.py`, which is the prototype `gtli.py` with
these definitions. The walk family (`Utmost/Walk.lean`) ends visits by
induction on the cells of a word before a tail from a finite set; this file
ends them by induction on the *extent* of the whole word, one past its last
nonblank cell, with the blank word as the only base case. Visits go to the
left; with `mirror` set the certificate is for `M.reflect`.

- **Words.** An abstract word `(p, e)` (`AW`) describes the words equal to
  `p` up to blanks (`e = false`), or with prefix `p` and a nonblank cell
  past it (`e = true`); `ma` says which. A *full* key is what a word looks
  like at precision `K` (`full`): the word itself if its extent is at most
  `K`, otherwise its first `K` cells and `true`.
- **The table.** Keys are a state and an abstract word; outcomes are `none`
  (a halt) or `(r, a', g)`: the visit comes back in `r` leaving a word `a'`
  describes, and if `g < cap` its extent grew by at most `g`. Escapes are
  left out. Keys that describe the blank word hold its visits, simulated
  (`blankOK`, with Walk's `bsim`, escapes and translated cyclers); the
  others are closed under `proc`, the cell process with sub-visits looked up
  in the table, which carries the growth of the word below (`keyOK`).
- **Every visit ends** (`visit`), by induction on
  `ext L * B + pot (q, full L)`. A visit on a nonblank word is the cell
  process of its first cell, whose sub-visits are on the rest, of extent one
  less, plus whatever the sub-visits before grew it by. For each full key,
  `trefs` reads the cell process through the table and asks, at each
  sub-visit and for each full key the word below can have (`refine`), that
  the measure falls: `pot f + g * B < pot k + B` with `g < cap` the growth
  so far, or, for an exact `f`, `ext f * B + pot f < lo k * B + pot k`,
  `lo k` the least extent of a word with key `k`.
- **The walk.** As in Walk: the cell process of any cell ends within the
  fuel (`procOK`), so the run is a walk to the right; over blanks it is a
  walk on abstract left words, with a `glider` that it keeps inside it and
  no halt, and `nodes` with depths that fall outside it.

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

/-! ## Abstract words -/

/-- An abstract word: `(p, false)`, equal to `p` up to blanks; `(p, true)`,
    with prefix `p` and a nonblank cell past it. -/
abbrev AW (n : Nat) := List (Fin n) × Bool

/-- `L` is a word `a` describes. -/
def ma : AW n → List (Fin n) → Bool
  | (p, false), L => ez p L
  | (p, true), L => pre p L && decide (p.length < ext L)

theorem ma_ez {a : AW n} {L L' : List (Fin n)} (h : ez L L' = true) : ma a L = ma a L' := by
  obtain ⟨p, e⟩ := a
  cases e with
  | false =>
    simp only [ma]
    cases h1 : ez p L <;> cases h2 : ez p L'
    · rfl
    · exact absurd (ez_trans h2 ((ez_iff _ _).2 fun i => ((ez_iff _ _).1 h i).symm)) (by simp [h1])
    · exact absurd (ez_trans h1 h) (by simp [h2])
    · rfl
  | true => simp only [ma, pre_ez p h, ext_ez h]

theorem ext_of_ma_false {p L : List (Fin n)} (h : ma (p, false) L = true) : ext L = ext p :=
  (ext_ez h).symm

theorem lt_ext_of_ma_true {p L : List (Fin n)} (h : ma (p, true) L = true) : p.length < ext L := by
  simp only [ma, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- Describes the blank word only. -/
def isBlankA (a : AW n) : Bool := !a.2 && decide (ext a.1 = 0)

theorem ext_of_isBlankA {a : AW n} {L : List (Fin n)} (hm : ma a L = true) (hb : isBlankA a = true) :
    ext L = 0 := by
  obtain ⟨p, e⟩ := a
  simp only [isBlankA, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_true_eq] at hb
  obtain ⟨rfl, hb⟩ := hb
  rw [ext_of_ma_false hm, hb]

/-- What a word looks like at precision `K`. -/
def full (K : Nat) (L : List (Fin n)) : AW n :=
  if ext L ≤ K then (L.take (ext L), false) else (L.take K, true)

theorem ma_full (K : Nat) (L : List (Fin n)) : ma (full K L) L = true := by
  unfold full
  split
  · exact ez_take_ext L
  · rename_i h
    simp only [ma, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨pre_take K L L (pre_self L), ?_⟩
    have := List.length_take_le K L
    omega

theorem full_ez {K : Nat} {a b : List (Fin n)} (h : ez a b = true) : full K a = full K b := by
  have he := ext_ez h
  have hc := (ez_iff a b).1 h
  have la := ext_le_length a
  have lb := ext_le_length b
  unfold full
  rw [he]
  split
  · rw [take_eq_of_cells (ext b) a b (fun i _ => hc i) (by omega) lb]
  · rw [take_eq_of_cells K a b (fun i _ => hc i) (by omega) (by omega)]

/-- The word with `w` in front, at precision `K`. -/
def consA (K : Nat) (w : Fin n) : AW n → AW n
  | (p, true) => ((w :: p).take K, true)
  | (p, false) => full K (w :: p)

theorem ma_consA (K : Nat) (w : Fin n) {a : AW n} {L : List (Fin n)} (h : ma a L = true) :
    ma (consA K w a) (w :: L) = true := by
  obtain ⟨p, e⟩ := a
  cases e with
  | false =>
    simp only [consA]
    rw [← ma_ez (ez_cons w h)]
    exact ma_full K (w :: p)
  | true =>
    have hl := lt_ext_of_ma_true h
    simp only [ma, Bool.and_eq_true, decide_eq_true_eq] at h
    show (pre ((w :: p).take K) (w :: L) && decide (((w :: p).take K).length < ext (w :: L))) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨pre_take K _ _ (pre_cons h.1), ?_⟩
    rw [ext_cons_pos (by omega)]
    rw [List.length_take, List.length_cons]
    omega

/-- The first cell of a word `a` describes, with what describes the rest. -/
def headsA : AW n → List (Fin n × AW n)
  | (x :: p, e) => [(x, (p, e))]
  | ([], false) => [(blank n, ([], false))]
  | ([], true) => (List.finRange n).map (fun x => (x, ([], true))) ++
      ((List.finRange n).filter fun x => !decide (x = blank n)).map fun x => (x, ([], false))

theorem headsA_spec {a : AW n} {L : List (Fin n)} (h : ma a L = true) :
    ∃ a', (cell L 0, a') ∈ headsA a ∧ ma a' L.tail = true := by
  obtain ⟨p, e⟩ := a
  cases p with
  | cons x p =>
    refine ⟨(p, e), ?_, ?_⟩
    · cases e with
      | false =>
        simp only [ma] at h
        simp [headsA, ← ez_head h, cell_cons_zero]
      | true =>
        simp only [ma, Bool.and_eq_true, decide_eq_true_eq, pre] at h
        simp [headsA, ← h.1.1]
    · cases e with
      | false => exact ez_tail h
      | true =>
        have hl := lt_ext_of_ma_true h
        simp only [ma, Bool.and_eq_true, decide_eq_true_eq, pre] at h ⊢
        refine ⟨h.1.2, ?_⟩
        rw [ext_tail_pos (by omega)] at hl
        simp only [List.length_cons] at hl
        omega
  | nil =>
    cases e with
    | false =>
      simp only [ma] at h
      refine ⟨([], false), ?_, ez_tail h⟩
      simp [headsA, ez_nil h 0]
    | true =>
      have hl := lt_ext_of_ma_true h
      simp only [List.length_nil] at hl
      by_cases ht : 0 < ext L.tail
      · refine ⟨([], true), ?_, ?_⟩
        · simp [headsA, List.mem_finRange]
        · simp [ma, pre, ht]
      · refine ⟨([], false), ?_, ez_nil_of_ext (by omega)⟩
        have hx : cell L 0 ≠ blank n := by
          intro hx
          have h1 : ∀ i, cell L i = cell ([] : List (Fin n)) i := by
            intro i
            rw [cell_nil]
            cases i with
            | zero => exact hx
            | succ i => rw [← cell_tail]; exact cell_of_ext_le _ _ (by omega)
          have := ext_eq_of_cells h1
          simp only [ext] at this
          omega
        simp [headsA, List.mem_finRange, hx]

/-- `P` holds of every full key with prefix `p` and a nonblank past it, `d`
    cells short of `K`. -/
def allRef (P : AW n → Bool) : Nat → List (Fin n) → Bool
  | 0, p => P (p, true)
  | d + 1, p => (List.finRange n).all fun y =>
      (decide (y = blank n) || P (p ++ [y], false)) && allRef P d (p ++ [y])

theorem allRef_spec {K : Nat} {P : AW n → Bool} : ∀ (d : Nat) (p L : List (Fin n)),
    p.length + d = K → pre p L = true → p.length < ext L → allRef P d p = true →
    P (full K L) = true
  | 0, p, L, hK, hp, hl, h => by
    have hL := ext_le_length L
    unfold full
    rw [if_neg (by omega), show K = p.length by omega, take_of_pre hp (by omega)]
    exact h
  | d + 1, p, L, hK, hp, hl, h => by
    have hy := List.all_eq_true.mp h (cell L p.length) (List.mem_finRange _)
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hy
    have hp' := pre_snoc hp
    have hL := ext_le_length L
    by_cases he : ext L = p.length + 1
    · have hne : cell L p.length ≠ blank n := by
        have := cell_ext_pred L (by omega)
        rwa [he, Nat.add_sub_cancel] at this
      rcases hy.1 with hb | hP
      · exact absurd hb hne
      · unfold full
        rw [if_pos (by omega), he]
        have := take_of_pre hp' (by simp; omega)
        simp only [List.length_append, List.length_singleton] at this
        rw [this]
        exact hP
    · exact allRef_spec d (p ++ [cell L p.length]) L (by simp; omega) hp' (by simp; omega) hy.2

/-- `P` holds of every full key a word `a` describes can have. -/
def refine (K : Nat) (P : AW n → Bool) : AW n → Bool
  | (p, false) => P (full K p)
  | (p, true) => if K ≤ p.length then P (p.take K, true) else allRef P (K - p.length) p

theorem refine_spec {K : Nat} {P : AW n → Bool} {a : AW n} {L : List (Fin n)}
    (hm : ma a L = true) (h : refine K P a = true) : P (full K L) = true := by
  obtain ⟨p, e⟩ := a
  cases e with
  | false =>
    simp only [refine] at h
    simp only [ma] at hm
    rwa [← full_ez hm]
  | true =>
    have hl := lt_ext_of_ma_true hm
    simp only [ma, Bool.and_eq_true, decide_eq_true_eq] at hm
    simp only [refine] at h
    split at h
    · rename_i hK
      have hL := ext_le_length L
      unfold full
      rw [if_neg (by omega)]
      have h1 := take_of_pre (pre_take K p L hm.1) (by have := List.length_take_le K p; omega)
      rw [List.length_take, Nat.min_eq_left hK] at h1
      rw [h1]
      exact h
    · exact allRef_spec (K - p.length) p L (by omega) hm.1 hl h

/-- The least extent of a word `a` describes. -/
def lo : AW n → Nat
  | (p, false) => ext p
  | (p, true) => p.length + 1

theorem lo_le {a : AW n} {L : List (Fin n)} (h : ma a L = true) : lo a ≤ ext L := by
  obtain ⟨p, e⟩ := a
  cases e with
  | false => exact Nat.le_of_eq (ext_of_ma_false h).symm
  | true => simp only [lo]; have := lt_ext_of_ma_true h; omega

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

/-! ## Certificates -/

/-- How a visit comes back: halted (`none`), or in a state, with what
    describes the word it leaves and a bound on its growth. -/
abbrev Outcome (m n : Nat) := Option (Fin m × AW n × Nat)

/-- A number for a state and an abstract word, different for different pairs. -/
def acode (q : Fin m) (a : AW n) : Nat := code q a.1 * 2 + cond a.2 1 0

/-- A number for an outcome, different for different outcomes with growth at
    most `cap`. -/
def ocode (cap : Nat) : Outcome m n → Nat
  | none => 0
  | some (r, a, g) => acode r a * (cap + 1) + g + 1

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
  /-- How visits end, by key. -/
  table : BT (Fin m × AW n × BT (Outcome m n))
  /-- The potential of each full key. -/
  pot : BT (Fin m × AW n × Nat)
  /-- Arrivals over blanks that the walk never leaves. -/
  glider : BT (Fin m × AW n)
  /-- The other walk nodes, each with its depth. -/
  nodes : BT (Fin m × AW n × Nat)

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

/-- `o` is in `t`, at its code. -/
def memO (o : Outcome m n) (t : BT (Outcome m n)) : Bool :=
  match t.find? (ocode c.cap o) with
  | some o' => decide (o' = o)
  | none => false

omit [NeZero n] in
theorem memO_spec {o : Outcome m n} {t : BT (Outcome m n)} (h : memO c o t = true) :
    o ∈ t.toList := by
  unfold memO at h
  split at h
  · rename_i o' ho
    simp only [decide_eq_true_eq] at h
    exact h ▸ BT.find?_mem _ _ _ ho
  · exact absurd h Bool.false_ne_true

/-- The outcomes the table gives at a key's code. -/
def get (q : Fin m) (a : AW n) : BT (Outcome m n) :=
  match c.table.find? (acode q a) with
  | some e => e.2.2
  | none => .leaf

/-- The key is in the table, at its code. -/
def has (q : Fin m) (a : AW n) : Bool :=
  match c.table.find? (acode q a) with
  | some e => decide (e.1 = q) && decide (e.2.1 = a)
  | none => false

/-- The potential of a full key; `0` for a key the certificate leaves out. -/
def potAt (q : Fin m) (a : AW n) : Nat :=
  match c.pot.find? (acode q a) with
  | some e => cond (decide (e.1 = q) && decide (e.2.1 = a)) e.2.2 0
  | none => 0

/-- The abstract cell process: how a visit in state `q` onto a cell holding
    `x`, with a word below that `a` describes and that has grown by at most
    `g`, comes back, given the outcomes the table holds for the visits one
    cell further on. A come-back carries the growth of the word below. -/
def proc : Nat → Fin m → Fin n → AW n → Nat → List (Outcome m n)
  | 0, _, _, _, _ => []
  | f + 1, q, x, a, g =>
    match M.trans q x with
    | .halt => [none]
    | .step w .R q2 => [some (q2, consA c.K w a, g)]
    | .step w .L q2 => (get c q2 a).toList.flatMap fun o =>
        match o with
        | none => [none]
        | some (r, a', g') => proc f r w a' (gadd c.cap g g')

/-- The keys `proc` looks up are in the table. -/
def refs : Nat → Fin m → Fin n → AW n → Bool
  | 0, _, _, _ => false
  | f + 1, q, x, a =>
    match M.trans q x with
    | .step w .L q2 => has c q2 a && (get c q2 a).toList.all fun o =>
        match o with
        | none => true
        | some (r, a', _) => refs f r w a'
    | _ => true

/-- A sub-visit from `q2` after growth `g`, on a word with full key `f`, has
    a smaller measure than a visit with potential `v` on a word of extent at
    least `l`. -/
def edgeOK (v l : Nat) (q2 : Fin m) (g : Nat) (f : AW n) : Bool :=
  isBlankA f || (decide (g < c.cap) && decide (potAt c q2 f + g * c.B < v + c.B)) ||
    (!f.2 && decide (ext f.1 * c.B + potAt c q2 f < l * c.B + v))

/-- `refs`, and every sub-visit has a smaller measure than the visit with
    potential `v` on a word of extent at least `l`. -/
def trefs (v l : Nat) : Nat → Fin m → Fin n → AW n → Nat → Bool
  | 0, _, _, _, _ => false
  | f + 1, q, x, a, g =>
    match M.trans q x with
    | .step w .L q2 => has c q2 a && refine c.K (edgeOK c v l q2 g) a &&
        (get c q2 a).toList.all fun o =>
          match o with
          | none => true
          | some (r, a', g') => trefs v l f r w a' (gadd c.cap g g')
    | _ => true

/-! ## The checks -/

/-- The growth bound of a come-back of the visit on a word `A` describes,
    from the cell process on its first cell `x` over `a0`: exact for exact
    words, otherwise the growth of the word below, and one more if the word
    may have been blank. -/
def wgrow (A : AW n) (x : Fin n) (a0 : AW n) : Outcome m n → Outcome m n
  | none => none
  | some (r, A', g) => some (r, A',
      if !A.2 && !A'.2 then min c.cap (ext A'.1 - ext A.1)
      else min c.cap (g + cond (decide (x = blank n) && isBlankA a0) 1 0))

/-- A key that does not describe the blank word is closed: the keys its cell
    processes look up are in the table, and its outcomes contain what they
    compute. -/
def keyOK (q : Fin m) (A : AW n) : Bool :=
  isBlankA A || (headsA A).all fun xa => refs M c c.fuel q xa.1 xa.2 &&
    (proc M c c.fuel q xa.1 xa.2 0).all fun o => memO c (wgrow c A xa.1 xa.2 o) (get c q A)

def tableOK : Bool := c.table.toList.all fun e => keyOK M c e.1 e.2.1

/-- The visit from `q` on the blank word: it ends, and the table covers how,
    at every key that describes the blank word. -/
def blankAt (q : Fin m) : Bool :=
  match Walk.bsim M c.toWalk c.bfuel q ⟨[], blank n, []⟩ with
  | .fail => false
  | .esc => true
  | .halt => c.table.toList.all fun e =>
      !(decide (e.1 = q) && ma e.2.1 []) || memO c none (get c q e.2.1)
  | .back r w => c.table.toList.all fun e =>
      !(decide (e.1 = q) && ma e.2.1 []) || (get c q e.2.1).toList.any fun o =>
        match o with
        | some (r', a, g) => decide (r' = r) && ma a w && (decide (c.cap ≤ g) || decide (ext w ≤ g))
        | none => false

def blankOK : Bool := (List.finRange m).all fun q => !entL M q || blankAt M c q

/-- The visit from `q` on a word with full key `f` ends: the cell processes
    of its first cell make sub-visits of smaller measure only. -/
def keyT (q : Fin m) (f : AW n) : Bool :=
  (headsA f).all fun xa => trefs M c (potAt c q f) (lo f) c.fuel q xa.1 xa.2 0

/-- Every full key of a nonblank word, in every state a move to the left
    enters. -/
def vOK : Bool := (List.finRange m).all fun q => !entL M q || allRef (keyT M c q) c.K []

/-- Every cell process, read through the table, ends within the fuel. -/
def procOK : Bool :=
  (List.finRange m).all fun q => (List.finRange n).all fun x =>
    refs M c c.fuel q x ([], false) && refs M c c.fuel q x ([], true)

def inG (q : Fin m) (a : AW n) : Bool :=
  match c.glider.find? (acode q a) with
  | some g => decide (g.1 = q) && decide (g.2 = a)
  | none => false

/-- From the glider, the walk over blanks neither halts nor leaves it. -/
def gliderOK : Bool :=
  c.glider.toList.all fun g => refs M c c.fuel g.1 (blank n) g.2 &&
    (proc M c c.fuel g.1 (blank n) g.2 0).all fun o =>
      match o with
      | none => false
      | some (r, a, _) => inG c r a

/-- The depth of a walk node. -/
def nodeAt (q : Fin m) (a : AW n) : Option Nat :=
  match c.nodes.find? (acode q a) with
  | some e => cond (decide (e.1 = q) && decide (e.2.1 = a)) (some e.2.2) none
  | none => none

/-- In the glider, or a walk node of depth below `d`. -/
def below (q : Fin m) (a : AW n) (d : Nat) : Bool :=
  inG c q a || match nodeAt c q a with
    | some d' => decide (d' < d)
    | none => false

/-- Each walk node goes to the glider or to nodes of smaller depth. -/
def nodesOK : Bool :=
  c.nodes.toList.all fun e => refs M c c.fuel e.1 (blank n) e.2.1 &&
    (proc M c c.fuel e.1 (blank n) e.2.1 0).all fun o =>
      match o with
      | none => true
      | some (r, a, _) => below c r a e.2.2

/-- The walk over blanks starts at a node: either empty left word, in every
    state a move to the right enters. -/
def startOK : Bool :=
  (List.finRange m).all fun q => !entR M q ||
    ((inG c q ([], false) || (nodeAt c q ([], false)).isSome) &&
      (inG c q ([], true) || (nodeAt c q ([], true)).isSome))

def checkL : Bool :=
  Walk.escOK M c.toWalk && procOK M c && blankOK M c && tableOK M c && vOK M c &&
    gliderOK M c && nodesOK M c && startOK M c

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

theorem pos_of_not_isBlankA {a : AW n} {L : List (Fin n)} (hm : ma a L = true)
    (hb : isBlankA a = false) : 0 < ext L := by
  obtain ⟨p, e⟩ := a
  cases e with
  | true => have := lt_ext_of_ma_true hm; omega
  | false =>
    simp only [isBlankA, Bool.not_false, Bool.true_and, decide_eq_false_iff_not] at hb
    rw [ext_of_ma_false hm]
    omega

theorem isBlankA_false {a : AW n} {L : List (Fin n)} (hm : ma a L = true) (hL : 0 < ext L) :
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
  ∀ A, has c q A = true → ma A L = true → none ∈ (get c q A).toList

/-- The table covers the visit from `q` on `L` coming back in `r` and
    leaving `L'`. -/
def CovB (q : Fin m) (L : List (Fin n)) (r : Fin m) (L' : List (Fin n)) : Prop :=
  ∀ A, has c q A = true → ma A L = true →
    ∃ A' g, some (r, A', g) ∈ (get c q A).toList ∧ ma A' L' = true ∧ GB c.cap g (ext L') (ext L)

/-- The visit from `q` on `L` ends, as the table says. -/
def VisitAt (q : Fin m) (L : List (Fin n)) : Prop :=
  ∀ R, Lands M c (.running q (Tape.atL L R)) R (CovH c q L) (CovB c q L)

/-- The cell process covers a halt from `q` on `x` with `L` below. -/
def PH (f : Nat) (q : Fin m) (x : Fin n) (L : List (Fin n)) : Prop :=
  ∀ a g, ma a L = true → refs M c f q x a = true → none ∈ proc M c f q x a g

/-- The cell process covers coming back in `r` and leaving `L'`, with the
    word below grown by no more than its bound. -/
def PB (f : Nat) (q : Fin m) (x : Fin n) (L : List (Fin n)) (r : Fin m) (L' : List (Fin n)) :
    Prop :=
  ∀ a g b, ma a L = true → refs M c f q x a = true → GB c.cap g (ext L) b →
    ∃ a' g', some (r, a', g') ∈ proc M c f q x a g ∧ ma a' L' = true ∧
      GB c.cap g' (ext L'.tail) b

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

/-! ## Cells -/

/-- A run onto a cell holding `x`, with `Lb` below, ends as the cell process
    says, given that the sub-visits it makes end: by induction on the fuel of
    `T`, a check that follows the cell process through the table (`refs`, or
    `trefs`) and holds at a word describing `Lb`, with the word's growth
    since `b0` bounded. -/
theorem cell_gen (b0 : Nat) (T : Nat → Fin m → Fin n → AW n → Nat → Bool)
    (h0 : ∀ q x a g, T 0 q x a g = false)
    (hs : ∀ f q x a g w q2, M.trans q x = .step w .L q2 → T (f + 1) q x a g = true →
      has c q2 a = true ∧ ∀ r a' g', some (r, a', g') ∈ (get c q2 a).toList →
        T f r w a' (gadd c.cap g g') = true)
    (hsub : ∀ f q x a g w q2 Lb, M.trans q x = .step w .L q2 → T (f + 1) q x a g = true →
      ma a Lb = true → GB c.cap g (ext Lb) b0 → VisitAt M c q2 Lb) :
    ∀ f q x Lb R, (∃ a0 g0, ma a0 Lb = true ∧ GB c.cap g0 (ext Lb) b0 ∧ T f q x a0 g0 = true) →
      LandsC M c (.running q ⟨Lb, x, R⟩) R (PH M c f q x Lb) (PB M c f q x Lb)
  | 0, q, x, _, _, ⟨a0, g0, _, _, h⟩ => by rw [h0 q x a0 g0] at h; exact absurd h Bool.false_ne_true
  | f + 1, q, x, Lb, R, ⟨a0, g0, hm0, hg0, hT⟩ => by
    cases hT' : M.trans q x with
    | halt =>
      refine Or.inr (Or.inl ⟨⟨_, Reaches.of_step (step_halt hT' _ _)⟩, fun a g _ _ => ?_⟩)
      simp [proc, hT']
    | step w d q2 =>
      cases d with
      | R =>
        refine Or.inr (Or.inr ⟨q2, w :: Lb, 0, step_right hT' _ _, entR_of hT',
          fun a g b hm _ hg => ⟨consA c.K w a, g, by simp [proc, hT'], ma_consA c.K w hm, hg⟩⟩)
      | L =>
        have s1 := Reaches.of_step (step_left (M := M) hT' Lb R)
        obtain ⟨hh0, hrec⟩ := hs f q x a0 g0 w q2 hT' hT
        rcases hsub f q x a0 g0 w q2 Lb hT' hT hm0 hg0 (w :: R) with he | ⟨⟨t', hh⟩, hc⟩ |
            ⟨r, L1, hr, _, hc⟩
        · exact Or.inl (Esc.pre s1 he)
        · refine Or.inr (Or.inl ⟨⟨t', s1.trans hh⟩, fun a g hm hrefs => ?_⟩)
          simp only [refs, hT', Bool.and_eq_true] at hrefs
          simp only [proc, hT', List.mem_flatMap]
          exact ⟨none, hc a hrefs.1 hm, List.mem_singleton_self _⟩
        · obtain ⟨A1, g1, hm1, hA1, hg1⟩ := hc a0 hh0 hm0
          have ih := cell_gen b0 T h0 hs hsub f r w L1 R
            ⟨A1, gadd c.cap g0 g1, hA1, hg0.add hg1, hrec r A1 g1 hm1⟩
          refine LandsC.pre (s1.trans hr) (LandsC.mono ih ?_ ?_)
          · intro hph a g hm hrefs
            simp only [refs, hT', Bool.and_eq_true, List.all_eq_true] at hrefs
            obtain ⟨A', g', hm', hA', _⟩ := hc a hrefs.1 hm
            simp only [proc, hT', List.mem_flatMap]
            exact ⟨some (r, A', g'), hm', hph A' (gadd c.cap g g') hA' (hrefs.2 _ hm')⟩
          · intro r' L' hpb a g b hm hrefs hg
            simp only [refs, hT', Bool.and_eq_true, List.all_eq_true] at hrefs
            obtain ⟨A', g', hm', hA', hg'⟩ := hc a hrefs.1 hm
            obtain ⟨a'', g'', hm'', hA'', hg''⟩ :=
              hpb A' (gadd c.cap g g') b hA' (hrefs.2 _ hm') (hg.add hg')
            simp only [proc, hT', List.mem_flatMap]
            exact ⟨a'', g'', ⟨some (r, A', g'), hm', hm''⟩, hA'', hg''⟩

/-! ## Visits -/

theorem checkL_spec (h : checkL M c = true) : Walk.escOK M c.toWalk = true ∧ procOK M c = true ∧
    blankOK M c = true ∧ tableOK M c = true ∧ vOK M c = true ∧ gliderOK M c = true ∧
    nodesOK M c = true ∧ startOK M c = true := by
  simp only [checkL, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Visits on the blank word end as the table says: by the kernel's
    simulation. -/
theorem blank_visit (h : checkL M c = true) {q : Fin m} (hq : entL M q = true)
    {L : List (Fin n)} (hL : ext L = 0) : VisitAt M c q L := by
  intro R
  have hb := List.all_eq_true.mp (checkL_spec h).2.2.1 q (List.mem_finRange q)
  simp only [hq, Bool.not_true, Bool.false_or] at hb
  have hez : ez [] L = true := ez_nil_of_ext hL
  have hspec := Walk.bsim_spec (M := M) (c := c.toWalk) c.bfuel q ⟨[], blank n, []⟩ L.tail R
    (Walk.ez_nil_tail hez)
  have htape : Tape.atL L R = ⟨L.tail, blank n, [] ++ R⟩ := by
    simp only [Tape.atL, List.nil_append, headD_eq_cell, ez_nil hez 0]
  have hma : ∀ A : AW n, ma A [] = ma A L := fun A => ma_ez hez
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
    exact memO_spec c h1
  | back r w =>
    obtain ⟨w', hw, hreach, hent⟩ := hspec
    refine Or.inr (Or.inr ⟨r, w', hreach, hent, fun A hA hm => ?_⟩)
    obtain ⟨e, he, rfl, rfl, -⟩ := has_spec c hA
    have h1 := List.all_eq_true.mp hb e he
    rw [hma, hm] at h1
    simp only [decide_true, Bool.and_true, Bool.not_true, Bool.false_or,
      List.any_eq_true] at h1
    obtain ⟨o, ho, h2⟩ := h1
    match o, ho, h2 with
    | some (r', a, g), ho, h2 =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
      obtain ⟨⟨rfl, h3⟩, h4⟩ := h2
      refine ⟨a, g, ho, by rw [← ma_ez hw]; exact h3, fun hg => ?_⟩
      rw [← ext_ez hw, hL]
      omega

/-- The growth of a word whose first cell's process comes back with the word
    below grown by at most `g`. -/
theorem wgrow_GB {A a0 a' : AW n} {L L' : List (Fin n)} {g : Nat} (hA : ma A L = true)
    (ha0 : ma a0 L.tail = true) (ha' : ma a' L' = true)
    (hg : GB c.cap g (ext L'.tail) (ext L.tail)) :
    GB c.cap (if !A.2 && !a'.2 then min c.cap (ext a'.1 - ext A.1)
      else min c.cap (g + cond (decide (cell L 0 = blank n) && isBlankA a0) 1 0)) (ext L') (ext L) := by
  intro hlt
  split at hlt
  · rename_i he
    rw [if_pos he]
    obtain ⟨p, e⟩ := A
    obtain ⟨p', e'⟩ := a'
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [ext_of_ma_false hA, ext_of_ma_false ha']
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
  ext L * c.B + potAt c q (full c.K L)

theorem trefs_step {v l f : Nat} {q : Fin m} {x : Fin n} {a : AW n} {g : Nat} {w : Fin n}
    {q2 : Fin m} (hT : M.trans q x = .step w .L q2) (h : trefs M c v l (f + 1) q x a g = true) :
    has c q2 a = true ∧ refine c.K (edgeOK c v l q2 g) a = true ∧
      ∀ r a' g', some (r, a', g') ∈ (get c q2 a).toList →
        trefs M c v l f r w a' (gadd c.cap g g') = true := by
  simp only [trefs, hT, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, fun r a' g' hm => h.2 _ hm⟩

omit [NeZero n] in
theorem refs_step {f : Nat} {q : Fin m} {x : Fin n} {a : AW n} {w : Fin n}
    {q2 : Fin m} (hT : M.trans q x = .step w .L q2) (h : refs M c (f + 1) q x a = true) :
    has c q2 a = true ∧ ∀ r a' g', some (r, a', g') ∈ (get c q2 a).toList →
        refs M c f r w a' = true := by
  simp only [refs, hT, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1, fun r a' g' hm => h.2 _ hm⟩

/-- A sub-visit that the check lets through has a smaller measure. -/
theorem mu_lt {v l g : Nat} {q2 : Fin m} {L Lb : List (Fin n)} {a : AW n}
    (hl : l ≤ ext L) (hL : 0 < ext L) (hLb : 0 < ext Lb) (hm : ma a Lb = true)
    (hg : GB c.cap g (ext Lb) (ext L.tail)) (hr : refine c.K (edgeOK c v l q2 g) a = true) :
    mu c q2 Lb < ext L * c.B + v := by
  have he := refine_spec hm hr
  have hb := isBlankA_false (ma_full c.K Lb) hLb
  simp only [edgeOK, hb, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true] at he
  unfold mu
  rcases he with ⟨hg1, h2⟩ | ⟨hx, h2⟩
  · have h3 := hg hg1
    have h4 : ext Lb * c.B ≤ (ext L.tail + g) * c.B := Nat.mul_le_mul_right _ h3
    rw [Nat.add_mul] at h4
    have h5 : ext L * c.B = ext L.tail * c.B + c.B := by
      rw [ext_tail_pos hL, Nat.add_mul, Nat.one_mul]
    omega
  · have hf := ma_full c.K Lb
    generalize full c.K Lb = f at hf hx h2
    obtain ⟨p, e⟩ := f
    simp only at hx h2
    subst hx
    rw [ext_of_ma_false hf]
    have h4 : l * c.B ≤ ext L * c.B := Nat.mul_le_mul_right _ hl
    omega

/-- Every visit ends as the table says: by induction on the measure. -/
theorem visit_lt (h : checkL M c = true) : ∀ N q L, entL M q = true → mu c q L < N →
    VisitAt M c q L
  | 0, _, _, _, hN => absurd hN (Nat.not_lt_zero _)
  | N + 1, q, L, hq, hN => by
    by_cases hL0 : ext L = 0
    · exact blank_visit h hq hL0
    have hL : 0 < ext L := by omega
    have hs := checkL_spec h
    have hv := List.all_eq_true.mp hs.2.2.2.2.1 q (List.mem_finRange q)
    simp only [hq, Bool.not_true, Bool.false_or] at hv
    have hk : keyT M c q (full c.K L) = true :=
      allRef_spec c.K [] L (by simp) rfl (by simpa using hL) hv
    obtain ⟨a0, hmem, hm0⟩ := headsA_spec (ma_full c.K L)
    have ht := List.all_eq_true.mp hk _ hmem
    simp only at ht
    intro R
    have hc := cell_gen (ext L.tail) (trefs M c (potAt c q (full c.K L)) (lo (full c.K L)))
      (fun _ _ _ _ => rfl)
      (fun f q x a g w q2 hT h => let t := trefs_step hT h; ⟨t.1, t.2.2⟩)
      (fun f q' x a g w q2 Lb hT ht hm hg => by
        by_cases hLb : ext Lb = 0
        · exact blank_visit h (entL_of hT) hLb
        · refine visit_lt h N q2 Lb (entL_of hT) ?_
          have := mu_lt (lo_le (ma_full c.K L)) hL (by omega) hm hg (trefs_step hT ht).2.1
          unfold mu at hN
          omega)
      c.fuel q (cell L 0) L.tail R ⟨a0, 0, hm0, GB.zero, ht⟩
    have htape : Tape.atL L R = ⟨L.tail, cell L 0, R⟩ := by
      simp only [Tape.atL, headD_eq_cell]
    rw [htape]
    refine (LandsC.mono hc (fun hph A hA hm => ?_) (fun r L' hpb A hA hm => ?_)).lands
    · obtain ⟨e, he, rfl, rfl, -⟩ := has_spec c hA
      have hk := List.all_eq_true.mp hs.2.2.2.1 e he
      simp only [keyOK, isBlankA_false hm hL, Bool.false_or, List.all_eq_true,
        Bool.and_eq_true] at hk
      obtain ⟨a1, hmem1, hm1⟩ := headsA_spec hm
      have hk1 := hk _ hmem1
      have := memO_spec c (hk1.2 _ (hph a1 0 hm1 hk1.1))
      simpa [wgrow] using this
    · obtain ⟨e, he, rfl, rfl, -⟩ := has_spec c hA
      have hk := List.all_eq_true.mp hs.2.2.2.1 e he
      simp only [keyOK, isBlankA_false hm hL, Bool.false_or, List.all_eq_true,
        Bool.and_eq_true] at hk
      obtain ⟨a1, hmem1, hm1⟩ := headsA_spec hm
      have hk1 := hk _ hmem1
      obtain ⟨a', g', hmp, hma', hg'⟩ := hpb a1 0 (ext L.tail) hm1 hk1.1 GB.zero
      have := memO_spec c (hk1.2 _ hmp)
      exact ⟨a', _, this, hma', wgrow_GB hm hm1 hma' hg'⟩

theorem visit (h : checkL M c = true) {q : Fin m} (hq : entL M q = true) (L : List (Fin n)) :
    VisitAt M c q L :=
  visit_lt h _ q L hq (Nat.lt_succ_self _)

/-- A run onto any cell, with any word on its left, ends as the cell process
    says. -/
theorem cellAt (h : checkL M c = true) (q : Fin m) (x : Fin n) (L R : List (Fin n)) :
    LandsC M c (.running q ⟨L, x, R⟩) R (PH M c c.fuel q x L) (PB M c c.fuel q x L) := by
  have hp := List.all_eq_true.mp (List.all_eq_true.mp (checkL_spec h).2.1 q (List.mem_finRange q))
    x (List.mem_finRange x)
  simp only [Bool.and_eq_true] at hp
  refine cell_gen (ext L) (fun f q x a _ => refs M c f q x a) (fun _ _ _ _ => rfl)
    (fun f q x a g w q2 hT h => refs_step hT h)
    (fun f q x a g w q2 Lb hT _ _ _ => visit h (entL_of hT) Lb) c.fuel q x L R
    ⟨([], decide (0 < ext L)), 0, ?_, GB.zero, ?_⟩
  · by_cases hL : 0 < ext L
    · simp [ma, hL, pre]
    · simp only [hL, decide_false]
      exact ez_nil_of_ext (by omega)
  · by_cases hL : 0 < ext L
    · simpa [hL] using hp.2
    · simpa [hL] using hp.1

/-! ## The walk -/

/-- The glider: the head on the blank past the right end, in a state and
    with a left word that the glider holds. -/
def glideB (c : Cert m n) (q : Fin m) (t : Tape n) : Bool :=
  decide (t.head = blank n) && decide (t.right = []) &&
    c.glider.toList.any fun g => decide (g.1 = q) && ma g.2 t.left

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
theorem below_mono {q : Fin m} {a : AW n} {d d' : Nat} (h : below c q a d = true)
    (hd : d ≤ d') : below c q a d' = true := by
  unfold below at h ⊢
  cases hn : nodeAt c q a with
  | none => simpa [hn] using h
  | some e =>
    simp only [hn, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    exact h.imp_right fun h => Nat.lt_of_lt_of_le h hd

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
theorem nodeAt_spec {q : Fin m} {a : AW n} {d : Nat} (h : nodeAt c q a = some d) :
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
    (hm : ma a L = true) : Settles M c (.running q ⟨L, blank n, []⟩) := by
  refine ⟨0, ?_⟩
  obtain ⟨g, hgm, rfl, rfl⟩ := inG_spec hg
  show stopB c g.1 ⟨L, blank n, []⟩ = true
  simp only [stopB, glideB, Bool.or_eq_true, Bool.and_eq_true, decide_true, true_and,
    List.any_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨g, hgm, rfl, hm⟩

/-- Over blanks the walk meets the glider, or halts or escapes, within the
    depth of the node it starts at: by induction on the depth. -/
theorem walk_blank (h : checkL M c = true) : ∀ (d : Nat) (q : Fin m) (a : AW n) (L : List (Fin n)),
    below c q a d = true → ma a L = true → Settles M c (.running q ⟨L, blank n, []⟩)
  | d, q, a, L, hb, hm => by
    unfold below at hb
    cases hna : nodeAt c q a with
    | none =>
      simp only [hna, Bool.or_false] at hb
      exact glide_settles hb hm
    | some d0 =>
    simp only [hna, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with hg | hd
    · exact glide_settles hg hm
    · obtain ⟨e, he, rfl, rfl, rfl⟩ := nodeAt_spec hna
      cases d with
      | zero => exact absurd hd (Nat.not_lt_zero _)
      | succ d =>
        have hn := List.all_eq_true.mp (checkL_spec h).2.2.2.2.2.2.1 e he
        simp only [Bool.and_eq_true, List.all_eq_true] at hn
        refine settles_of_landsC (cellAt h e.1 (blank n) L []) fun r L' _ hpb => ?_
        obtain ⟨a', g', hmp, hma', -⟩ := hpb e.2.1 0 (ext L) hm hn.1 GB.zero
        have hbl : below c r a' e.2.2 = true := by simpa using hn.2 _ hmp
        exact walk_blank h d r a' L' (below_mono hbl (Nat.le_of_lt_succ hd)) hma'

/-- A head that has just stepped right onto the first cell of `R` halts,
    escapes or meets the glider: by induction on `R`. -/
theorem arrive (h : checkL M c = true) : ∀ (R : List (Fin n)) (q : Fin m) (L : List (Fin n)),
    entR M q = true → Settles M c (.running q (Tape.atR L R))
  | [], q, L, hq => by
    have hs := List.all_eq_true.mp (checkL_spec h).2.2.2.2.2.2.2 q (List.mem_finRange q)
    simp only [hq, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at hs
    have key : ∀ a : AW n, ma a L = true → (inG c q a = true ∨ (nodeAt c q a).isSome = true) →
        Settles M c (.running q (Tape.atR L [])) := by
      intro a hm hs
      rcases hs with hg | hn
      · exact walk_blank h 0 q a L (by simp [below, hg]) hm
      · cases hna : nodeAt c q a with
        | none => rw [hna] at hn; exact absurd hn (by simp)
        | some d0 =>
          refine walk_blank h (d0 + 1) q a L ?_ hm
          simp [below, hna]
    by_cases hL : 0 < ext L
    · exact key ([], true) (by simp [ma, pre, hL]) hs.2
    · exact key ([], false) (ez_nil_of_ext (by omega)) hs.1
  | x :: R, q, L, _ =>
    settles_of_landsC (cellAt h q x L R) fun r L' hr _ => arrive h R r L' hr

/-- Every run halts, escapes or meets the glider. -/
theorem settles (h : checkL M c = true) : ∀ s : Config m n, Settles M c s
  | .halted _ => ⟨0, rfl⟩
  | .running q ⟨L, x, R⟩ =>
    settles_of_landsC (cellAt h q x L R) fun r L' hr _ => arrive h R r L' hr

/-! ## Nothing in the glider halts -/

theorem glider_runs (h : checkL M c = true) : ∀ (T : Nat) (q : Fin m) (L : List (Fin n)),
    (c.glider.toList.any fun g => decide (g.1 = q) && ma g.2 L) = true →
    (run M T (.running q ⟨L, blank n, []⟩)).isHalted = false := by
  intro T
  induction T using Nat.strongRecOn with
  | _ T ih =>
    intro q L hg
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨g, hgm, rfl, hm⟩ := hg
    have hs := checkL_spec h
    have hgl := List.all_eq_true.mp hs.2.2.2.2.2.1 g hgm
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
          exact Walk.esc_not_halts hs.1 q' t' he ⟨i, hT⟩
      · have := hgl.2 _ (hph g.2 0 hm hgl.1)
        exact Bool.false_ne_true this
      · obtain ⟨a', g', hmp, hma', -⟩ := hpb g.2 0 (ext L) hm hgl.1 GB.zero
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
  · exact Walk.esc_not_halts (checkL_spec h).1 q t he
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
