import Utmost.Cell
import Utmost.Route

/-!
# Enumerating the machines a class theorem has to cover

`Route.decidedBy_of_core` decides a class once every machine of its core is
decided: the machines whose states all reach each other, with a halting
transition, that no route accepts. This file is the step from a table of
decided machines to that hypothesis. It gives a decider for the irreducible
machines of a class with a halting transition (`Enum.coreDecide`) and its
correctness from kernel checks cut into chunks (`Enum.decided_of_covered`),
for any number of states and symbols.

**The skeleton.** The skeleton of a table is what it says about states alone:
for each cell, in row-major order, `0` for a halt and `q + 1` for a step to
state `q` (`skelDigit`). Whether a table has a halting transition, whether its
states all reach each other, and how its states are numbered are all read off
the skeleton, so the walk settles them before a single write or move is
chosen.

**Normal form.** A skeleton is normal if its states are numbered in the order
in which reading the cells first mentions them, state `0` first, and every
state has been mentioned by the time its row is read (`scan`, `Normal`). An
irreducible machine is a relabelling of a normal one: while reading finds a
state numbered too high, exchanging it with the number it should have leaves
everything read so far as it was and makes the read part longer
(`scanLen_lt_of_swap`); and reading can only get stuck on a row whose state
was never mentioned when the states mentioned so far form a closed set
(`closed_of_stuck`, `not_stuck_of_irreducible`). `canonFuel` is the decider
that follows the exchanges, `canonFuel_correct` its correctness.

**Least forms.** A machine has up to `2 · m · (n - 1)!` normal forms: one for
each state taken as state `0`, each reflected or not, each with its symbols
renamed. Tables are ordered by `key`, the skeleton first and the code of
`Utmost/Cell.lean` after it, and a normal table is left to another one when a
symmetry of a list `syms` takes it to a normal table with a smaller key
(`lowersK`). `descend` follows such symmetries down and then asks the routes
and the certificates; `descend_correct` is its correctness, by induction on
the key, from a `Row` for every normal irreducible table with a halting
transition.

**The walk.** `skelSweep` walks the tree of skeletons digit by digit and
leaves a subtree as soon as it is not normal. A complete skeleton is dropped
if it has no halting transition, or a closed set of states, or a symmetry
that takes it to a smaller normal skeleton (`skelLeaf`); these are decided
once for all the tables that share it. For a skeleton that is kept,
`fillSweep` walks the tables over it, cell by cell, with the symmetries that
fix the skeleton acting on the digits as in `Cell.sweep`. A table that is
reached is tested by `leaf`, which is given the state the walk threads: in a
chunk that state is a list of hints, one for each table in the order of the
walk (`hintLeaf`). A tool that runs the same walk with another `leaf`
collects the tables in the same order.

**Chunks.** A chunk is a range of keys with the hints of its tables, and
`Chunk.check` is one walk clipped to the range. A hint names the route that
accepts the table, or says that the table passes by the witness filed under
its code, or that it is a hole. What a witness is and how it is checked is a
parameter, a `Kind`: a certificate of `Utmost/Cell.lean`, or the tables a
route's search would find, so that the kernel checks them and does not
search. A chunk can also be a gap, which checks nothing.
`decided_of_covered` assembles chunks that reach the last key into a decider
that is right wherever the chunks leave nothing open (`Open`: a table in a
gap or listed as a hole); `decided_of_closed` is the case with no gap and no
hole. `Covered.join` lets a class with more chunks than one module can name
be assembled from groups of them.

Nothing here is specific to a class. The kernel never evaluates the decider:
it evaluates `Chunk.check`.
-/

namespace Utmost

namespace Enum

variable {m n : Nat}

/-! ## Skeletons -/

/-- `0` for a halt and `q + 1` for a step to state `q`. -/
def skelCode : Action m n → Nat
  | .halt => 0
  | .step _ _ q => q.val + 1

theorem skelCode_le (a : Action m n) : skelCode a ≤ m := by
  cases a with
  | halt => exact Nat.zero_le _
  | step w d q => exact q.isLt

/-- The skeleton digit of cell `i` of a machine, cells in row-major order. -/
def skelDigit [NeZero m] [NeZero n] (M : TM m n) (i : Nat) : Nat :=
  skelCode (M.trans (Cell.fin m (i / n)) (Cell.fin n (i % n)))

theorem skelDigit_le [NeZero m] [NeZero n] (M : TM m n) (i : Nat) : skelDigit M i ≤ m :=
  skelCode_le _

theorem cell_div [NeZero n] (q : Fin m) (s : Fin n) : (q.val * n + s.val) / n = q.val := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt s.isLt, Nat.zero_add]

theorem cell_mod [NeZero n] (q : Fin m) (s : Fin n) : (q.val * n + s.val) % n = s.val := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]

/-- The digit of the cell of state `q` and symbol `s`. -/
theorem skelDigit_cell [NeZero m] [NeZero n] (M : TM m n) (q : Fin m) (s : Fin n) :
    skelDigit M (q.val * n + s.val) = skelCode (M.trans q s) := by
  rw [skelDigit, cell_div, cell_mod, Cell.fin_val, Cell.fin_val]

/-- A halting cell has code `0`. -/
theorem cellCode_of_skel_zero [NeZero m] [NeZero n] (M : TM m n) (i : Nat)
    (h : skelDigit M i = 0) : Cell.cellCode M i = 0 := by
  unfold skelDigit at h
  unfold Cell.cellCode
  cases ha : M.trans (Cell.fin m (i / n)) (Cell.fin n (i % n)) with
  | halt => rfl
  | step w d q =>
    rw [ha] at h
    exact absurd h (Nat.succ_ne_zero _)

/-- A cell that steps to state `s` has code `wd · m + (s + 1)`, where `wd` is
    the write and the move, below `2 · n`. -/
theorem cellCode_of_skel_succ [NeZero m] [NeZero n] (M : TM m n) (i s : Nat)
    (h : skelDigit M i = s + 1) : ∃ wd, wd < 2 * n ∧ Cell.cellCode M i = wd * m + (s + 1) := by
  unfold skelDigit at h
  unfold Cell.cellCode
  cases ha : M.trans (Cell.fin m (i / n)) (Cell.fin n (i % n)) with
  | halt =>
    rw [ha] at h
    exact absurd h.symm (Nat.succ_ne_zero _)
  | step w d q =>
    rw [ha] at h
    have hq : q.val = s := Nat.succ.inj h
    refine ⟨2 * w.val + Cell.dirCode d, ?_, ?_⟩
    · have hd : Cell.dirCode d ≤ 1 := by cases d <;> decide
      have := w.isLt
      omega
    · show (2 * w.val + Cell.dirCode d) * m + q.val + 1 = (2 * w.val + Cell.dirCode d) * m + (s + 1)
      rw [hq, Nat.add_assoc]

/-! ## Reading a skeleton -/

/-- What reading a skeleton in cell order finds: nothing wrong, or a state
    numbered `b` where `a` is the next number free, or a row whose state no
    cell before it mentions. -/
inductive Scan where
  | ok
  | swap (a b : Nat)
  | stuck
  deriving DecidableEq

/-- Read `r` cells of the skeleton `f` from cell `i` on, the largest state
    mentioned so far being `mx`. -/
def scan (f : Nat → Nat) (n : Nat) : Nat → Nat → Nat → Scan
  | 0, _, _ => .ok
  | r + 1, i, mx =>
    if i % n = 0 ∧ mx < i / n then .stuck
    else if mx + 2 < f i then .swap (mx + 1) (f i - 1)
    else scan f n r (i + 1) (max mx (f i - 1))

/-- How many cells `scan` reads before it stops. -/
def scanLen (f : Nat → Nat) (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | r + 1, i, mx =>
    if i % n = 0 ∧ mx < i / n then 0
    else if mx + 2 < f i then 0
    else scanLen f n r (i + 1) (max mx (f i - 1)) + 1

theorem scanLen_le (f : Nat → Nat) (n : Nat) : ∀ r i mx, scanLen f n r i mx ≤ r
  | 0, _, _ => Nat.le_refl 0
  | r + 1, i, mx => by
    unfold scanLen
    split
    · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (scanLen_le f n r _ _)

/-- A read that got through every cell found nothing wrong. -/
theorem scan_ok_of_len (f : Nat → Nat) (n : Nat) :
    ∀ r i mx, r ≤ scanLen f n r i mx → scan f n r i mx = .ok
  | 0, _, _, _ => rfl
  | r + 1, i, mx, h => by
    unfold scanLen at h
    unfold scan
    split
    · rw [if_pos (by assumption)] at h
      exact absurd h (Nat.not_succ_le_zero r)
    · rw [if_neg (by assumption)] at h
      split
      · rw [if_pos (by assumption)] at h
        exact absurd h (Nat.not_succ_le_zero r)
      · rw [if_neg (by assumption)] at h
        exact scan_ok_of_len f n r _ _ (Nat.le_of_succ_le_succ h)

/-- `scan` looks only at the cells it reads. -/
theorem scan_congr {f g : Nat → Nat} (n : Nat) :
    ∀ r i mx, (∀ j, i ≤ j → j < i + r → f j = g j) → scan f n r i mx = scan g n r i mx
  | 0, _, _, _ => rfl
  | r + 1, i, mx, h => by
    have hi : f i = g i := h i (Nat.le_refl i) (by omega)
    unfold scan
    rw [hi, scan_congr n r (i + 1) _ fun j h1 h2 => h j (by omega) (by omega)]

/-- A skeleton whose states are numbered in the order in which its cells
    first mention them, every state before its own row. -/
def Normal [NeZero m] [NeZero n] (M : TM m n) : Prop :=
  scan (skelDigit M) n (m * n) 0 0 = .ok

/-- `Normal`, computed. -/
def normalB [NeZero m] [NeZero n] (M : TM m n) : Bool :=
  match scan (skelDigit M) n (m * n) 0 0 with
  | .ok => true
  | _ => false

theorem normal_of_normalB [NeZero m] [NeZero n] {M : TM m n} (h : normalB M = true) :
    Normal M := by
  unfold normalB at h
  unfold Normal
  cases hs : scan (skelDigit M) n (m * n) 0 0 with
  | ok => rfl
  | swap a b => rw [hs] at h; exact absurd h Bool.false_ne_true
  | stuck => rw [hs] at h; exact absurd h Bool.false_ne_true

/-- The exchange of the state numbers `a` and `b` on a skeleton digit. -/
def relS (a b d : Nat) : Nat :=
  if d = b + 1 then a + 1 else if d = a + 1 then b + 1 else d

/-- The next cell is in the same row unless it starts one. -/
theorem succ_div_of_mod {n i : Nat} (h : (i + 1) % n ≠ 0) : (i + 1) / n = i / n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · have h1 := Nat.div_add_mod i n
    have h2 := Nat.mod_lt i hn
    have h3 : i / n * n ≤ i := Nat.div_mul_le_self i n
    have h4 : n * (i / n) = i / n * n := Nat.mul_comm _ _
    by_cases h5 : i % n + 1 < n
    · exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
    · have h6 : i + 1 = n * (i / n + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      rw [h6, Nat.mul_mod_right] at h
      exact absurd rfl h

/-- **An exchange makes the read part longer.** If reading `f` stops at a
    state numbered `b` where `a` is free, and `g` is `f` with `a` and `b`
    exchanged, as far as the rows below `a` go, then reading `g` gets
    further. Also `a < b`, `a` is above every state mentioned before, and
    `b` is a state some cell mentions. -/
theorem scanLen_lt_of_swap {f g : Nat → Nat} {n a b : Nat}
    (hg : ∀ j, j / n < a → g j = relS a b (f j)) :
    ∀ r i mx, (i % n ≠ 0 → i / n ≤ mx) → scan f n r i mx = .swap a b →
      mx < a ∧ a < b ∧ (∃ j, f j = b + 1) ∧ scanLen f n r i mx < scanLen g n r i mx
  | 0, _, _, _, h => nomatch h
  | r + 1, i, mx, hrow, h => by
    unfold scan at h
    by_cases h1 : i % n = 0 ∧ mx < i / n
    · rw [if_pos h1] at h
      exact nomatch h
    · rw [if_neg h1] at h
      have hi : i / n ≤ mx := by
        by_cases h0 : i % n = 0
        · exact Nat.le_of_not_lt fun hlt => h1 ⟨h0, hlt⟩
        · exact hrow h0
      by_cases h2 : mx + 2 < f i
      · rw [if_pos h2] at h
        injection h with ha hb
        have hgi : g i = a + 1 := by
          rw [hg i (by omega), relS, if_pos (by omega)]
        have hlf : scanLen f n (r + 1) i mx = 0 := by
          unfold scanLen
          rw [if_neg h1, if_pos h2]
        have hlg : 0 < scanLen g n (r + 1) i mx := by
          unfold scanLen
          rw [if_neg h1, if_neg (by omega)]
          exact Nat.succ_pos _
        rw [hlf]
        exact ⟨by omega, by omega, ⟨i, by omega⟩, hlg⟩
      · rw [if_neg h2] at h
        obtain ⟨ih1, ih2, ⟨j3, hj3⟩, ih4⟩ := scanLen_lt_of_swap hg r (i + 1) (max mx (f i - 1))
          (fun h0 => by rw [succ_div_of_mod h0]; omega) h
        have hgi : g i = f i := by
          rw [hg i (by omega), relS, if_neg (by omega), if_neg (by omega)]
        have hlf : scanLen f n (r + 1) i mx = scanLen f n r (i + 1) (max mx (f i - 1)) + 1 := by
          rw [scanLen, if_neg h1, if_neg h2]
        have hlg : scanLen g n (r + 1) i mx = scanLen g n r (i + 1) (max mx (f i - 1)) + 1 := by
          rw [scanLen, if_neg h1, hgi, if_neg h2]
        rw [hlf, hlg]
        exact ⟨by omega, ih2, ⟨j3, hj3⟩, by omega⟩

/-- Reading gets stuck only on a machine with a closed set of states: the
    states mentioned so far, when every row of theirs has been read and the
    next row belongs to none of them. -/
theorem closed_of_stuck [NeZero m] [NeZero n] (M : TM m n) :
    ∀ r i mx, r + i = m * n → (∀ j, j < i → skelDigit M j ≤ mx + 1) →
      scan (skelDigit M) n r i mx = .stuck →
      ∃ mx' q0, mx' < q0 ∧ q0 < m ∧ Closed M (fun q => decide (q.val ≤ mx'))
  | 0, _, _, _, _, h => nomatch h
  | r + 1, i, mx, hri, hinv, h => by
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    unfold scan at h
    by_cases h1 : i % n = 0 ∧ mx < i / n
    · have hi : i < m * n := by omega
      refine ⟨mx, i / n, h1.2, (Nat.div_lt_iff_lt_mul hn).mpr hi, ?_⟩
      intro q s w d q' hp htr
      have hq : q.val ≤ mx := of_decide_eq_true hp
      have hlt : q.val * n + s.val < i := by
        have h3 : (q.val + 1) * n ≤ i / n * n := Nat.mul_le_mul_right n (by omega)
        have h4 : i / n * n ≤ i := Nat.div_mul_le_self i n
        have h5 := s.isLt
        rw [Nat.succ_mul] at h3
        omega
      have hd := hinv _ hlt
      rw [skelDigit_cell, htr] at hd
      exact decide_eq_true (Nat.le_of_succ_le_succ hd)
    · rw [if_neg h1] at h
      by_cases h2 : mx + 2 < skelDigit M i
      · rw [if_pos h2] at h
        exact nomatch h
      · rw [if_neg h2] at h
        exact closed_of_stuck M r (i + 1) _ (by omega) (fun j hj => by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
          · have := hinv j hlt
            omega
          · subst heq
            omega) h

/-- **Reading an irreducible machine never gets stuck.** -/
theorem not_stuck_of_irreducible [NeZero m] [NeZero n] {M : TM m n} (hirr : Irreducible M) :
    scan (skelDigit M) n (m * n) 0 0 ≠ .stuck := by
  intro h
  obtain ⟨mx, q0, h1, h2, hcl⟩ := closed_of_stuck M (m * n) 0 0 rfl
    (fun j hj => absurd hj (Nat.not_lt_zero j)) h
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rcases hirr _ hcl with hall | hnone
  · have := of_decide_eq_true (hall ⟨q0, h2⟩)
    have : q0 ≤ mx := this
    omega
  · have := hnone ⟨0, hm⟩
    have h0 : decide ((0 : Nat) ≤ mx) = true := decide_eq_true (Nat.zero_le _)
    exact absurd (h0.symm.trans this) Bool.noConfusion

/-! ## Symmetries on skeletons -/

/-- What a symmetry does to a skeleton digit. -/
def smapOf [NeZero m] [NeZero n] (g : Symmetry m n) : Nat → Nat
  | 0 => 0
  | q + 1 => (g.states.toFun (Cell.fin m q)).val + 1

/-- The skeleton of the image, digit by digit. -/
theorem skelDigit_onTM [NeZero m] [NeZero n] (g : Symmetry m n) (M : TM m n) (i : Nat) :
    skelDigit (g.onTM M) i = smapOf g (skelDigit M (Cell.srcOf g i)) := by
  have h := g.onTM_trans M (g.states.invFun (Cell.fin m (i / n)))
    (g.symbols.invFun (Cell.fin n (i % n)))
  rw [g.states.right_inv, g.symbols.right_inv] at h
  rw [Cell.srcOf, skelDigit_cell, skelDigit, h]
  cases M.trans (g.states.invFun (Cell.fin m (i / n))) (g.symbols.invFun (Cell.fin n (i % n))) with
  | halt => rfl
  | step w d q =>
    show (g.states.toFun q).val + 1 = (g.states.toFun (Cell.fin m q.val)).val + 1
    rw [Cell.fin_val]

/-- A symmetry keeps the states reaching each other. -/
theorem irreducible_onTM [NeZero n] (g : Symmetry m n) {M : TM m n} (h : Irreducible M) :
    Irreducible (g.onTM M) := by
  intro p hp
  have hcl : Closed M (fun q => p (g.states.toFun q)) := by
    intro q s w d q' hq htr
    have ht := g.onTM_trans M q s
    rw [htr] at ht
    exact hp _ _ _ _ _ hq ht
  rcases h _ hcl with hall | hnone
  · exact Or.inl fun q => by
      have := hall (g.states.invFun q)
      rwa [g.states.right_inv] at this
  · exact Or.inr fun q => by
      have := hnone (g.states.invFun q)
      rwa [g.states.right_inv] at this

theorem hasHaltTransB_of_halt {M : TM m n} {q : Fin m} {s : Fin n} (h : M.trans q s = .halt) :
    hasHaltTransB M = true := by
  cases hb : hasHaltTransB M with
  | true => rfl
  | false => exact absurd h (no_halt_trans_of_hasHaltTransB_false M hb q s)

theorem exists_of_anyFin : ∀ {k : Nat} {p : Fin k → Bool}, anyFin k p = true → ∃ i, p i = true
  | 0, _, h => absurd h Bool.false_ne_true
  | k + 1, p, h => by
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · exact ⟨_, h⟩
    · obtain ⟨i, hi⟩ := exists_of_anyFin h
      exact ⟨_, hi⟩

theorem halt_of_hasHaltTransB {M : TM m n} (h : hasHaltTransB M = true) :
    ∃ q s, M.trans q s = .halt := by
  obtain ⟨q, hq⟩ := exists_of_anyFin h
  obtain ⟨s, hs⟩ := exists_of_anyFin hq
  refine ⟨q, s, ?_⟩
  cases htr : M.trans q s with
  | halt => rfl
  | step w d q' =>
    rw [htr] at hs
    exact absurd hs Bool.false_ne_true

/-- A symmetry keeps a halting transition. -/
theorem hasHaltTransB_onTM [NeZero n] (g : Symmetry m n) {M : TM m n}
    (h : hasHaltTransB M = true) : hasHaltTransB (g.onTM M) = true := by
  obtain ⟨q, s, htr⟩ := halt_of_hasHaltTransB h
  have ht := g.onTM_trans M q s
  rw [htr] at ht
  exact hasHaltTransB_of_halt ht

/-- A machine with a halting transition has a skeleton digit `0`. -/
theorem skel_zero_of_hasHalt [NeZero m] [NeZero n] {M : TM m n} (h : hasHaltTransB M = true) :
    ∃ i, i < m * n ∧ skelDigit M i = 0 := by
  obtain ⟨q, s, htr⟩ := halt_of_hasHaltTransB h
  refine ⟨q.val * n + s.val, Cell.cell_lt q s, ?_⟩
  rw [skelDigit_cell, htr]
  rfl

/-! ## The exchange of two states -/

/-- `a` for `b`, `b` for `a`, and every other state for itself. -/
def swapFun (a b q : Fin m) : Fin m :=
  if q = a then b else if q = b then a else q

theorem swapFun_swapFun (a b q : Fin m) : swapFun a b (swapFun a b q) = q := by
  unfold swapFun
  by_cases h1 : q = a
  · rw [if_pos h1]
    by_cases h2 : b = a
    · rw [if_pos h2, h1, h2]
    · rw [if_neg h2, if_pos rfl, h1]
  · rw [if_neg h1]
    by_cases h2 : q = b
    · rw [if_pos h2, if_pos rfl, h2]
    · rw [if_neg h2, if_neg h1, if_neg h2]

/-- The symmetry that exchanges the states numbered `a` and `b` and does
    nothing else; the identity if one of them is not a state. -/
def swapSym (m n a b : Nat) [NeZero n] : Symmetry m n :=
  if h : a < m ∧ b < m then
    { states :=
        { toFun := swapFun ⟨a, h.1⟩ ⟨b, h.2⟩
          invFun := swapFun ⟨a, h.1⟩ ⟨b, h.2⟩
          left_inv := swapFun_swapFun _ _
          right_inv := swapFun_swapFun _ _ }
      symbols := SymbolPerm.refl n
      flip := false }
  else Symmetry.refl m n

/-- The skeleton after an exchange, in the rows below both states. -/
theorem skelDigit_swap [NeZero m] [NeZero n] (M : TM m n) {a b : Nat} (hab : a < b) (hb : b < m)
    (j : Nat) (hj : j / n < a) :
    skelDigit ((swapSym m n a b).onTM M) j = relS a b (skelDigit M j) := by
  have ha : a < m := Nat.lt_trans hab hb
  have hjm : j / n < m := Nat.lt_trans hj ha
  have hfin : (Cell.fin m (j / n)).val = j / n := Nat.mod_eq_of_lt hjm
  have hsrc : Cell.srcOf (swapSym m n a b) j = j := by
    unfold Cell.srcOf swapSym
    rw [dif_pos ⟨ha, hb⟩]
    show (swapFun ⟨a, ha⟩ ⟨b, hb⟩ (Cell.fin m (j / n))).val * n + (Cell.fin n (j % n)).val = j
    have h1 : Cell.fin m (j / n) ≠ ⟨a, ha⟩ := fun h => by
      have : j / n = a := hfin.symm.trans (congrArg Fin.val h)
      omega
    have h2 : Cell.fin m (j / n) ≠ ⟨b, hb⟩ := fun h => by
      have : j / n = b := hfin.symm.trans (congrArg Fin.val h)
      omega
    rw [swapFun, if_neg h1, if_neg h2, hfin]
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    show j / n * n + j % n % n = j
    rw [Nat.mod_mod, Nat.mul_comm]
    exact Nat.div_add_mod j n
  rw [skelDigit_onTM, hsrc]
  have hle := skelDigit_le M j
  generalize skelDigit M j = d at hle
  cases d with
  | zero => rw [relS, if_neg (by omega), if_neg (by omega)]; rfl
  | succ q =>
    have hq : q < m := hle
    show ((swapSym m n a b).states.toFun (Cell.fin m q)).val + 1 = relS a b (q + 1)
    have hfq : Cell.fin m q = ⟨q, hq⟩ := Fin.ext (Nat.mod_eq_of_lt hq)
    unfold swapSym
    rw [dif_pos ⟨ha, hb⟩, hfq]
    show (swapFun ⟨a, ha⟩ ⟨b, hb⟩ ⟨q, hq⟩).val + 1 = relS a b (q + 1)
    unfold swapFun relS
    by_cases h1 : q = a
    · subst h1
      rw [if_pos rfl, if_neg (by omega), if_pos rfl]
    · rw [if_neg (fun h => h1 (congrArg Fin.val h))]
      by_cases h2 : q = b
      · subst h2
        rw [if_pos rfl, if_pos rfl]
      · rw [if_neg (fun h => h2 (congrArg Fin.val h)), if_neg (by omega), if_neg (by omega)]

/-! ## The decider that puts a machine in normal form -/

/-- Follow the exchanges `scan` asks for, at most `fuel` of them, carrying
    the start state along, and hand the machine reached to `leaf`. -/
def canonFuel [NeZero m] [NeZero n] (leaf : TM m n → Fin m → Tape n → Bool) :
    Nat → TM m n → Fin m → Tape n → Bool
  | 0, M, q, t => leaf M q t
  | fuel + 1, M, q, t =>
    match scan (skelDigit M) n (m * n) 0 0 with
    | .swap a b =>
      canonFuel leaf fuel ((swapSym m n a b).onTM M) ((swapSym m n a b).states.toFun q)
        ((swapSym m n a b).onTape t)
    | _ => leaf M q t

/-- **Every irreducible machine is a relabelling of a normal one**, as a
    statement about deciders: if `leaf` decides the normal irreducible
    machines with a halting transition, `canonFuel leaf` with one unit of
    fuel a cell decides every irreducible machine with a halting
    transition. -/
theorem canonFuel_correct [NeZero m] [NeZero n] (leaf : TM m n → Fin m → Tape n → Bool)
    (hleaf : ∀ M : TM m n, Irreducible M → hasHaltTransB M = true → Normal M →
      MachineDecidedBy M (leaf M)) :
    ∀ (fuel : Nat) (M : TM m n), Irreducible M → hasHaltTransB M = true →
      m * n ≤ fuel + scanLen (skelDigit M) n (m * n) 0 0 →
      MachineDecidedBy M (canonFuel leaf fuel M)
  | 0, M, hirr, hh, hlen => by
    rw [Nat.zero_add] at hlen
    exact hleaf M hirr hh (scan_ok_of_len _ _ _ _ _ hlen)
  | fuel + 1, M, hirr, hh, hlen => by
    intro q t
    rw [canonFuel]
    cases hs : scan (skelDigit M) n (m * n) 0 0 with
    | ok => exact hleaf M hirr hh hs q t
    | stuck => exact absurd hs (not_stuck_of_irreducible hirr)
    | swap a b =>
      have hsw := fun (g : Nat → Nat) (hg : ∀ j, j / n < a → g j = relS a b (skelDigit M j)) =>
        scanLen_lt_of_swap hg (m * n) 0 0 (fun h => absurd (Nat.zero_mod n) h) hs
      obtain ⟨_, hab, ⟨j, hj⟩, _⟩ := hsw (fun j => relS a b (skelDigit M j)) (fun _ _ => rfl)
      have hb : b < m := by
        have := skelDigit_le M j
        omega
      obtain ⟨_, _, -, hlt⟩ := hsw (skelDigit ((swapSym m n a b).onTM M))
        (fun j hj => skelDigit_swap M hab hb j hj)
      exact machineDecidedBy_of_onTM (swapSym m n a b)
        (canonFuel_correct leaf hleaf fuel _ (irreducible_onTM _ hirr) (hasHaltTransB_onTM _ hh)
          (by omega)) q t

/-! ## Keys, and the descent to the least form -/

/-- The skeleton of a machine as one number, cell `(0, 0)` the most
    significant digit, in base `m + 1`. -/
def skelPack [NeZero m] [NeZero n] (M : TM m n) : Nat :=
  Cell.pack (m + 1) (m * n) (skelDigit M)

theorem skelPack_lt [NeZero m] [NeZero n] (M : TM m n) : skelPack M < (m + 1) ^ (m * n) :=
  Cell.pack_lt (Nat.succ_pos m) _ _ fun i _ => Nat.lt_succ_of_le (skelDigit_le M i)

/-- The number tables are ordered by: the skeleton first, the code after. -/
def key [NeZero m] [NeZero n] (M : TM m n) : Nat :=
  skelPack M * Cell.radix m n ^ (m * n) + M.code

theorem key_lt [NeZero m] [NeZero n] (M : TM m n) :
    key M < (m + 1) ^ (m * n) * Cell.radix m n ^ (m * n) := by
  have h1 : skelPack M + 1 ≤ (m + 1) ^ (m * n) := skelPack_lt M
  have h2 := M.code_lt
  have h3 := Nat.mul_le_mul_right (Cell.radix m n ^ (m * n)) h1
  rw [Nat.succ_mul] at h3
  unfold key
  omega

/-- A smaller skeleton is a smaller key. -/
theorem key_lt_of_skelPack_lt [NeZero m] [NeZero n] {M M' : TM m n}
    (h : skelPack M' < skelPack M) : key M' < key M := by
  have h2 := M'.code_lt
  have h3 := Nat.mul_le_mul_right (Cell.radix m n ^ (m * n)) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at h3
  unfold key
  omega

/-- The same skeleton and a smaller code is a smaller key. -/
theorem key_lt_of_code_lt [NeZero m] [NeZero n] {M M' : TM m n}
    (hs : skelPack M' = skelPack M) (h : M'.code < M.code) : key M' < key M := by
  unfold key
  rw [hs]
  exact Nat.add_lt_add_left h _

/-- Whether the symmetry `g` takes `M` to a normal table with a smaller
    key. -/
def lowersK [NeZero m] [NeZero n] (g : Symmetry m n) (M : TM m n) : Bool :=
  Nat.blt (key (g.onTM M)) (key M) && normalB (g.onTM M)

/-- What has to hold of one normal table: a symmetry of `syms` takes it to a
    normal table with a smaller key, or a route accepts it, or the decider
    `rest` is right for it. -/
def Row [NeZero m] [NeZero n] (syms : List (Symmetry m n)) (L : List (Route m n))
    (rest : TM m n → Fin m → Tape n → Bool) (M : TM m n) : Prop :=
  syms.any (fun g => lowersK g M) = true ∨ Route.accepts L M = true ∨
    MachineDecidedBy M (rest M)

/-- Move to a normal table with a smaller key while a symmetry of `syms`
    gives one, at most `fuel` times, carrying the start configuration along;
    then the first route that accepts the table answers, and `rest` if none
    does. -/
def descend [NeZero m] [NeZero n] (syms : List (Symmetry m n)) (L : List (Route m n))
    (rest : TM m n → Fin m → Tape n → Bool) : Nat → TM m n → Fin m → Tape n → Bool
  | 0, _, _, _ => false
  | fuel + 1, M, q, t =>
    match syms.find? (fun g => lowersK g M) with
    | some g => descend syms L rest fuel (g.onTM M) (g.states.toFun q) (g.onTape t)
    | none => Route.first L rest M q t

theorem descend_correct [NeZero m] [NeZero n] (syms : List (Symmetry m n))
    (L : List (Route m n)) (hL : Route.AllSound L) (rest : TM m n → Fin m → Tape n → Bool)
    (hrow : ∀ M : TM m n, Irreducible M → hasHaltTransB M = true → Normal M →
      Row syms L rest M) :
    ∀ (fuel : Nat) (M : TM m n), key M < fuel → Irreducible M → hasHaltTransB M = true →
      Normal M → MachineDecidedBy M (descend syms L rest fuel M)
  | 0, M, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, M, h, hirr, hh, hn => by
    intro q t
    rw [descend]
    cases hf : syms.find? (fun g => lowersK g M) with
    | some g =>
      have hl : lowersK g M = true :=
        List.find?_some (p := fun g : Symmetry m n => lowersK g M) hf
      obtain ⟨hk, hnb⟩ := (Bool.and_eq_true _ _).mp hl
      exact machineDecidedBy_of_onTM g
        (descend_correct syms L hL rest hrow fuel (g.onTM M)
          (Nat.lt_of_lt_of_le (Nat.blt_eq.mp hk) (Nat.le_of_lt_succ h))
          (irreducible_onTM g hirr) (hasHaltTransB_onTM g hh) (normal_of_normalB hnb)) q t
    | none =>
      have hany : syms.any (fun g => lowersK g M) = false := by
        rw [List.any_eq_false]
        exact fun g hg => List.find?_eq_none.mp hf g hg
      refine Route.first_sound L hL rest M (fun hacc => ?_) q t
      rcases hrow M hirr hh hn with hr | hr | hr
      · exact absurd (hany.symm.trans hr) Bool.false_ne_true
      · exact absurd (hacc.symm.trans hr) Bool.false_ne_true
      · exact hr

/-- **The decider for the core of a class:** put the machine in normal form,
    go down to a table no symmetry of `syms` lowers, and let the first route
    that accepts it answer, or `rest` if none does. -/
def coreDecide [NeZero m] [NeZero n] (syms : List (Symmetry m n)) (L : List (Route m n))
    (rest : TM m n → Fin m → Tape n → Bool) : TM m n → Fin m → Tape n → Bool :=
  canonFuel (fun M => descend syms L rest (key M + 1) M) (m * n)

/-- A row for every normal irreducible table with a halting transition
    decides every irreducible machine with a halting transition. -/
theorem coreDecide_correct [NeZero m] [NeZero n] (syms : List (Symmetry m n))
    (L : List (Route m n)) (hL : Route.AllSound L) (rest : TM m n → Fin m → Tape n → Bool)
    (hrow : ∀ M : TM m n, Irreducible M → hasHaltTransB M = true → Normal M →
      Row syms L rest M)
    (M : TM m n) (hirr : Irreducible M) (hh : hasHaltTransB M = true) :
    MachineDecidedBy M (coreDecide syms L rest M) :=
  canonFuel_correct _
    (fun M hirr hh hn =>
      descend_correct syms L hL rest hrow (key M + 1) M (Nat.lt_succ_self _) hirr hh hn)
    (m * n) M hirr hh (Nat.le_add_right _ _)

/-! ## Tools of the walk

The kernel evaluates lazily and does not remember what an argument came to,
so a number that a function computes and passes on is computed again
wherever it is used. `force` and `forceList` make the kernel evaluate a
number before it goes on, and `filterK` hands a list on only once it is
built. -/

/-- `k x`, with `x` evaluated first. -/
def force {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | y + 1 => k (y + 1)

theorem force_eq {α : Type} (x : Nat) (k : Nat → α) : force x k = k x := by
  cases x <;> rfl

/-- `k l`, with every number of `l` evaluated first. -/
def forceList {α : Type} : List Nat → (List Nat → α) → α
  | [], k => k []
  | x :: xs, k => force x fun x' => forceList xs fun xs' => k (x' :: xs')

theorem forceList_eq {α : Type} : ∀ (l : List Nat) (k : List Nat → α), forceList l k = k l
  | [], _ => rfl
  | x :: xs, k => by
    rw [forceList, force_eq, forceList_eq xs]

/-- `k` on the members of `l` that pass `f`, put in front of `acc`. -/
def filterK {α β : Type} (f : α → Bool) : List α → List α → (List α → β) → β
  | [], acc, k => k acc
  | x :: xs, acc, k => bif f x then filterK f xs (x :: acc) k else filterK f xs acc k

theorem filterK_spec {α β : Type} (f : α → Bool) :
    ∀ (l acc : List α) (k : List α → β),
      ∃ out, filterK f l acc k = k out ∧ ∀ x, x ∈ out → x ∈ acc ∨ (x ∈ l ∧ f x = true)
  | [], acc, k => ⟨acc, rfl, fun _ hx => Or.inl hx⟩
  | y :: ys, acc, k => by
    rw [filterK]
    cases hf : f y with
    | true =>
      obtain ⟨out, h1, h2⟩ := filterK_spec f ys (y :: acc) k
      refine ⟨out, h1, fun x hx => ?_⟩
      rcases h2 x hx with h | h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr ⟨h ▸ List.mem_cons_self, h ▸ hf⟩
        · exact Or.inl h
      · exact Or.inr ⟨List.mem_cons_of_mem _ h.1, h.2⟩
    | false =>
      obtain ⟨out, h1, h2⟩ := filterK_spec f ys acc k
      refine ⟨out, h1, fun x hx => ?_⟩
      rcases h2 x hx with h | h
      · exact Or.inl h
      · exact Or.inr ⟨List.mem_cons_of_mem _ h.1, h.2⟩

/-- Run `body` on `d, d + 1, …, d + k - 1` in turn, each on the state the one
    before left; `none` as soon as one fails. -/
def loop {σ : Type} (body : Nat → σ → Option σ) : Nat → Nat → σ → Option σ
  | 0, _, s => some s
  | k + 1, d, s =>
    match body d s with
    | none => none
    | some s' => force (d + 1) fun d' => loop body k d' s'

/-- A loop that came through ran its body on every number of its range. -/
theorem loop_spec {σ : Type} {body : Nat → σ → Option σ} :
    ∀ (k d : Nat) (s s' : σ), loop body k d s = some s' →
      ∀ x, d ≤ x → x < d + k → ∃ s1 s2, body x s1 = some s2
  | 0, d, _, _, _, x, h1, h2 => absurd h2 (Nat.not_lt.mpr h1)
  | k + 1, d, s, s', h, x, h1, h2 => by
    rw [loop] at h
    cases hb : body d s with
    | none => rw [hb] at h; exact nomatch h
    | some s1 =>
      rw [hb] at h
      have h : force (d + 1) (fun d' => loop body k d' s1) = some s' := h
      rw [force_eq] at h
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt
      · exact ⟨s, s1, heq ▸ hb⟩
      · exact loop_spec k (d + 1) s1 s' h x hlt (by omega)

/-- `f` holds somewhere in `0, …, k - 1`. -/
def anyBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, f => f k || anyBelow k f

theorem anyBelow_spec {f : Nat → Bool} : ∀ k : Nat, anyBelow k f = true → ∃ d, d < k ∧ f d = true
  | 0, h => absurd h Bool.false_ne_true
  | k + 1, h => by
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · exact ⟨k, Nat.lt_succ_self k, h⟩
    · obtain ⟨d, hd, hf⟩ := anyBelow_spec k h
      exact ⟨d, Nat.lt_succ_of_lt hd, hf⟩

theorem cond_some {α : Type} {b : Bool} {x y : Option α} {z : α}
    (h : (bif b then x else y) = some z) : (b = true ∧ x = some z) ∨ (b = false ∧ y = some z) := by
  cases b
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, h⟩

/-- The digits `p`, latest first, are the first values of `f`. -/
def Agree (f : Nat → Nat) : List Nat → Prop
  | [] => True
  | d :: p => d = f p.length ∧ Agree f p

theorem Agree.getD {f : Nat → Nat} :
    ∀ {p : List Nat}, Agree f p → ∀ i, i < p.length → p.getD (p.length - 1 - i) 0 = f i
  | [], _, i, hi => absurd hi (Nat.not_lt_zero i)
  | d :: p, h, i, hi => by
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inr heq =>
      subst heq
      have h0 : (d :: p).length - 1 - p.length = 0 := by
        show p.length + 1 - 1 - p.length = 0
        omega
      rw [h0]
      exact h.1
    | inl hlt =>
      have h1 : (d :: p).length - 1 - i = (p.length - 1 - i) + 1 := by
        show p.length + 1 - 1 - i = (p.length - 1 - i) + 1
        omega
      rw [h1]
      exact Agree.getD h.2 i hlt

theorem pack_congr {r : Nat} {f g : Nat → Nat} :
    ∀ k : Nat, (∀ i, i < k → f i = g i) → Cell.pack r k f = Cell.pack r k g
  | 0, _ => rfl
  | k + 1, h => by
    show Cell.pack r k f * r + f k = Cell.pack r k g * r + g k
    rw [pack_congr k fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)]

theorem cmpDigits_congr {f f' g g' : Nat → Nat} :
    ∀ k : Nat, (∀ i, i < k → f i = f' i) → (∀ i, i < k → g i = g' i) →
      Cell.cmpDigits f g k = Cell.cmpDigits f' g' k
  | 0, _, _ => rfl
  | k + 1, hf, hg => by
    rw [Cell.cmpDigits, Cell.cmpDigits,
      cmpDigits_congr k (fun i hi => hf i (Nat.lt_succ_of_lt hi))
        (fun i hi => hg i (Nat.lt_succ_of_lt hi)),
      hf k (Nat.lt_succ_self k), hg k (Nat.lt_succ_self k)]

/-- The numbers whose first `j` digits are given are one block of `r ^ k`
    consecutive numbers, `k` the digits left. -/
theorem pack_range {r : Nat} (hr : 0 < r) (f : Nat → Nat) (j k : Nat)
    (hf : ∀ i, f i < r) :
    Cell.pack r j f * r ^ k ≤ Cell.pack r (j + k) f ∧
      Cell.pack r (j + k) f < (Cell.pack r j f + 1) * r ^ k := by
  have ht := Cell.pack_lt hr k (fun i => f (j + i)) fun i _ => hf (j + i)
  rw [Cell.pack_add, Nat.succ_mul]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ht _⟩

/-! ## What is read off a skeleton

A skeleton is held as the list `P` of its digits, the last cell first, as
the walk builds it; `K` is the number of cells. -/

/-- No cell of the skeleton halts. -/
def noHaltS (P : List Nat) (K : Nat) : Bool :=
  Cell.allBelow K fun i => !(Nat.beq (P.getD (K - 1 - i) 0) 0)

/-- Whether state `q` is in the set of states `mask`. -/
def bitOf (mask q : Nat) : Bool :=
  Nat.beq (mask / 2 ^ q % 2) 1

/-- No cell of a state in `mask` steps to a state outside it. -/
def closedS (P : List Nat) (K n mask : Nat) : Bool :=
  Cell.allBelow K fun i =>
    !(bitOf mask (i / n)) || Nat.beq (P.getD (K - 1 - i) 0) 0 ||
      bitOf mask (P.getD (K - 1 - i) 0 - 1)

/-- Some set of states that is neither empty nor all of them is closed. -/
def reducibleS (P : List Nat) (m n : Nat) : Bool :=
  anyBelow (2 ^ m) fun mask =>
    anyBelow m (fun q => bitOf mask q) && anyBelow m (fun q => !(bitOf mask q)) &&
      closedS P (m * n) n mask

/-- The skeleton digit of an action code. -/
def skelOfCode (m : Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => c % m + 1

/-- Digit `i` of the image of the skeleton `P` under the digit symmetry `t`. -/
def imgS (t : Cell.DSym) (P : List Nat) (m K i : Nat) : Nat :=
  skelOfCode m (t.cmap.getD (P.getD (K - 1 - t.src.getD i 0) 0) 0)

/-- The image of the skeleton under `t` is a smaller skeleton and normal. -/
def skelLowers (t : Cell.DSym) (P : List Nat) (m n : Nat) : Bool :=
  (match Cell.cmpDigits (imgS t P m (m * n)) (fun i => P.getD (m * n - 1 - i) 0) (m * n) with
    | .lt => true
    | _ => false) &&
  match scan (imgS t P m (m * n)) n (m * n) 0 0 with
  | .ok => true
  | _ => false

/-- The image of the skeleton under `t` is the skeleton. -/
def skelFixes (t : Cell.DSym) (P : List Nat) (m n : Nat) : Bool :=
  Cell.allBelow (m * n) fun i => Nat.beq (imgS t P m (m * n) i) (P.getD (m * n - 1 - i) 0)

/-- The skeleton digit of the image of an action code is the image of its
    skeleton digit. -/
theorem skelOfCode_cmapOf [NeZero m] [NeZero n] (g : Symmetry m n) (d : Nat) :
    skelOfCode m (Cell.cmapOf g d) = smapOf g d := by
  cases d with
  | zero => rfl
  | succ q =>
    have hfin : Cell.fin m (q % m) = Cell.fin m q := Fin.ext (Nat.mod_mod _ _)
    show skelOfCode m (Cell.actionCode (Cell.relabel g
      (.step (Cell.fin n (q / m / 2)) (match q / m % 2 with | 0 => .L | _ => .R)
        (Cell.fin m (q % m))))) = (g.states.toFun (Cell.fin m q)).val + 1
    rw [hfin]
    show skelOfCode m ((2 * _ + Cell.dirCode _) * m + (g.states.toFun (Cell.fin m q)).val + 1) =
      (g.states.toFun (Cell.fin m q)).val + 1
    show ((2 * _ + Cell.dirCode _) * m + (g.states.toFun (Cell.fin m q)).val) % m + 1 =
      (g.states.toFun (Cell.fin m q)).val + 1
    rw [Nat.add_comm _ (g.states.toFun (Cell.fin m q)).val, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (g.states.toFun (Cell.fin m q)).isLt]

section Skeleton

variable [NeZero m] [NeZero n]

/-- `P` is the skeleton of `M`. -/
def IsS (M : TM m n) (P : List Nat) : Prop :=
  ∀ i, i < m * n → P.getD (m * n - 1 - i) 0 = skelDigit M i

theorem noHaltS_false {M : TM m n} {P : List Nat} (hP : IsS M P) (hh : hasHaltTransB M = true) :
    noHaltS P (m * n) = false := by
  cases hb : noHaltS P (m * n) with
  | false => rfl
  | true =>
    obtain ⟨i, hi, h0⟩ := skel_zero_of_hasHalt hh
    have := Cell.allBelow_spec _ hb i hi
    rw [hP i hi, h0] at this
    exact absurd this Bool.false_ne_true

theorem reducibleS_false {M : TM m n} {P : List Nat} (hP : IsS M P) (hirr : Irreducible M) :
    reducibleS P m n = false := by
  cases hb : reducibleS P m n with
  | false => rfl
  | true =>
    obtain ⟨mask, _, hmask⟩ := anyBelow_spec _ hb
    obtain ⟨h12, hcl⟩ := (Bool.and_eq_true _ _).mp hmask
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12
    obtain ⟨q1, hq1, hb1⟩ := anyBelow_spec _ h1
    obtain ⟨q2, hq2, hb2⟩ := anyBelow_spec _ h2
    have hclosed : Closed M (fun q => bitOf mask q.val) := by
      intro q s w d q' hq htr
      have h := Cell.allBelow_spec _ hcl (q.val * n + s.val) (Cell.cell_lt q s)
      rw [hP _ (Cell.cell_lt q s), skelDigit_cell, htr, cell_div] at h
      have hq' : bitOf mask q.val = true := hq
      rw [hq'] at h
      exact h
    rcases hirr _ hclosed with hall | hnone
    · have := hall ⟨q2, hq2⟩
      have h' : bitOf mask q2 = true := this
      rw [h'] at hb2
      exact absurd hb2 Bool.false_ne_true
    · have := hnone ⟨q1, hq1⟩
      have h' : bitOf mask q1 = false := this
      rw [h'] at hb1
      exact absurd hb1 Bool.false_ne_true

/-- The image of the skeleton under a digit symmetry is the skeleton of the
    image of the machine. -/
theorem imgS_eq {g : Symmetry m n} {t : Cell.DSym} (hv : t.valid g = true) {M : TM m n}
    {P : List Nat} (hP : IsS M P) (i : Nat) (hi : i < m * n) :
    imgS t P m (m * n) i = skelDigit (g.onTM M) i := by
  have hv' := (Bool.and_eq_true _ _).mp hv
  have hsrc : t.src.getD i 0 = Cell.srcOf g i :=
    Nat.eq_of_beq_eq_true (Cell.allBelow_spec _ hv'.1 i hi)
  have hs : Cell.srcOf g i < m * n := Cell.cell_lt _ _
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hrad : skelDigit M (Cell.srcOf g i) < Cell.radix m n := by
    have h1 := skelDigit_le M (Cell.srcOf g i)
    have h2 : m * 1 ≤ m * n := Nat.mul_le_mul_left m hn
    unfold Cell.radix
    rw [Nat.mul_assoc]
    omega
  have hcm : t.cmap.getD (skelDigit M (Cell.srcOf g i)) 0 =
      Cell.cmapOf g (skelDigit M (Cell.srcOf g i)) :=
    Nat.eq_of_beq_eq_true (Cell.allBelow_spec _ hv'.2 _ hrad)
  rw [imgS, hsrc, hP _ hs, hcm, skelOfCode_cmapOf, skelDigit_onTM]

theorem normalB_of_normal {M : TM m n} (h : Normal M) : normalB M = true := by
  unfold normalB
  rw [h]

/-- A symmetry that takes the skeleton to a smaller normal one lowers every
    table over it. -/
theorem lowersK_of_skelLowers {g : Symmetry m n} {t : Cell.DSym} (hv : t.valid g = true)
    {M : TM m n} {P : List Nat} (hP : IsS M P) (h : skelLowers t P m n = true) :
    lowersK g M = true := by
  obtain ⟨hc, hs⟩ := (Bool.and_eq_true _ _).mp h
  have hcmp : Cell.cmpDigits (skelDigit (g.onTM M)) (skelDigit M) (m * n) = .lt := by
    rw [← cmpDigits_congr (m * n) (fun i hi => imgS_eq hv hP i hi) (fun i hi => hP i hi)]
    cases hx : Cell.cmpDigits (imgS t P m (m * n)) (fun i => P.getD (m * n - 1 - i) 0) (m * n) with
    | lt => rfl
    | eq => rw [hx] at hc; exact absurd hc Bool.false_ne_true
    | gt => rw [hx] at hc; exact absurd hc Bool.false_ne_true
  have hpack : skelPack (g.onTM M) < skelPack M :=
    (Cell.pack_of_cmpDigits (r := m + 1) _ _ (m * n)
      fun i _ => Nat.lt_succ_of_le (skelDigit_le _ i)).1 hcmp
  have hnorm : Normal (g.onTM M) := by
    unfold Normal
    rw [← scan_congr n (m * n) 0 0 fun j _ hj => imgS_eq hv hP j (by omega)]
    cases hx : scan (imgS t P m (m * n)) n (m * n) 0 0 with
    | ok => rfl
    | swap a b => rw [hx] at hs; exact absurd hs Bool.false_ne_true
    | stuck => rw [hx] at hs; exact absurd hs Bool.false_ne_true
  exact (Bool.and_eq_true _ _).mpr
    ⟨Nat.blt_eq.mpr (key_lt_of_skelPack_lt hpack), normalB_of_normal hnorm⟩

/-- A symmetry that fixes the skeleton of a normal table and lowers its code
    lowers the table. -/
theorem lowersK_of_skelFixes {g : Symmetry m n} {t : Cell.DSym} (hv : t.valid g = true)
    {M : TM m n} {P : List Nat} (hP : IsS M P) (hn : Normal M) (h : skelFixes t P m n = true)
    (hl : Cell.lowers g M = true) : lowersK g M = true := by
  have heq : ∀ i, i < m * n → skelDigit (g.onTM M) i = skelDigit M i := fun i hi => by
    rw [← imgS_eq hv hP i hi, ← hP i hi]
    exact Nat.eq_of_beq_eq_true (Cell.allBelow_spec _ h i hi)
  have hpack : skelPack (g.onTM M) = skelPack M := pack_congr (m * n) heq
  have hnorm : Normal (g.onTM M) := by
    unfold Normal
    rw [scan_congr n (m * n) 0 0 fun j _ hj => heq j (by omega)]
    exact hn
  exact (Bool.and_eq_true _ _).mpr
    ⟨Nat.blt_eq.mpr (key_lt_of_code_lt hpack (Cell.code_lt_of_lowers hl)),
      normalB_of_normal hnorm⟩

/-- A cell's code is its skeleton digit and `wd · m`, where `wd` is the
    write and the move: one value for a halt, `2 · n` for a step. -/
theorem cellCode_of_skel (M : TM m n) (i : Nat) :
    ∃ wd, wd < (bif Nat.beq (skelDigit M i) 0 then 1 else 2 * n) ∧
      Cell.cellCode M i = wd * m + skelDigit M i := by
  cases hd : skelDigit M i with
  | zero =>
    exact ⟨0, Nat.lt_succ_self 0, by rw [cellCode_of_skel_zero M i hd, Nat.zero_mul]⟩
  | succ s =>
    obtain ⟨wd, h1, h2⟩ := cellCode_of_skel_succ M i s hd
    exact ⟨wd, h1, h2⟩

end Skeleton

/-! ## The walk over the tables of one skeleton -/

/-- Walk the tables over the skeleton `P` below the node with code digits `p`
    (latest first, `j` of them, with value `c`) and `r` cells to go, and hand
    every table whose code is in `lo .. hi - 1` to `leaf`, with the state
    `s`. A subtree outside that range is skipped, and so is one whose first
    digits show that a symmetry of `auts` lowers every table in it. The
    digits of a cell are those its skeleton digit allows. -/
def fillSweep {σ : Type} (auts : List Cell.DSym) (leaf : Nat → σ → Option σ) (P : List Nat)
    (m n rad k lo hi : Nat) : Nat → List Nat → Nat → Nat → σ → Option σ
  | 0, p, j, c, s =>
    bif Nat.blt c lo || Nat.ble hi c || Cell.prunable auts k p j then some s else leaf c s
  | r + 1, p, j, c, s =>
    bif Nat.ble ((c + 1) * rad ^ (r + 1)) lo || Nat.ble hi (c * rad ^ (r + 1)) ||
        Cell.prunable auts k p j then some s
    else
      force (P.getD (k - 1 - j) 0) fun sd =>
      force (j + 1) fun j' =>
      loop (fun wd s => force (wd * m + sd) fun d => force (c * rad + d) fun c' =>
          fillSweep auts leaf P m n rad k lo hi r (d :: p) j' c' s)
        (bif Nat.beq sd 0 then 1 else 2 * n) 0 s

theorem fillSweep_sound {σ : Type} [NeZero m] [NeZero n] {auts : List Cell.DSym}
    {leaf : Nat → σ → Option σ} {P : List Nat} {lo hi : Nat} (M : TM m n) {good : Prop}
    (hP : IsS M P)
    (hprune : ∀ p : List Nat, Cell.Agrees M p → p.length ≤ m * n →
      Cell.prunable auts (m * n) p p.length = true → good)
    (hleaf : ∀ s s', leaf M.code s = some s' → good)
    (hlo : lo ≤ M.code) (hhi : M.code < hi) :
    ∀ (r : Nat) (p : List Nat) (c : Nat) (s s' : σ),
      fillSweep auts leaf P m n (Cell.radix m n) (m * n) lo hi r p p.length c s = some s' →
      Cell.Agrees M p → p.length + r = m * n →
      c = Cell.pack (Cell.radix m n) p.length (Cell.cellCode M) → good
  | 0, p, c, s, s', h, hp, hlen, hc => by
    have hlen' : p.length = m * n := hlen
    have hcode : c = M.code := by rw [hc, hlen']; rfl
    rw [fillSweep] at h
    rcases cond_some h with ⟨hb, _⟩ | ⟨_, hl⟩
    · rcases (Bool.or_eq_true _ _).mp hb with hb | hb
      · rcases (Bool.or_eq_true _ _).mp hb with hb | hb
        · exact absurd (hcode ▸ Nat.blt_eq.mp hb) (Nat.not_lt.mpr hlo)
        · exact absurd (hcode ▸ Nat.le_of_ble_eq_true hb) (Nat.not_le.mpr hhi)
      · exact hprune p hp (Nat.le_of_eq hlen') hb
    · exact hleaf s s' (hcode ▸ hl)
  | r + 1, p, c, s, s', h, hp, hlen, hc => by
    have hrange := Cell.code_range M p.length (r + 1) hlen
    rw [← hc] at hrange
    rw [fillSweep] at h
    rcases cond_some h with ⟨hb, _⟩ | ⟨_, hl⟩
    · rcases (Bool.or_eq_true _ _).mp hb with hb | hb
      · rcases (Bool.or_eq_true _ _).mp hb with hb | hb
        · exact absurd (Nat.lt_of_lt_of_le hrange.2 (Nat.le_of_ble_eq_true hb))
            (Nat.not_lt.mpr hlo)
        · exact absurd (Nat.le_trans (Nat.le_of_ble_eq_true hb) hrange.1) (Nat.not_le.mpr hhi)
      · exact hprune p hp (hlen ▸ Nat.le_add_right _ _) hb
    · rw [force_eq, force_eq, hP p.length (by omega)] at hl
      obtain ⟨wd, hwd, hcell⟩ := cellCode_of_skel M p.length
      obtain ⟨s1, s2, hbody⟩ := loop_spec _ 0 s s' hl wd (Nat.zero_le _) (by omega)
      rw [force_eq, force_eq, ← hcell] at hbody
      exact fillSweep_sound M hP hprune hleaf hlo hhi r (Cell.cellCode M p.length :: p) _ s1 s2
        hbody ⟨rfl, hp⟩ (by show p.length + 1 + r = m * n; omega) (by rw [hc]; rfl)

/-! ## The walk over skeletons -/

/-- What is done with a complete skeleton `p` of value `sc`: nothing, if it
    has no halting cell, or a closed set of states, or a smaller normal image
    under a symmetry of `dsyms`; otherwise the walk over its tables, with the
    symmetries that fix it and the range of keys turned into a range of
    codes. -/
def skelLeaf {σ : Type} (dsyms : List Cell.DSym) (leaf : Nat → Nat → σ → Option σ)
    (m n rad W lo hi : Nat) (p : List Nat) (sc : Nat) (s : σ) : Option σ :=
  forceList p fun P =>
    bif noHaltS P (m * n) || reducibleS P m n || dsyms.any (fun t => skelLowers t P m n) then
      some s
    else
      filterK (fun t => skelFixes t P m n) dsyms [] fun auts =>
        force (lo - sc * W) fun lo' => force (hi - sc * W) fun hi' =>
          fillSweep auts (leaf sc) P m n rad (m * n) lo' hi' (m * n) [] 0 0 s

/-- Walk the tree of skeletons below the node with digits `p` (latest first,
    `j` of them, with value `sc`, the largest state mentioned being `mx`) and
    `r` cells to go. A subtree whose keys are outside `lo .. hi - 1` is
    skipped, a row whose state no cell has mentioned ends the node, and a
    cell may mention the states up to `mx + 1`. -/
def skelSweep {σ : Type} (leafS : List Nat → Nat → σ → Option σ) (m n W lo hi : Nat) :
    Nat → List Nat → Nat → Nat → Nat → σ → Option σ
  | 0, p, _, sc, _, s =>
    bif Nat.ble ((sc + 1) * W) lo || Nat.ble hi (sc * W) then some s else leafS p sc s
  | r + 1, p, j, sc, mx, s =>
    bif Nat.ble ((sc + 1) * (m + 1) ^ (r + 1) * W) lo || Nat.ble hi (sc * (m + 1) ^ (r + 1) * W) ||
        (Nat.beq (j % n) 0 && Nat.blt mx (j / n)) then some s
    else
      force (j + 1) fun j' =>
      loop (fun d s => force (sc * (m + 1) + d) fun sc' => force (max mx (d - 1)) fun mx' =>
          skelSweep leafS m n W lo hi r (d :: p) j' sc' mx' s)
        (min (mx + 2) m + 1) 0 s

/-- The whole walk: every normal skeleton, and the tables over each that is
    kept, with keys in `lo .. hi - 1`. `leaf` is given the value of the
    skeleton, the code of the table and the state. -/
def sweep {σ : Type} (dsyms : List Cell.DSym) (leaf : Nat → Nat → σ → Option σ)
    (m n lo hi : Nat) (s : σ) : Option σ :=
  force (Cell.radix m n) fun rad => force (rad ^ (m * n)) fun W =>
    skelSweep (skelLeaf dsyms leaf m n rad W lo hi) m n W lo hi (m * n) [] 0 0 0 s

section Walk

variable [NeZero m] [NeZero n]

theorem key_lt_succ (M : TM m n) :
    key M < (skelPack M + 1) * Cell.radix m n ^ (m * n) := by
  have := M.code_lt
  unfold key
  rw [Nat.succ_mul]
  omega

theorem skelSweep_sound {σ : Type} {leafS : List Nat → Nat → σ → Option σ} {lo hi : Nat}
    (M : TM m n) {good : Prop}
    (hleaf : ∀ (p : List Nat) (s s' : σ), Agree (skelDigit M) p → p.length = m * n →
      leafS p (skelPack M) s = some s' → good)
    (hlo : lo ≤ key M) (hhi : key M < hi) :
    ∀ (r : Nat) (p : List Nat) (sc mx : Nat) (s s' : σ),
      skelSweep leafS m n (Cell.radix m n ^ (m * n)) lo hi r p p.length sc mx s = some s' →
      Agree (skelDigit M) p → p.length + r = m * n →
      sc = Cell.pack (m + 1) p.length (skelDigit M) →
      scan (skelDigit M) n r p.length mx = .ok → good
  | 0, p, sc, mx, s, s', h, hp, hlen, hc, _ => by
    have hlen' : p.length = m * n := hlen
    have hsc : sc = skelPack M := by rw [hc, hlen']; rfl
    rw [skelSweep] at h
    rcases cond_some h with ⟨hb, _⟩ | ⟨_, hl⟩
    · rcases (Bool.or_eq_true _ _).mp hb with hb | hb
      · have h1 := Nat.le_of_ble_eq_true hb
        have h2 := key_lt_succ M
        rw [hsc] at h1
        exfalso; omega
      · have h1 := Nat.le_of_ble_eq_true hb
        have h2 : skelPack M * Cell.radix m n ^ (m * n) ≤ key M := Nat.le_add_right _ _
        rw [hsc] at h1
        exfalso; omega
    · exact hleaf p s s' hp hlen' (hsc ▸ hl)
  | r + 1, p, sc, mx, s, s', h, hp, hlen, hc, hscan => by
    have hrange := pack_range (Nat.succ_pos m) (skelDigit M) p.length (r + 1)
      fun i => Nat.lt_succ_of_le (skelDigit_le M i)
    rw [hlen, ← hc] at hrange
    have hr1 : sc * (m + 1) ^ (r + 1) ≤ skelPack M := hrange.1
    have hr2 : skelPack M + 1 ≤ (sc + 1) * (m + 1) ^ (r + 1) := hrange.2
    unfold scan at hscan
    rw [skelSweep] at h
    rcases cond_some h with ⟨hb, _⟩ | ⟨_, hl⟩
    · rcases (Bool.or_eq_true _ _).mp hb with hb | hb
      · rcases (Bool.or_eq_true _ _).mp hb with hb | hb
        · have h1 := Nat.le_of_ble_eq_true hb
          have h2 := key_lt_succ M
          have h3 := Nat.mul_le_mul_right (Cell.radix m n ^ (m * n)) hr2
          exfalso; omega
        · have h1 := Nat.le_of_ble_eq_true hb
          have h2 : skelPack M * Cell.radix m n ^ (m * n) ≤ key M := Nat.le_add_right _ _
          have h3 := Nat.mul_le_mul_right (Cell.radix m n ^ (m * n)) hr1
          exfalso; omega
      · obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hb
        rw [if_pos ⟨Nat.eq_of_beq_eq_true h1, Nat.blt_eq.mp h2⟩] at hscan
        exact nomatch hscan
    · by_cases h1 : p.length % n = 0 ∧ mx < p.length / n
      · rw [if_pos h1] at hscan
        exact nomatch hscan
      · rw [if_neg h1] at hscan
        by_cases h2 : mx + 2 < skelDigit M p.length
        · rw [if_pos h2] at hscan
          exact nomatch hscan
        · rw [if_neg h2] at hscan
          rw [force_eq] at hl
          have hd := skelDigit_le M p.length
          obtain ⟨s1, s2, hbody⟩ := loop_spec _ 0 s s' hl (skelDigit M p.length) (Nat.zero_le _)
            (by omega)
          rw [force_eq, force_eq] at hbody
          exact skelSweep_sound M hleaf hlo hhi r (skelDigit M p.length :: p) _ _ s1 s2 hbody
            ⟨rfl, hp⟩ (by show p.length + 1 + r = m * n; omega) (by rw [hc]; rfl) hscan

/-- **The walk reaches every normal table.** If the walk comes through, then
    of every normal irreducible table with a halting transition and a key in
    the range, either a symmetry of `syms` takes it to a normal table with a
    smaller key, or `leaf` was run on it and came through. -/
theorem sweep_sound {σ : Type} {syms : List (Symmetry m n)} {dsyms : List Cell.DSym}
    (hok : Cell.dsymsOK syms dsyms = true) {leaf : Nat → Nat → σ → Option σ} {lo hi : Nat}
    {s s' : σ} (h : sweep dsyms leaf m n lo hi s = some s') (M : TM m n)
    (hirr : Irreducible M) (hh : hasHaltTransB M = true) (hn : Normal M)
    (hlo : lo ≤ key M) (hhi : key M < hi) :
    syms.any (fun g => lowersK g M) = true ∨ ∃ s1 s2, leaf (skelPack M) M.code s1 = some s2 := by
  unfold sweep at h
  rw [force_eq, force_eq] at h
  refine skelSweep_sound M (fun p s s' hp hlen hl => ?_) hlo hhi (m * n) [] 0 0 s s' h trivial
    (Nat.zero_add _) rfl hn
  have hP : IsS M p := fun i hi => by
    have := hp.getD i (hlen ▸ hi)
    rwa [hlen] at this
  unfold skelLeaf at hl
  rw [forceList_eq] at hl
  rcases cond_some hl with ⟨hb, _⟩ | ⟨_, hl⟩
  · rcases (Bool.or_eq_true _ _).mp hb with hb | hb
    · rcases (Bool.or_eq_true _ _).mp hb with hb | hb
      · rw [noHaltS_false hP hh] at hb
        exact absurd hb Bool.false_ne_true
      · rw [reducibleS_false hP hirr] at hb
        exact absurd hb Bool.false_ne_true
    · obtain ⟨t, ht, hl⟩ := List.any_eq_true.mp hb
      obtain ⟨g, hg, hv⟩ := List.any_eq_true.mp (List.all_eq_true.mp hok t ht)
      exact Or.inl (List.any_eq_true.mpr ⟨g, hg, lowersK_of_skelLowers hv hP hl⟩)
  · obtain ⟨auts, hk, hauts⟩ := filterK_spec (fun t => skelFixes t p m n) dsyms []
      (fun auts => force (lo - skelPack M * Cell.radix m n ^ (m * n)) fun lo' =>
        force (hi - skelPack M * Cell.radix m n ^ (m * n)) fun hi' =>
          fillSweep auts (leaf (skelPack M)) p m n (Cell.radix m n) (m * n) lo' hi' (m * n) [] 0 0 s)
    rw [hk, force_eq, force_eq] at hl
    have hkey : key M = skelPack M * Cell.radix m n ^ (m * n) + M.code := rfl
    refine fillSweep_sound M hP (fun q hq hlen' hpr => ?_) (fun s1 s2 h12 => Or.inr ⟨s1, s2, h12⟩)
      (by omega) (by omega) (m * n) [] 0 s s' hl trivial (Nat.zero_add _) rfl
    obtain ⟨t, ht, hlow⟩ := List.any_eq_true.mp hpr
    rcases hauts t ht with hnil | ⟨htd, hfix⟩
    · exact nomatch hnil
    · obtain ⟨g, hg, hv⟩ := List.any_eq_true.mp (List.all_eq_true.mp hok t htd)
      have hl' : Cell.lowers g M = true :=
        Cell.lowersP_sound hv hq hlen' (m * n) 0 (fun _ h0 => absurd h0 (Nat.not_lt_zero _)) hlow
      exact Or.inl (List.any_eq_true.mpr ⟨g, hg, lowersK_of_skelFixes hv hP hn hfix hl'⟩)

end Walk

/-! ## Chunks -/

/-- A kind of witness: what a table that no route accepts is filed with, the
    check the kernel makes of it, and the decider it gives. A certificate of
    `Utmost/Cell.lean` is one kind; the tables a route's own search would
    find, written out so that the kernel checks them and does not search,
    are others. -/
structure Kind (m n : Nat) (κ : Type) where
  check : κ → TM m n → Bool
  decide : κ → TM m n → Fin m → Tape n → Bool

/-- A witness that passes its check decides its machine. -/
def Kind.Sound [NeZero n] {κ : Type} (K : Kind m n κ) : Prop :=
  ∀ (w : κ) (M : TM m n), K.check w M = true → MachineDecidedBy M (K.decide w M)

/-- One piece of the walk: the keys below `hi` that earlier chunks do not
    cover, one hint for each table the walk reaches there, in its order, the
    witnesses of those among them that have one, each filed under the code
    of its table, and the codes of those left open. A hint is the place of a
    route in the list of routes; the length of that list says that the table
    passes by its witness, and a larger number that it is a hole, a table
    with nothing to pass by yet. A chunk that is a `gap` checks nothing and
    leaves every table of its keys open. -/
structure Chunk (κ : Type) where
  hi : Nat
  gap : Bool
  hints : List Nat
  entries : List (Nat × κ)
  holes : List Nat

/-- What is filed under the code `c`. -/
def find {κ : Type} : List (Nat × κ) → Nat → Option κ
  | [], _ => none
  | e :: rest, c => bif Nat.beq e.1 c then some e.2 else find rest c

section Chunks

variable [NeZero m] [NeZero n] {κ : Type}

/-- The test of one table of code `c` under the hint `h`: the route at place
    `h` accepts it; or `h` is the length of the list and the witness filed
    under `c` passes its check; or `h` is larger, nothing is filed under `c`,
    and `c` is listed as a hole. The table is `TM.ofCode m n c`, the machine
    of the numeral. -/
def leafB (L : List (Route m n)) (K : Kind m n κ) (entries : List (Nat × κ)) (holes : List Nat)
    (h c : Nat) : Bool :=
  match L[h]? with
  | some R => R.test (TM.ofCode m n c)
  | none =>
    match find entries c with
    | some w => Nat.beq h L.length && K.check w (TM.ofCode m n c)
    | none => Nat.blt L.length h && Cell.memB c holes

/-- `leafB` on the next hint of a list, which it uses up. -/
def hintLeaf (L : List (Route m n)) (K : Kind m n κ) (entries : List (Nat × κ))
    (holes : List Nat) (_ c : Nat) : List Nat → Option (List Nat)
  | [] => none
  | h :: hs => bif leafB L K entries holes h c then some hs else none

/-- Every table of the chunk that starts at key `lo` passes: one walk,
    clipped to the chunk's keys, that uses up exactly the chunk's hints. A
    gap passes with no walk. -/
def Chunk.check (dsyms : List Cell.DSym) (L : List (Route m n)) (K : Kind m n κ) (lo : Nat)
    (ch : Chunk κ) : Bool :=
  ch.gap ||
    match sweep dsyms (hintLeaf L K ch.entries ch.holes) m n lo ch.hi ch.hints with
    | some [] => true
    | _ => false

theorem Chunk.check_sound {syms : List (Symmetry m n)} {dsyms : List Cell.DSym}
    (hok : Cell.dsymsOK syms dsyms = true) {L : List (Route m n)} {K : Kind m n κ} {lo : Nat}
    {ch : Chunk κ} (hgap : ch.gap = false) (h : ch.check dsyms L K lo = true) (M : TM m n)
    (hirr : Irreducible M) (hh : hasHaltTransB M = true) (hn : Normal M) (hlo : lo ≤ key M)
    (hhi : key M < ch.hi) :
    syms.any (fun g => lowersK g M) = true ∨ Route.accepts L M = true ∨
      (∃ w, find ch.entries M.code = some w ∧ K.check w M = true) ∨
      (find ch.entries M.code = none ∧ Cell.memB M.code ch.holes = true) := by
  unfold Chunk.check at h
  rw [hgap, Bool.false_or] at h
  cases hs : sweep dsyms (hintLeaf L K ch.entries ch.holes) m n lo ch.hi ch.hints with
  | none => rw [hs] at h; exact absurd h Bool.false_ne_true
  | some rest =>
    rcases sweep_sound hok hs M hirr hh hn hlo hhi with hlow | ⟨s1, s2, hleaf⟩
    · exact Or.inl hlow
    · refine Or.inr ?_
      cases s1 with
      | nil => exact nomatch hleaf
      | cons hint hs1 =>
        have hl : leafB L K ch.entries ch.holes hint M.code = true := by
          have hleaf' : (bif leafB L K ch.entries ch.holes hint M.code then some hs1 else none) =
              some s2 := hleaf
          rcases cond_some hleaf' with ⟨hb, _⟩ | ⟨_, hnone⟩
          · exact hb
          · exact nomatch hnone
        unfold leafB at hl
        cases hR : L[hint]? with
        | some R =>
          rw [hR] at hl
          have hl' : R.test (TM.ofCode m n M.code) = true := hl
          rw [TM.ofCode_code] at hl'
          exact Or.inl (Route.accepts_of_route L hint R M hR hl')
        | none =>
          rw [hR] at hl
          refine Or.inr ?_
          cases he : find ch.entries M.code with
          | some w =>
            rw [he] at hl
            have h4 : (Nat.beq hint L.length && K.check w (TM.ofCode m n M.code)) = true := hl
            rw [TM.ofCode_code] at h4
            exact Or.inl ⟨w, rfl, ((Bool.and_eq_true _ _).mp h4).2⟩
          | none =>
            rw [he] at hl
            have h4 : (Nat.blt L.length hint && Cell.memB M.code ch.holes) = true := hl
            exact Or.inr ⟨rfl, ((Bool.and_eq_true _ _).mp h4).2⟩

/-- The table a list of consecutive chunks stands for: the witness of the
    table with key `k` and code `c`. -/
def witOf : List (Chunk κ) → Nat → Nat → Option κ
  | [], _, _ => none
  | ch :: rest, k, c =>
    bif Nat.blt k ch.hi then (bif ch.gap then none else find ch.entries c) else witOf rest k c

/-- The decider for a table that no symmetry lowers and no route accepts:
    its witness, or failing that the decider `hd` for the tables left
    open. -/
def restOf (K : Kind m n κ) (wit : Nat → Nat → Option κ) (hd : TM m n → Fin m → Tape n → Bool)
    (M : TM m n) : Fin m → Tape n → Bool :=
  match wit (key M) M.code with
  | some w => K.decide w M
  | none => hd M

/-- Every chunk of a list that starts at key `lo` passes its check. -/
def Covered (dsyms : List Cell.DSym) (L : List (Route m n)) (K : Kind m n κ) :
    Nat → List (Chunk κ) → Prop
  | _, [] => True
  | lo, ch :: rest => ch.check dsyms L K lo = true ∧ Covered dsyms L K ch.hi rest

theorem Covered.nil {dsyms : List Cell.DSym} {L : List (Route m n)} {K : Kind m n κ} {lo : Nat} :
    Covered dsyms L K lo [] :=
  trivial

theorem Covered.cons {dsyms : List Cell.DSym} {L : List (Route m n)} {K : Kind m n κ} {lo : Nat}
    {ch : Chunk κ} {rest : List (Chunk κ)} (h : ch.check dsyms L K lo = true)
    (hrest : Covered dsyms L K ch.hi rest) : Covered dsyms L K lo (ch :: rest) :=
  ⟨h, hrest⟩

/-- Where a list of chunks that starts at key `lo` ends. -/
def upTo : Nat → List (Chunk κ) → Nat
  | lo, [] => lo
  | _, ch :: rest => upTo ch.hi rest

/-- Lists of chunks checked apart go together: a class too large for one
    module to name all its chunks is assembled from groups of them. -/
theorem upTo_append : ∀ (a b : List (Chunk κ)) (lo : Nat),
    upTo lo (a ++ b) = upTo (upTo lo a) b
  | [], _, _ => rfl
  | ch :: rest, b, _ => upTo_append rest b ch.hi

theorem Covered.append {dsyms : List Cell.DSym} {L : List (Route m n)} {K : Kind m n κ} :
    ∀ {a b : List (Chunk κ)} {lo : Nat}, Covered dsyms L K lo a →
      Covered dsyms L K (upTo lo a) b → Covered dsyms L K lo (a ++ b)
  | [], _, _, _, hb => hb
  | _ :: _, _, _, ha, hb => ⟨ha.1, Covered.append ha.2 hb⟩

/-- Two lists of chunks checked apart, the second starting where the first
    ends. -/
theorem Covered.join {dsyms : List Cell.DSym} {L : List (Route m n)} {K : Kind m n κ}
    {a b : List (Chunk κ)} {lo mid : Nat} (ha : Covered dsyms L K lo a) (hmid : upTo lo a = mid)
    (hb : Covered dsyms L K mid b) : Covered dsyms L K lo (a ++ b) := by
  subst hmid
  exact Covered.append ha hb

theorem upTo_join {a b : List (Chunk κ)} {lo mid hi : Nat} (hmid : upTo lo a = mid)
    (hb : upTo mid b = hi) : upTo lo (a ++ b) = hi := by
  subst hmid
  rw [upTo_append]
  exact hb

/-- The table `M` is left open by a list of chunks that starts at key `lo`:
    its key is in a gap, or its code is listed as a hole of the chunk its key
    is in. -/
def Open : Nat → List (Chunk κ) → TM m n → Prop
  | _, [], _ => False
  | lo, ch :: rest, M =>
    (lo ≤ key M ∧ key M < ch.hi ∧ (ch.gap = true ∨ Cell.memB M.code ch.holes = true)) ∨
      Open ch.hi rest M

/-- No chunk of the list is a gap or lists a hole. -/
def closedB : List (Chunk κ) → Bool
  | [] => true
  | ch :: rest => !ch.gap && ch.holes.isEmpty && closedB rest

theorem not_open_of_closedB : ∀ {chunks : List (Chunk κ)} {lo : Nat} {M : TM m n},
    closedB chunks = true → ¬ Open lo chunks M
  | [], _, _, _, h => h
  | ch :: rest, _, M, hc, h => by
    have hc' : (!ch.gap && ch.holes.isEmpty && closedB rest) = true := hc
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc'
    rcases h with ⟨_, _, hg | hm⟩ | h
    · rw [hg] at hc'
      exact absurd hc'.1.1 (by decide)
    · have he : ch.holes = [] := List.isEmpty_iff.mp hc'.1.2
      rw [he] at hm
      exact absurd (show false = true from hm) Bool.false_ne_true
    · exact not_open_of_closedB hc'.2 h

/-- The codes the chunks list as holes, in key order. -/
def holesOf : List (Chunk κ) → List Nat
  | [] => []
  | ch :: rest => ch.holes ++ holesOf rest

/-- No chunk of the list is a gap. -/
def gapFreeB : List (Chunk κ) → Bool
  | [] => true
  | ch :: rest => !ch.gap && gapFreeB rest

theorem mem_of_memB {c : Nat} : ∀ {l : List Nat}, Cell.memB c l = true → c ∈ l
  | [], h => absurd h Bool.false_ne_true
  | x :: rest, h => by
    have h' : (Nat.beq x c || Cell.memB c rest) = true := h
    rcases (Bool.or_eq_true _ _).mp h' with he | hm
    · exact Nat.eq_of_beq_eq_true he ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_memB hm)

/-- With no gap, a table left open is one the chunks list as a hole. -/
theorem mem_holesOf_of_open : ∀ {chunks : List (Chunk κ)} {lo : Nat} {M : TM m n},
    gapFreeB chunks = true → Open lo chunks M → M.code ∈ holesOf chunks
  | [], _, _, _, h => h.elim
  | ch :: rest, _, M, hg, h => by
    have hg' : (!ch.gap && gapFreeB rest) = true := hg
    rw [Bool.and_eq_true] at hg'
    rcases h with ⟨_, _, hgap | hm⟩ | h
    · rw [hgap] at hg'
      exact absurd hg'.1 (by decide)
    · exact List.mem_append_left _ (mem_of_memB hm)
    · exact List.mem_append_right _ (mem_holesOf_of_open hg'.2 h)

theorem rows_of_covered {syms : List (Symmetry m n)} {dsyms : List Cell.DSym}
    (hok : Cell.dsymsOK syms dsyms = true) (L : List (Route m n)) {K : Kind m n κ}
    (hK : K.Sound) (hd : TM m n → Fin m → Tape n → Bool) :
    ∀ (chunks : List (Chunk κ)) (lo : Nat), Covered dsyms L K lo chunks →
      (∀ M : TM m n, Irreducible M → hasHaltTransB M = true → Normal M → Open lo chunks M →
        MachineDecidedBy M (hd M)) →
      ∀ M : TM m n, Irreducible M → hasHaltTransB M = true → Normal M → lo ≤ key M →
        key M < upTo lo chunks → Row syms L (restOf K (witOf chunks) hd) M
  | [], lo, _, _, M, _, _, _, h1, h2 => absurd h2 (Nat.not_lt.mpr h1)
  | ch :: rest, lo, hcov, hopen, M, hirr, hh, hn, h1, h2 => by
    cases hlt : Nat.blt (key M) ch.hi with
    | true =>
      have hhi : key M < ch.hi := Nat.blt_eq.mp hlt
      have hwit : witOf (ch :: rest) (key M) M.code =
          (bif ch.gap then none else find ch.entries M.code) := by
        show (bif Nat.blt (key M) ch.hi then (bif ch.gap then none else find ch.entries M.code)
          else witOf rest (key M) M.code) = _
        rw [hlt]
        rfl
      cases hg : ch.gap with
      | true =>
        refine Or.inr (Or.inr ?_)
        have hrest : restOf K (witOf (ch :: rest)) hd M = hd M := by
          unfold restOf
          rw [hwit, hg]
          rfl
        rw [hrest]
        exact hopen M hirr hh hn (Or.inl ⟨h1, hhi, Or.inl hg⟩)
      | false =>
        rcases Chunk.check_sound hok hg hcov.1 M hirr hh hn h1 hhi with
          hr | hr | ⟨w, hw, hc⟩ | ⟨hnone, hm⟩
        · exact Or.inl hr
        · exact Or.inr (Or.inl hr)
        · refine Or.inr (Or.inr ?_)
          have hrest : restOf K (witOf (ch :: rest)) hd M = K.decide w M := by
            unfold restOf
            rw [hwit, hg]
            show (match find ch.entries M.code with
              | some w => K.decide w M
              | none => hd M) = _
            rw [hw]
          rw [hrest]
          exact hK w M hc
        · refine Or.inr (Or.inr ?_)
          have hrest : restOf K (witOf (ch :: rest)) hd M = hd M := by
            unfold restOf
            rw [hwit, hg]
            show (match find ch.entries M.code with
              | some w => K.decide w M
              | none => hd M) = _
            rw [hnone]
          rw [hrest]
          exact hopen M hirr hh hn (Or.inl ⟨h1, hhi, Or.inr hm⟩)
    | false =>
      have hc : ch.hi ≤ key M := Nat.not_lt.mp fun h => by
        rw [Nat.blt_eq.mpr h] at hlt
        exact Bool.noConfusion hlt
      have hrest : restOf K (witOf (ch :: rest)) hd M = restOf K (witOf rest) hd M := by
        unfold restOf
        show (match (bif Nat.blt (key M) ch.hi then
            (bif ch.gap then none else find ch.entries M.code)
            else witOf rest (key M) M.code) with
          | some w => K.decide w M
          | none => hd M) = _
        rw [hlt]
        rfl
      have := rows_of_covered hok L hK hd rest ch.hi hcov.2
        (fun M' hi' hh' hn' ho => hopen M' hi' hh' hn' (Or.inr ho)) M hirr hh hn hc h2
      rcases this with hr | hr | hr
      · exact Or.inl hr
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr (hrest ▸ hr))

/-- **Chunks that pass their checks and reach the last key decide every
    irreducible machine of the class with a halting transition, given a
    decider for the tables they leave open.** `L` is the list of routes with
    `hL` their theorems, `K` the kind of witness with `hK` its theorem, and
    `hd` what answers for a table in a gap or listed as a hole, with `hopen`
    saying that it is right there. This is the hypothesis of
    `Route.decidedBy_of_core`, for more machines than it asks: its core is
    the irreducible machines with a halting transition that no route
    accepts. -/
theorem decided_of_covered (syms : List (Symmetry m n)) (dsyms : List Cell.DSym)
    (L : List (Route m n)) (hL : Route.AllSound L) (K : Kind m n κ) (hK : K.Sound)
    (hd : TM m n → Fin m → Tape n → Bool) (chunks : List (Chunk κ))
    (hok : Cell.dsymsOK syms dsyms = true) (hcov : Covered dsyms L K 0 chunks)
    (hend : upTo 0 chunks = (m + 1) ^ (m * n) * Cell.radix m n ^ (m * n))
    (hopen : ∀ M : TM m n, Irreducible M → hasHaltTransB M = true → Normal M →
      Open 0 chunks M → MachineDecidedBy M (hd M))
    (M : TM m n) (hirr : Irreducible M) (hh : hasHaltTransB M = true) :
    MachineDecidedBy M (coreDecide syms L (restOf K (witOf chunks) hd) M) :=
  coreDecide_correct syms L hL (restOf K (witOf chunks) hd)
    (fun M hirr hh hn =>
      rows_of_covered hok L hK hd chunks 0 hcov hopen M hirr hh hn (Nat.zero_le _)
        (hend ▸ key_lt M))
    M hirr hh

/-- The same with nothing left open: no gap and no hole. -/
theorem decided_of_closed (syms : List (Symmetry m n)) (dsyms : List Cell.DSym)
    (L : List (Route m n)) (hL : Route.AllSound L) (K : Kind m n κ) (hK : K.Sound)
    (hd : TM m n → Fin m → Tape n → Bool) (chunks : List (Chunk κ))
    (hok : Cell.dsymsOK syms dsyms = true) (hcov : Covered dsyms L K 0 chunks)
    (hend : upTo 0 chunks = (m + 1) ^ (m * n) * Cell.radix m n ^ (m * n))
    (hclosed : closedB chunks = true)
    (M : TM m n) (hirr : Irreducible M) (hh : hasHaltTransB M = true) :
    MachineDecidedBy M (coreDecide syms L (restOf K (witOf chunks) hd) M) :=
  decided_of_covered syms dsyms L hL K hK hd chunks hok hcov hend
    (fun _ _ _ _ ho => absurd ho (not_open_of_closedB hclosed)) M hirr hh

end Chunks

end Enum

end Utmost
