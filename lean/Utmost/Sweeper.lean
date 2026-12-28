import Utmost.Typed
import Utmost.Paste
import Utmost.Threshold

/-!
# `Sweep`: a margin that is a counter moving in bounded steps

The family of section 23.3 of `decidability/targets/4x2-structure.md`, for
any number of states and symbols. One side of the machine is known through
finitely many states, as in `Typed` (a closed list of words of `Margin`, or a
typing). The other side, between visits, holds a word of a *table*: one of
finitely many words, or a word `pre repᴸ post` of one of finitely many
*blocks*, `L ≥ 1` its *counter*. A visit to a block either is followed
directly (finitely many small counters) or goes by the block's *rule*: it
ends the same way for every larger counter, and if it comes back it leaves a
word of one block with the counter changed by a fixed amount. The machine is
then a finite control with one counter that it tests only below a threshold,
and `Utmost.Threshold` decides such a system with an explicit bound.

**The theorem** (`decided_of_cert`, `machineDecidedBy`). If `certB D K M c`
holds then `decideC K c M` decides halting of `M` from every state and every
tape. `test`, `decide` and `family` take `c` from a search that is not
proved (`pick`: the tool's search, tried with shorter periods first);
`familyWith` takes it from anywhere.

**The table** (`Table`, `checkB`). An `Entry` is `(pre, rep, post)`; with
`rep` empty it is the word `pre ++ post`. For each entry and each state that
can enter the margin a `Row` says how the visit is checked.

- A counter followed directly (`directB`): the visit halts or comes back
  within `K` steps, leaving a word that `locate` finds in the table, or it
  never ends, by the certificate `Margin.loopB`.
- The rule of a block (`ruleB`, `endB`). One run, on the word with the
  counter `0`. The row names a cut; the stretch `s` of `|rep|` cells after it
  must satisfy `a s s b = word 1`, where `a s b = word 0`, and the visit must
  have the same crossing sequence before and after `s` (`vtr` follows the
  visit and the two sequences in one pass). Then, by `End`:
  `halts`: the visit halts. `back r a' c`: it comes back in `r` leaving
  `a' s' b'`, and two equalities of lists say that `a' s'ᵗ⁺¹ b'` and
  `a' s'ᵗ⁺² b'` are the words of the entry `a'` with the counters `c` and
  `c + 1`, `t` the least counter the rule is used for. `beyond a b k`: a
  stretch of the visit comes round on a zipper that, when it does, starts
  beyond `s`. `before a b`: after `a` steps the head is before `s` and `b`
  steps later the zipper is as it was, with no crossing of the cut before
  `s` in between.

**The proof.**

- *Words* (`pump_words`). If `a s b = u rᶜ v` and `a s s b = u rᶜ⁺¹ v` then
  `a sʲ⁺¹ b = u rᶜ⁺ʲ v` for every `j`. So two instances identify a family of
  words with the words of a block, with no assumption on how `s` sits in
  `r`.
- *Lemma P for a visit* (`pump_halt`, `pump_back`, `pump_beyond`,
  `pump_before`), from `Paste.pump_run`: a visit to `a s b` with equal
  crossing sequences around `s` ends, on `a sʲ⁺¹ b`, the same way. The
  crossing sequences of a visit on a zipper are those of the run
  (`cs_vcs`).
- *Lemma S1* (`sans_sound`). The answers `sans` of a table that passes are
  right, for every entry, counter and entering state.
- *The system* (`sstepR`, `srel_step`, `srel_run`): `Typed`'s system, with an
  entry and a counter for the open margin. It follows the run. It is tame
  (`tame_of_table`): from the threshold `thrOf` on its steps do not look at
  the counter and raise it by at most `riseOf`, and below it they leave at
  most `jumpOf`. Its control states are told apart by `Typed.acode`.
- *The decision* (`decided_of_table`): by `Threshold.halts_iff`, the machine
  halts exactly when the system halts within `N · (cap + 1)` steps, `N` the
  number of control states. `decided_of_cert` adds the mirror image.

**Where this differs from the note** is in the paragraph *In Lean* of
section 23.3.
-/

namespace Utmost

namespace Sweeper

open PConf Margin Typed

variable {m n : Nat}

/-! ## Words with a repeated stretch -/

/-- `s` written `k` times. -/
def pow {α : Type} (s : List α) : Nat → List α
  | 0 => []
  | k + 1 => s ++ pow s k

theorem pow_add {α : Type} (s : List α) (b : Nat) : ∀ a, pow s (a + b) = pow s a ++ pow s b
  | 0 => by
    rw [Nat.zero_add]
    rfl
  | a + 1 => by
    rw [Nat.succ_add]
    show s ++ pow s (a + b) = (s ++ pow s a) ++ pow s b
    rw [pow_add s b a, List.append_assoc]

theorem pow_one {α : Type} (s : List α) : pow s 1 = s :=
  List.append_nil s

/-- If `t s = r t` then `t sᵏ = rᵏ t`. -/
theorem conj_pow {α : Type} {t s r : List α} (h : t ++ s = r ++ t) :
    ∀ k, t ++ pow s k = pow r k ++ t
  | 0 => by
    show t ++ [] = [] ++ t
    rw [List.append_nil, List.nil_append]
  | k + 1 => by
    show t ++ (s ++ pow s k) = (r ++ pow r k) ++ t
    rw [← List.append_assoc, h, List.append_assoc, conj_pow h k, List.append_assoc]

/-- **Two instances fix the rest.** If `a s b = u rᶜ v` and
    `a s s b = u rᶜ⁺¹ v`, then `a sʲ⁺¹ b = u rᶜ⁺ʲ v` for every `j`: the
    stretch `s` is the stretch `r` up to where it starts. -/
theorem pump_words {α : Type} {a s b u r v : List α} {c : Nat}
    (h1 : a ++ s ++ b = u ++ pow r c ++ v) (h2 : a ++ s ++ s ++ b = u ++ pow r (c + 1) ++ v)
    (j : Nat) : a ++ pow s (j + 1) ++ b = u ++ pow r (c + j) ++ v := by
  have e1 : a ++ (s ++ b) = u ++ (pow r c ++ v) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact h1
  have e2 : a ++ (s ++ (s ++ b)) = u ++ (r ++ (pow r c ++ v)) := by
    have : u ++ pow r (c + 1) ++ v = u ++ (r ++ (pow r c ++ v)) := by
      show u ++ (r ++ pow r c) ++ v = _
      rw [List.append_assoc, List.append_assoc]
    rw [← this, ← h2, List.append_assoc, List.append_assoc]
  have goal : a ++ pow s (j + 1) ++ b = a ++ (pow s j ++ (s ++ b)) := by
    rw [pow_add s 1 j, pow_one, List.append_assoc, List.append_assoc]
  have rhs : u ++ pow r (c + j) ++ v = u ++ (pow r j ++ (pow r c ++ v)) := by
    rw [Nat.add_comm c j, pow_add r c j, List.append_assoc, List.append_assoc]
  rw [goal, rhs]
  rcases List.append_eq_append_iff.1 e1 with ⟨x, hu, hx⟩ | ⟨x, ha, hx⟩
  · -- `u = a x`: the stretch begins before `r` does.
    rw [hu, hx] at e2
    rw [List.append_assoc] at e2
    have e3 : s ++ (x ++ (pow r c ++ v)) = x ++ (r ++ (pow r c ++ v)) := List.append_cancel_left e2
    have hc : x ++ r = s ++ x := by
      have : (s ++ x) ++ (pow r c ++ v) = (x ++ r) ++ (pow r c ++ v) := by
        rw [List.append_assoc, List.append_assoc]
        exact e3
      exact (List.append_cancel_right this).symm
    have hk := conj_pow hc j
    rw [hu, hx, List.append_assoc, ← List.append_assoc (pow s j) x, ← hk, List.append_assoc]
  · -- `a = u x`: the stretch begins after `r` does.
    rw [ha, hx] at e2
    rw [List.append_assoc] at e2
    have e3 : x ++ (s ++ (s ++ b)) = r ++ (x ++ (s ++ b)) := List.append_cancel_left e2
    have hc : x ++ s = r ++ x := by
      have : (x ++ s) ++ (s ++ b) = (r ++ x) ++ (s ++ b) := by
        rw [List.append_assoc, List.append_assoc]
        exact e3
      exact List.append_cancel_right this
    have hk := conj_pow hc j
    rw [ha, hx, List.append_assoc, ← List.append_assoc x (pow s j), hk, List.append_assoc]

theorem getD_append_lt {α : Type} (d : α) :
    ∀ (x y : List α) (i : Nat), i < x.length → (x ++ y).getD i d = x.getD i d
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | a :: x, y, i + 1, h => by
    show (a :: (x ++ y)).getD (i + 1) d = (a :: x).getD (i + 1) d
    rw [List.getD_cons_succ, List.getD_cons_succ]
    exact getD_append_lt d x y i (Nat.lt_of_succ_lt_succ h)

theorem getD_append_ge {α : Type} (d : α) :
    ∀ (x y : List α) (i : Nat), x.length ≤ i → (x ++ y).getD i d = y.getD (i - x.length) d
  | [], _, _, _ => rfl
  | _ :: _, _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a :: x, y, i + 1, h => by
    show (a :: (x ++ y)).getD (i + 1) d = y.getD (i + 1 - (x.length + 1)) d
    rw [List.getD_cons_succ, Nat.succ_sub_succ]
    exact getD_append_ge d x y i (Nat.le_of_succ_le_succ h)

section Blank

variable [NeZero n]

/-- The cells of `f` from `P` outward hold the word `w`, and blanks after
    it. -/
def Hold (f : Int → Fin n) (P : Int) (w : List (Fin n)) : Prop :=
  ∀ i : Nat, f (P + i) = w.getD i (blank n)

/-- A word without the blanks at its end. -/
def strip : List (Fin n) → List (Fin n)
  | [] => []
  | x :: xs =>
    match strip xs with
    | [] => if x = blank n then [] else [x]
    | y :: ys => x :: y :: ys

theorem getD_strip : ∀ (w : List (Fin n)) (i : Nat),
    (strip w).getD i (blank n) = w.getD i (blank n)
  | [], _ => rfl
  | x :: xs, i => by
    have ih := getD_strip xs
    cases hs : strip xs with
    | nil =>
      rw [hs] at ih
      by_cases hx : x = blank n
      · have e : strip (x :: xs) = [] := by
          show (match strip xs with
            | [] => if x = blank n then [] else [x]
            | y :: ys => x :: y :: ys) = []
          rw [hs]
          exact if_pos hx
        rw [e, List.getD_nil]
        cases i with
        | zero => exact hx.symm
        | succ i =>
          rw [List.getD_cons_succ, ← ih i, List.getD_nil]
      · have e : strip (x :: xs) = [x] := by
          show (match strip xs with
            | [] => if x = blank n then [] else [x]
            | y :: ys => x :: y :: ys) = [x]
          rw [hs]
          exact if_neg hx
        rw [e]
        cases i with
        | zero => rfl
        | succ i =>
          rw [List.getD_cons_succ, List.getD_cons_succ, ← ih i]
    | cons y ys =>
      rw [hs] at ih
      have e : strip (x :: xs) = x :: y :: ys := by
        show (match strip xs with
          | [] => if x = blank n then [] else [x]
          | y :: ys => x :: y :: ys) = x :: y :: ys
        rw [hs]
      rw [e]
      cases i with
      | zero => rfl
      | succ i =>
        rw [List.getD_cons_succ, List.getD_cons_succ]
        exact ih i

/-- Blanks at the end of the last part of a word do not matter. -/
theorem hold_strip {f : Int → Fin n} {P : Int} {x y : List (Fin n)} (h : Hold f P (x ++ y)) :
    Hold f P (x ++ strip y) := by
  intro i
  rw [h i]
  by_cases hi : i < x.length
  · rw [getD_append_lt _ _ _ _ hi, getD_append_lt _ _ _ _ hi]
  · rw [getD_append_ge _ _ _ _ (by omega), getD_append_ge _ _ _ _ (by omega), getD_strip]

theorem hold_of_eqPad {f : Int → Fin n} {P : Int} {v w : List (Fin n)} (h : Hold f P w)
    (he : eqPad v w = true) : Hold f P v := by
  intro i
  rw [h i]
  exact (getD_of_eqPad v w he i).symm

/-- The tape `f` with the cells from `P` outward holding `w`. -/
def put (f : Int → Fin n) (P : Int) (w : List (Fin n)) : Int → Fin n :=
  fun x => if x < P then f x else w.getD (x - P).toNat (blank n)

theorem hold_put (f : Int → Fin n) (P : Int) (w : List (Fin n)) : Hold (put f P w) P w := by
  intro i
  show (if P + (i : Int) < P then _ else w.getD (P + (i : Int) - P).toNat (blank n)) = _
  rw [if_neg (by omega)]
  have e : (P + (i : Int) - P).toNat = i := by omega
  rw [e]

theorem put_lt (f : Int → Fin n) (P : Int) (w : List (Fin n)) {x : Int} (h : x < P) :
    put f P w x = f x :=
  if_pos h

end Blank

/-! ## What repeating a stretch does to the cells -/

theorem pump_q (c : PConf m n) (γ l : Int) : ∀ j, (Paste.pump c γ l j).q = c.q
  | 0 => rfl
  | _ + 1 => rfl

theorem pump_f_le (c : PConf m n) (γ l : Int) {x : Int} (h : x ≤ γ + l) :
    ∀ j, (Paste.pump c γ l j).f x = c.f x
  | 0 => rfl
  | j + 1 => by
    show (if Paste.upTo (γ + l) x = true then c.f x
      else (Paste.shift l (Paste.pump c γ l j)).f x) = c.f x
    rw [if_pos (show Paste.upTo (γ + l) x = true from decide_eq_true h)]

theorem pump_f_gt (c : PConf m n) (γ l : Int) {x : Int} (h : γ + l < x) (j : Nat) :
    (Paste.pump c γ l (j + 1)).f x = (Paste.pump c γ l j).f (x - l) := by
  show (if Paste.upTo (γ + l) x = true then c.f x
    else (Paste.shift l (Paste.pump c γ l j)).f x) = _
  rw [if_neg (show ¬ Paste.upTo (γ + l) x = true by
    rw [show Paste.upTo (γ + l) x = false from decide_eq_false (by omega)]
    decide)]
  rfl

/-- A configuration that holds `a s b` holds, with the stretch `s` repeated,
    `a sʲ⁺¹ b`. -/
theorem pump_hold [NeZero n] (c : PConf m n) (P : Int) (a s b : List (Fin n))
    (h : Hold c.f P (a ++ s ++ b)) :
    ∀ j, Hold (Paste.pump c (P + a.length - 1) s.length j).f P (a ++ pow s (j + 1) ++ b)
  | 0 => by
    rw [pow_one]
    exact h
  | j + 1 => by
    have ih := pump_hold c P a s b h j
    intro i
    have e : a ++ pow s (j + 1 + 1) ++ b = (a ++ s) ++ (pow s (j + 1) ++ b) := by
      show a ++ (s ++ pow s (j + 1)) ++ b = _
      rw [List.append_assoc, List.append_assoc, List.append_assoc]
    rw [e]
    by_cases hi : i < a.length + s.length
    · have hl : i < (a ++ s).length := by rw [List.length_append]; exact hi
      rw [pump_f_le c _ _ (by omega), h i, getD_append_lt _ _ _ _ hl, getD_append_lt _ _ _ _ hl]
    · have hl : (a ++ s).length ≤ i := by rw [List.length_append]; omega
      rw [pump_f_gt c _ _ (by omega)]
      have e2 : P + (i : Int) - (s.length : Int) = P + ((i - s.length : Nat) : Int) := by omega
      rw [e2, ih (i - s.length), getD_append_ge _ _ _ _ hl, List.append_assoc,
        getD_append_ge _ _ _ _ (show a.length ≤ i - s.length by omega), List.length_append]
      have e3 : i - s.length - a.length = i - (a.length + s.length) := by omega
      rw [e3]

/-- With its head at or before the second cut, the repeated end of a run is
    the end with the stretch repeated. -/
theorem pumpEnd_eq_pump (e : PConf m n) (γ l : Int) (he : e.p ≤ γ + l) :
    ∀ j, Paste.pumpEnd e γ l j = Paste.pump e γ l j
  | 0 => rfl
  | j + 1 => by
    show Paste.fin (Paste.upTo (γ + l)) e (Paste.shift l (Paste.pumpEnd e γ l j)) =
      Paste.glue (Paste.upTo (γ + l)) e (Paste.shift l (Paste.pump e γ l j))
    unfold Paste.fin
    rw [if_pos (show Paste.upTo (γ + l) e.p = true from decide_eq_true he),
      pumpEnd_eq_pump e γ l he j]

/-- With its head beyond the second cut, the repeated end of a run is the end
    moved outward, on the cells beyond the first cut. -/
theorem pumpEnd_beyond (e : PConf m n) (γ l : Int) (hl : 0 < l) (he : γ + l < e.p) :
    ∀ j, ∃ d : Int, 0 ≤ d ∧ (Paste.pumpEnd e γ l j).q = e.q ∧
      (Paste.pumpEnd e γ l j).p = e.p + d ∧
      ∀ x, γ + d < x → (Paste.pumpEnd e γ l j).f x = e.f (x - d)
  | 0 => ⟨0, Int.le_refl 0, rfl, (Int.add_zero e.p).symm, fun x _ => by
      show e.f x = e.f (x - 0)
      rw [Int.sub_zero]⟩
  | j + 1 => by
    obtain ⟨d, h0, h1, h2, h3⟩ := pumpEnd_beyond e γ l hl he j
    have hS : ¬ Paste.upTo (γ + l) e.p = true := by
      rw [show Paste.upTo (γ + l) e.p = false from decide_eq_false (by omega)]
      decide
    have hfin : Paste.pumpEnd e γ l (j + 1) =
        Paste.glue (Paste.nt (Paste.upTo (γ + l))) (Paste.shift l (Paste.pumpEnd e γ l j)) e := by
      show Paste.fin (Paste.upTo (γ + l)) e (Paste.shift l (Paste.pumpEnd e γ l j)) = _
      unfold Paste.fin
      rw [if_neg hS]
    refine ⟨d + l, by omega, ?_, ?_, fun x hx => ?_⟩
    · rw [hfin]
      exact h1
    · rw [hfin]
      show (Paste.pumpEnd e γ l j).p + l = e.p + (d + l)
      omega
    · rw [hfin]
      show (if Paste.nt (Paste.upTo (γ + l)) x = true then
        (Paste.pumpEnd e γ l j).f (x - l) else e.f x) = e.f (x - (d + l))
      have hx' : Paste.nt (Paste.upTo (γ + l)) x = true := by
        show (!decide (x ≤ γ + l)) = true
        rw [decide_eq_false (by omega)]
        rfl
      rw [if_pos hx', h3 (x - l) (by omega)]
      have e1 : x - l - d = x - (d + l) := by omega
      rw [e1]

/-- A configuration that agrees, `d` cells further out, with one that holds
    a zipper holds that zipper. -/
theorem rep_shift [NeZero n] {P γ d : Int} {e E : PConf m n} {q : Fin m} {t : Tape n}
    (h : Rep P e q t) (hP : γ < P) (hq : E.q = e.q) (hp : E.p = e.p + d)
    (hf : ∀ x, γ + d < x → E.f x = e.f (x - d)) : Rep (P + d) E q t := by
  have hep := h.p
  refine ⟨hq.trans h.q, by omega, ?_, ?_, ?_⟩
  · rw [hf _ (by omega), hp]
    have e1 : e.p + d - d = e.p := by omega
    rw [e1]
    exact h.head
  · intro i hi
    rw [hf _ (by omega), hp]
    have e1 : e.p + d - 1 - (i : Int) - d = e.p - 1 - i := by omega
    rw [e1]
    exact h.left i hi
  · intro i
    rw [hf _ (by omega), hp]
    have e1 : e.p + d + 1 + (i : Int) - d = e.p + 1 + i := by omega
    rw [e1]
    exact h.right i

/-! ## Crossing sequences of a visit -/

section Visit

variable [NeZero n]

/-- The states a visit is in just after each of its moves across the cut
    before cell `g` of the margin, among its first `k` steps. -/
def vcs (M : TM m n) (g : Nat) : Nat → Fin m → Tape n → List (Fin m)
  | 0, _, _ => []
  | k + 1, q, t =>
    match vstep M q t with
    | .more q' t' =>
      if decide (t'.left.length < g) = decide (t.left.length < g) then vcs M g k q' t'
      else q' :: vcs M g k q' t'
    | .halt => []
    | .back _ _ => []

theorem vcs_more_same {M : TM m n} {g k : Nat} {q q' : Fin m} {t t' : Tape n}
    (h : vstep M q t = .more q' t')
    (hc : decide (t'.left.length < g) = decide (t.left.length < g)) :
    vcs M g (k + 1) q t = vcs M g k q' t' := by
  simp only [vcs, h]
  exact if_pos hc

theorem vcs_more_cross {M : TM m n} {g k : Nat} {q q' : Fin m} {t t' : Tape n}
    (h : vstep M q t = .more q' t')
    (hc : ¬ decide (t'.left.length < g) = decide (t.left.length < g)) :
    vcs M g (k + 1) q t = q' :: vcs M g k q' t' := by
  simp only [vcs, h]
  exact if_neg hc

theorem vcs_halt {M : TM m n} {g k : Nat} {q : Fin m} {t : Tape n} (h : vstep M q t = .halt) :
    vcs M g (k + 1) q t = [] := by
  simp only [vcs, h]

theorem vcs_back {M : TM m n} {g k : Nat} {q r : Fin m} {t : Tape n} {w : List (Fin n)}
    (h : vstep M q t = .back r w) : vcs M g (k + 1) q t = [] := by
  simp only [vcs, h]

/-- While a visit is still out there, its crossing sequence at a cut is that
    of the run. -/
theorem cs_vcs {M : TM m n} {P γ : Int} {g : Nat} (hγ : γ = P + g - 1) :
    ∀ (k : Nat) (c : PConf m n) (q : Fin m) (t : Tape n), Rep P c q t →
      ∀ (q' : Fin m) (t' : Tape n), vrun M k q t = .more q' t' →
        Paste.cs M (Paste.upTo γ) k c = vcs M g k q t
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, c, q, t, h, q', t', hr => by
    cases hv : vstep M q t with
    | halt =>
      rw [vrun_succ_halt hv] at hr
      exact nomatch hr
    | back r w =>
      rw [vrun_succ_back hv] at hr
      exact nomatch hr
    | more q1 t1 =>
      have hs := rep_more h hv
      rw [vrun_succ_more hv] at hr
      have ih := cs_vcs hγ k (next M c) q1 t1 hs.2 q' t' hr
      have e1 : Paste.upTo γ (next M c).p = decide (t1.left.length < g) := by
        show decide ((next M c).p ≤ γ) = _
        have := hs.2.p
        exact decide_eq_decide.2 ⟨fun h => by omega, fun h => by omega⟩
      have e2 : Paste.upTo γ c.p = decide (t.left.length < g) := by
        show decide (c.p ≤ γ) = _
        have := h.p
        exact decide_eq_decide.2 ⟨fun h => by omega, fun h => by omega⟩
      by_cases hc : decide (t1.left.length < g) = decide (t.left.length < g)
      · rw [Paste.cs_succ_same k (by rw [e1, e2]; exact hc), vcs_more_same hv hc]
        exact ih
      · rw [Paste.cs_succ_cross k (by rw [e1, e2]; exact hc), vcs_more_cross hv hc, ih, hs.2.q]

/-- A visit that has ended within `K` steps ended at one of them. -/
theorem vrun_end {M : TM m n} : ∀ (K : Nat) (q : Fin m) (t : Tape n),
    (∀ q' t', vrun M K q t ≠ .more q' t') →
      ∃ k q1 t1, k < K ∧ vrun M k q t = .more q1 t1 ∧ vstep M q1 t1 = vrun M K q t ∧
        ∀ g, vcs M g K q t = vcs M g k q t
  | 0, q, t, h => absurd rfl (h q t)
  | K + 1, q, t, h => by
    cases hv : vstep M q t with
    | halt =>
      exact ⟨0, q, t, Nat.succ_pos K, rfl, by rw [vrun_succ_halt hv, hv], fun g => vcs_halt hv⟩
    | back r w =>
      exact ⟨0, q, t, Nat.succ_pos K, rfl, by rw [vrun_succ_back hv, hv], fun g => vcs_back hv⟩
    | more q' t' =>
      rw [vrun_succ_more hv] at h
      obtain ⟨k, q1, t1, hk, h1, h2, h3⟩ := vrun_end K q' t' h
      refine ⟨k + 1, q1, t1, by omega, by rw [vrun_succ_more hv]; exact h1,
        by rw [vrun_succ_more hv]; exact h2, fun g => ?_⟩
      by_cases hc : decide (t'.left.length < g) = decide (t.left.length < g)
      · rw [vcs_more_same hv hc, vcs_more_same hv hc]
        exact h3 g
      · rw [vcs_more_cross hv hc, vcs_more_cross hv hc, h3 g]

/-- While a visit is out there the cells before the margin are as they were. -/
theorem more_keeps {M : TM m n} {P : Int} :
    ∀ (k : Nat) (c : PConf m n) (q : Fin m) (t : Tape n), Rep P c q t →
      ∀ (q' : Fin m) (t' : Tape n), vrun M k q t = .more q' t' →
        ∀ x, x < P → (iter M k c).f x = c.f x
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, c, q, t, h, q', t', hr, x, hx => by
    cases hv : vstep M q t with
    | halt =>
      rw [vrun_succ_halt hv] at hr
      exact nomatch hr
    | back r w =>
      rw [vrun_succ_back hv] at hr
      exact nomatch hr
    | more q1 t1 =>
      have hs := rep_more h hv
      rw [vrun_succ_more hv] at hr
      rw [iter_succ', more_keeps k (next M c) q1 t1 hs.2 q' t' hr x hx]
      exact next_f_of_ne M c (by have := h.p; omega)

/-- The last step of a visit crosses no cut of the margin. -/
theorem cs_last {M : TM m n} {P γ : Int} {c : PConf m n} {q : Fin m} {t : Tape n}
    (h : Rep P c q t) (hγ : P ≤ γ) (hv : ∀ q' t', vstep M q t ≠ .more q' t') :
    Paste.cs M (Paste.upTo γ) 1 c = [] := by
  have hsame : Paste.upTo γ (next M c).p = Paste.upTo γ c.p := by
    cases hs : vstep M q t with
    | more q' t' => exact absurd hs (hv q' t')
    | halt =>
      have hh : halting M c := rep_halt h hs
      rw [next_of_halt hh]
    | back r w =>
      obtain ⟨_, _, h3, _⟩ := rep_back h hs
      have hp := h.p
      have hadj := next_p M c
      show decide ((next M c).p ≤ γ) = decide (c.p ≤ γ)
      rw [decide_eq_true (by omega), decide_eq_true (by omega)]
  rw [Paste.cs_succ_same 0 hsame]
  rfl

/-! ### The crossing sequences at two cuts in one pass -/

/-- Up to `k` steps of a visit, with the head on cell `p` of the margin, and
    the crossing sequences at the cuts before the cells `g1` and `g2`, latest
    first, added to `c1` and `c2`. -/
def vtr (M : TM m n) (g1 g2 : Nat) :
    Nat → Fin m → Tape n → Nat → List (Fin m) → List (Fin m) →
      Out m n × List (Fin m) × List (Fin m)
  | 0, q, t, _, c1, c2 => (.more q t, c1, c2)
  | k + 1, q, t, p, c1, c2 =>
    match M.trans q t.head with
    | .halt => (.halt, c1, c2)
    | .step w d q' =>
      match d with
      | .R =>
        if p + 1 = g1 then
          vtr M g1 g2 k q' ⟨w :: t.left, t.right.headD (blank n), t.right.tail⟩ (p + 1)
            (q' :: c1) c2
        else if p + 1 = g2 then
          vtr M g1 g2 k q' ⟨w :: t.left, t.right.headD (blank n), t.right.tail⟩ (p + 1)
            c1 (q' :: c2)
        else
          vtr M g1 g2 k q' ⟨w :: t.left, t.right.headD (blank n), t.right.tail⟩ (p + 1) c1 c2
      | .L =>
        match t.left with
        | [] => (.back q' (w :: t.right), c1, c2)
        | l :: ls =>
          if p = g1 then vtr M g1 g2 k q' ⟨ls, l, w :: t.right⟩ (p - 1) (q' :: c1) c2
          else if p = g2 then vtr M g1 g2 k q' ⟨ls, l, w :: t.right⟩ (p - 1) c1 (q' :: c2)
          else vtr M g1 g2 k q' ⟨ls, l, w :: t.right⟩ (p - 1) c1 c2

theorem cross_iff (p g : Nat) : decide (p + 1 < g) = decide (p < g) ↔ p + 1 ≠ g := by
  rw [decide_eq_decide]
  constructor
  · intro h e
    have := h.2 (by omega)
    omega
  · intro h
    exact ⟨fun h1 => by omega, fun h1 => by omega⟩

theorem cross_iff' (p g : Nat) : decide (p < g) = decide (p + 1 < g) ↔ p + 1 ≠ g := by
  rw [decide_eq_decide]
  constructor
  · intro h e
    have := h.1 (by omega)
    omega
  · intro h
    exact ⟨fun h1 => by omega, fun h1 => by omega⟩

theorem rev_cons {α : Type} (x : α) (l c : List α) : (x :: l).reverse ++ c = l.reverse ++ (x :: c) := by
  rw [List.reverse_cons, List.append_assoc]
  rfl

/-- `vtr` is the visit and its two crossing sequences. -/
theorem vtr_eq {M : TM m n} {g1 g2 : Nat} (hg : g1 ≠ g2) :
    ∀ (k : Nat) (q : Fin m) (t : Tape n) (p : Nat) (c1 c2 : List (Fin m)), p = t.left.length →
      vtr M g1 g2 k q t p c1 c2 =
        (vrun M k q t, (vcs M g1 k q t).reverse ++ c1, (vcs M g2 k q t).reverse ++ c2)
  | 0, q, t, p, c1, c2, _ => rfl
  | k + 1, q, t, p, c1, c2, hp => by
    cases hM : M.trans q t.head with
    | halt =>
      have hv := vstep_halt hM
      rw [vrun_succ_halt hv, vcs_halt hv, vcs_halt hv]
      simp only [vtr, hM]
      rfl
    | step w d q' =>
      cases d with
      | R =>
        have hv := vstep_R hM
        have hlen : (w :: t.left).length = t.left.length + 1 := rfl
        rw [vrun_succ_more hv]
        by_cases h1 : p + 1 = g1
        · have e : vtr M g1 g2 (k + 1) q t p c1 c2 =
              vtr M g1 g2 k q' ⟨w :: t.left, t.right.headD (blank n), t.right.tail⟩ (p + 1)
                (q' :: c1) c2 := by
            simp only [vtr, hM]
            exact if_pos h1
          rw [e, vtr_eq hg k q' _ (p + 1) (q' :: c1) c2 (by rw [hp]; rfl),
            vcs_more_cross (g := g1) hv (fun hc => (cross_iff _ _).1 hc (by rw [← hp]; exact h1)),
            vcs_more_same (g := g2) hv ((cross_iff _ _).2 (by rw [← hp, h1]; exact hg)),
            rev_cons]
        · by_cases h2 : p + 1 = g2
          · have e : vtr M g1 g2 (k + 1) q t p c1 c2 =
                vtr M g1 g2 k q' ⟨w :: t.left, t.right.headD (blank n), t.right.tail⟩ (p + 1)
                  c1 (q' :: c2) := by
              simp only [vtr, hM]
              rw [if_neg h1]
              exact if_pos h2
            rw [e, vtr_eq hg k q' _ (p + 1) c1 (q' :: c2) (by rw [hp]; rfl),
              vcs_more_same (g := g1) hv ((cross_iff _ _).2 (by rw [← hp]; exact h1)),
              vcs_more_cross (g := g2) hv
                (fun hc => (cross_iff _ _).1 hc (by rw [← hp]; exact h2)),
              rev_cons]
          · have e : vtr M g1 g2 (k + 1) q t p c1 c2 =
                vtr M g1 g2 k q' ⟨w :: t.left, t.right.headD (blank n), t.right.tail⟩ (p + 1)
                  c1 c2 := by
              simp only [vtr, hM]
              rw [if_neg h1]
              exact if_neg h2
            rw [e, vtr_eq hg k q' _ (p + 1) c1 c2 (by rw [hp]; rfl),
              vcs_more_same (g := g1) hv ((cross_iff _ _).2 (by rw [← hp]; exact h1)),
              vcs_more_same (g := g2) hv ((cross_iff _ _).2 (by rw [← hp]; exact h2))]
      | L =>
        cases hl : t.left with
        | nil =>
          have hv := vstep_L_nil hM hl
          rw [vrun_succ_back hv, vcs_back hv, vcs_back hv]
          simp only [vtr, hM, hl]
          rfl
        | cons l ls =>
          have hv := vstep_L_cons hM hl
          have hp' : p = ls.length + 1 := by rw [hp, hl]; rfl
          rw [vrun_succ_more hv]
          by_cases h1 : p = g1
          · have e : vtr M g1 g2 (k + 1) q t p c1 c2 =
                vtr M g1 g2 k q' ⟨ls, l, w :: t.right⟩ (p - 1) (q' :: c1) c2 := by
              simp only [vtr, hM, hl]
              exact if_pos h1
            rw [e, vtr_eq hg k q' _ (p - 1) (q' :: c1) c2 (by rw [hp']; rfl),
              vcs_more_cross (g := g1) hv (fun hc => by
                rw [hl] at hc
                exact (cross_iff' _ _).1 hc (by rw [← hp']; exact h1)),
              vcs_more_same (g := g2) hv (by
                rw [hl]
                exact (cross_iff' _ _).2 (by rw [← hp', h1]; exact hg)),
              rev_cons]
          · by_cases h2 : p = g2
            · have e : vtr M g1 g2 (k + 1) q t p c1 c2 =
                  vtr M g1 g2 k q' ⟨ls, l, w :: t.right⟩ (p - 1) c1 (q' :: c2) := by
                simp only [vtr, hM, hl]
                rw [if_neg h1]
                exact if_pos h2
              rw [e, vtr_eq hg k q' _ (p - 1) c1 (q' :: c2) (by rw [hp']; rfl),
                vcs_more_same (g := g1) hv (by
                  rw [hl]
                  exact (cross_iff' _ _).2 (by rw [← hp']; exact h1)),
                vcs_more_cross (g := g2) hv (fun hc => by
                  rw [hl] at hc
                  exact (cross_iff' _ _).1 hc (by rw [← hp']; exact h2)),
                rev_cons]
            · have e : vtr M g1 g2 (k + 1) q t p c1 c2 =
                  vtr M g1 g2 k q' ⟨ls, l, w :: t.right⟩ (p - 1) c1 c2 := by
                simp only [vtr, hM, hl]
                rw [if_neg h1]
                exact if_neg h2
              rw [e, vtr_eq hg k q' _ (p - 1) c1 c2 (by rw [hp']; rfl),
                vcs_more_same (g := g1) hv (by
                  rw [hl]
                  exact (cross_iff' _ _).2 (by rw [← hp']; exact h1)),
                vcs_more_same (g := g2) hv (by
                  rw [hl]
                  exact (cross_iff' _ _).2 (by rw [← hp']; exact h2))]

/-- The visit of `t`, from its first cell, with its crossing sequences at the
    cuts before the cells `g1` and `g2`. -/
def vtr0 (M : TM m n) (g1 g2 K : Nat) (q : Fin m) (t : Tape n) :
    Out m n × List (Fin m) × List (Fin m) :=
  vtr M g1 g2 K q t t.left.length [] []

theorem vtr0_spec {M : TM m n} {g1 g2 K : Nat} {q : Fin m} {t : Tape n} {o : Out m n}
    {c1 c2 : List (Fin m)} (hg : g1 ≠ g2) (h : vtr0 M g1 g2 K q t = (o, c1, c2)) (hc : c1 = c2) :
    vrun M K q t = o ∧ vcs M g1 K q t = vcs M g2 K q t := by
  unfold vtr0 at h
  rw [vtr_eq hg K q t _ [] [] rfl] at h
  injection h with e1 e2
  injection e2 with e2 e3
  rw [List.append_nil] at e2 e3
  refine ⟨e1, ?_⟩
  have : (vcs M g1 K q t).reverse = (vcs M g2 K q t).reverse := by rw [e2, e3, hc]
  exact List.reverse_inj.1 this

/-! ## Lemma P for a visit

A visit to the word `a s b` whose crossing sequences at the cuts before and
after `s` agree is, with `s` repeated, a visit to `a sʲ⁺¹ b` that ends the
same way. -/

omit [NeZero n] in
theorem iter_halting {M : TM m n} {c : PConf m n} (h : halting M c) : ∀ k, iter M k c = c
  | 0 => rfl
  | k + 1 => by
    show next M (iter M k c) = c
    rw [iter_halting h k]
    exact next_of_halt h

omit [NeZero n] in
/-- A run that reaches a configuration with the head elsewhere reaches it a
    first time, and has not halted before. -/
theorem reach_first {M : TM m n} {c E : PConf m n} {t : Nat} (h : iter M t c = E)
    (hne : E.p ≠ c.p) :
    ∃ t', (∀ i, i ≤ t' → ¬ halting M (iter M i c)) ∧ iter M (t' + 1) c = E := by
  -- the first time that halts or is `t`: the run is on `E` from then on
  obtain ⟨k, hk, hmin⟩ := exists_first (P := fun k => halting M (iter M k c) ∨ k = t)
    ⟨t, Or.inr rfl⟩
  have hkt : k ≤ t := Nat.le_of_not_lt fun hlt => hmin t hlt (Or.inr rfl)
  have hkE : iter M k c = E := by
    rcases hk with hh | rfl
    · have e : iter M ((t - k) + k) c = iter M (t - k) (iter M k c) := iter_add M _ _ c
      rw [show (t - k) + k = t by omega, iter_halting hh, h] at e
      exact e.symm
    · exact h
  cases k with
  | zero => exact absurd (congrArg PConf.p hkE).symm hne
  | succ k => exact ⟨k, fun i hi hh => hmin i (by omega) (Or.inl hh), hkE⟩

omit [NeZero n] in
/-- A run that reaches a configuration from which no run halts does not
    halt. -/
theorem never_of_reach {M : TM m n} {c E : PConf m n} {t : Nat} (h : iter M t c = E)
    (hE : ∀ i, ¬ halting M (iter M i E)) : ∀ i, ¬ halting M (iter M i c) := by
  intro i hh
  by_cases hi : i < t
  · have e : iter M ((t - i) + i) c = iter M (t - i) (iter M i c) := iter_add M _ _ c
    have e2 : (t - i) + i = t := by omega
    rw [e2, iter_halting hh, h] at e
    exact hE 0 (by show halting M E; rw [e]; exact hh)
  · have e : iter M ((i - t) + t) c = iter M (i - t) (iter M t c) := iter_add M _ _ c
    have e2 : (i - t) + t = i := by omega
    rw [e2, h] at e
    exact hE (i - t) (by rw [← e]; exact hh)

/-- The configuration `c` with its margin holding `w`. -/
def base (c : PConf m n) (w : List (Fin n)) : PConf m n :=
  ⟨c.q, c.p, put c.f c.p w⟩

theorem rep_base (c : PConf m n) (w : List (Fin n)) : Rep c.p (base c w) c.q (start w) :=
  rep_start (base c w) w (hold_put c.f c.p w)

/-- A configuration whose margin holds `a sʲ⁺¹ b` is the one whose margin
    holds `a s b`, with the stretch repeated. -/
theorem pump_base (c : PConf m n) (a s b : List (Fin n)) (hs : 0 < s.length) (j : Nat)
    (hc : Hold c.f c.p (a ++ pow s (j + 1) ++ b)) :
    Paste.pump (base c (a ++ s ++ b)) (c.p + a.length - 1) s.length j = c := by
  refine ext' (pump_q _ _ _ j) (Paste.pump_p _ _ _ j) fun x => ?_
  by_cases hx : x < c.p
  · rw [pump_f_le _ _ _ (show x ≤ c.p + (a.length : Int) - 1 + (s.length : Int) by omega)]
    exact put_lt _ _ _ hx
  · have e : x = c.p + (((x - c.p).toNat : Nat) : Int) := by omega
    rw [e, pump_hold (base c (a ++ s ++ b)) c.p a s b (hold_put _ _ _) j, hc]

/-- The two crossing sequences of the base run, from those of the visit. -/
theorem cs_base {M : TM m n} {c : PConf m n} {a s b : List (Fin n)} {k : Nat} {q1 : Fin m}
    {t1 : Tape n} (hk : vrun M k c.q (start (a ++ s ++ b)) = .more q1 t1)
    (hcs : vcs M a.length k c.q (start (a ++ s ++ b)) =
      vcs M (a.length + s.length) k c.q (start (a ++ s ++ b))) :
    Paste.cs M (Paste.upTo (c.p + a.length - 1)) k (base c (a ++ s ++ b)) =
      Paste.cs M (Paste.upTo (c.p + a.length - 1 + s.length)) k (base c (a ++ s ++ b)) := by
  rw [cs_vcs (g := a.length) rfl k _ _ _ (rep_base c _) q1 t1 hk,
    cs_vcs (g := a.length + s.length) (by omega) k _ _ _ (rep_base c _) q1 t1 hk]
  exact hcs

/-- **Lemma P, a visit that halts.** -/
theorem pump_halt {M : TM m n} {a s b : List (Fin n)} {K : Nat} (ha : 0 < a.length)
    (hs : 0 < s.length) (c : PConf m n)
    (hrun : vrun M K c.q (start (a ++ s ++ b)) = .halt)
    (hcs : vcs M a.length K c.q (start (a ++ s ++ b)) =
      vcs M (a.length + s.length) K c.q (start (a ++ s ++ b)))
    (j : Nat) (hc : Hold c.f c.p (a ++ pow s (j + 1) ++ b)) :
    ∃ t, halting M (iter M t c) := by
  obtain ⟨k, q1, t1, _, hk, hv, hg⟩ := vrun_end K c.q _ (fun q' t' h => by
    rw [hrun] at h
    exact nomatch h)
  rw [hrun] at hv
  rw [hg, hg] at hcs
  obtain ⟨_, hrep⟩ := run_more k _ _ _ (rep_base c (a ++ s ++ b)) q1 t1 hk
  have hh : halting M (iter M k (base c (a ++ s ++ b))) := rep_halt hrep hv
  obtain ⟨t, ht, _⟩ := Paste.pump_run M (base c (a ++ s ++ b)) (c.p + a.length - 1) s.length
    (by omega) k (show c.p ≤ c.p + (a.length : Int) - 1 by omega) (cs_base hk hcs) j
  rw [pump_base c a s b hs j hc] at ht
  exact ⟨t, by rw [ht]; exact Paste.pump_halting M _ _ _ (by omega) hh j⟩

/-- **Lemma P, a visit that comes back.** The visit to `a sʲ⁺¹ b` comes back
    in the same state, and where the visit to `a s b` left `w'` it leaves
    `w'` with the cells of `s` repeated. -/
theorem pump_back {M : TM m n} {a s b w' : List (Fin n)} {r : Fin m} {K : Nat}
    (ha : 0 < a.length) (hs : 0 < s.length) (c : PConf m n)
    (hrun : vrun M K c.q (start (a ++ s ++ b)) = .back r w')
    (hcs : vcs M a.length K c.q (start (a ++ s ++ b)) =
      vcs M (a.length + s.length) K c.q (start (a ++ s ++ b)))
    (hw : a.length + s.length ≤ w'.length)
    (j : Nat) (hc : Hold c.f c.p (a ++ pow s (j + 1) ++ b)) :
    ∃ t, (∀ i, i ≤ t → ¬ halting M (iter M i c)) ∧ (iter M (t + 1) c).q = r ∧
      (iter M (t + 1) c).p = c.p - 1 ∧
      Hold (iter M (t + 1) c).f c.p
        (w'.take a.length ++ pow ((w'.drop a.length).take s.length) (j + 1) ++
          (w'.drop a.length).drop s.length) ∧
      ∀ x, x < c.p → (iter M (t + 1) c).f x = c.f x := by
  obtain ⟨k, q1, t1, _, hk, hv, hg⟩ := vrun_end K c.q _ (fun q' t' h => by
    rw [hrun] at h
    exact nomatch h)
  rw [hrun] at hv
  rw [hg, hg] at hcs
  have hrep0 := rep_base c (a ++ s ++ b)
  obtain ⟨_, hrep⟩ := run_more k _ _ _ hrep0 q1 t1 hk
  have hkeep := more_keeps k _ _ _ hrep0 q1 t1 hk
  obtain ⟨_, hq, hp, hf⟩ := rep_back hrep hv
  have hlast : ∀ γ : Int, c.p ≤ γ →
      Paste.cs M (Paste.upTo γ) (k + 1) (base c (a ++ s ++ b)) =
        Paste.cs M (Paste.upTo γ) k (base c (a ++ s ++ b)) := by
    intro γ hγ
    rw [Paste.cs_add M (Paste.upTo γ) 1 k, cs_last hrep hγ (fun q' t' h => by
      rw [hv] at h
      exact nomatch h), List.append_nil]
  have hcs' : Paste.cs M (Paste.upTo (c.p + a.length - 1)) (k + 1) (base c (a ++ s ++ b)) =
      Paste.cs M (Paste.upTo (c.p + a.length - 1 + s.length)) (k + 1) (base c (a ++ s ++ b)) := by
    rw [hlast _ (by omega), hlast _ (by omega)]
    exact cs_base hk hcs
  obtain ⟨t, ht, _⟩ := Paste.pump_run M (base c (a ++ s ++ b)) (c.p + a.length - 1) s.length
    (by omega) (k + 1) (show c.p ≤ c.p + (a.length : Int) - 1 by omega) hcs' j
  rw [pump_base c a s b hs j hc] at ht
  -- The end of the base run.
  have he : iter M (k + 1) (base c (a ++ s ++ b)) = next M (iter M k (base c (a ++ s ++ b))) := rfl
  rw [he, pumpEnd_eq_pump _ _ _ (by rw [hp]; omega)] at ht
  have hsplit : w'.take a.length ++ (w'.drop a.length).take s.length ++
      (w'.drop a.length).drop s.length = w' := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hla : (w'.take a.length).length = a.length := by
    rw [List.length_take]
    omega
  have hls : ((w'.drop a.length).take s.length).length = s.length := by
    rw [List.length_take, List.length_drop]
    omega
  have hhold := pump_hold (next M (iter M k (base c (a ++ s ++ b)))) c.p (w'.take a.length)
    ((w'.drop a.length).take s.length) ((w'.drop a.length).drop s.length) (by
      rw [hsplit]
      exact hf) j
  rw [hla, hls] at hhold
  obtain ⟨t', hno, hE⟩ := reach_first ht (by
    rw [Paste.pump_p, hp]
    omega)
  refine ⟨t', hno, ?_, ?_, ?_, ?_⟩
  · rw [hE, pump_q]
    exact hq
  · rw [hE, Paste.pump_p]
    exact hp
  · rw [hE]
    exact hhold
  · intro x hx
    rw [hE, pump_f_le _ _ _ (by omega), next_f_of_ne M _ (by have := hrep.p; omega), hkeep x hx]
    exact put_lt _ _ _ hx

/-- **Lemma P, a visit that never comes back, beyond the stretch.** After
    `T` steps the run holds, from a cell beyond `s`, a zipper from which a
    stretch of the visit comes round further out. -/
theorem pump_beyond {M : TM m n} {a s b : List (Fin n)} {T I bb : Nat} {q1 q3 : Fin m}
    {tz tz' t3 : Tape n} (ha : 0 < a.length) (hs : 0 < s.length) (c : PConf m n)
    (hrun : vrun M T c.q (start (a ++ s ++ b)) = .more q3 t3)
    (hcs : vcs M a.length T c.q (start (a ++ s ++ b)) =
      vcs M (a.length + s.length) T c.q (start (a ++ s ++ b)))
    (hrep : Rep (c.p + I) (iter M T (base c (a ++ s ++ b))) q1 tz)
    (hI : a.length + s.length ≤ I) (hb : 0 < bb) (hloop : vrun M bb q1 tz = .more q1 tz')
    (hext : extB tz tz' = true)
    (j : Nat) (hc : Hold c.f c.p (a ++ pow s (j + 1) ++ b)) :
    ∀ i, ¬ halting M (iter M i c) := by
  obtain ⟨t, ht, _⟩ := Paste.pump_run M (base c (a ++ s ++ b)) (c.p + a.length - 1) s.length
    (by omega) T (show c.p ≤ c.p + (a.length : Int) - 1 by omega) (cs_base hrun hcs) j
  rw [pump_base c a s b hs j hc] at ht
  have hep := hrep.p
  obtain ⟨d, _, h1, h2, h3⟩ := pumpEnd_beyond (iter M T (base c (a ++ s ++ b)))
    (c.p + a.length - 1) s.length (by omega) (by omega) j
  have hR := rep_shift (γ := c.p + a.length - 1) hrep (by omega) h1 h2 h3
  exact never_of_reach ht fun i => never_of_loop hb hloop hext i _ _ hR

omit [NeZero n] in
/-- A run that stays on one side of a cut does there what it does whatever
    the other side holds. -/
theorem glue_stay (M : TM m n) (S : Int → Bool) (X : PConf m n) :
    ∀ (t : Nat) (a : PConf m n), Paste.cs M S t a = [] → S a.p = true →
      iter M t (Paste.glue S a X) = Paste.glue S (iter M t a) X ∧ S (iter M t a).p = true
  | 0, _, _, h => ⟨rfl, h⟩
  | t + 1, a, hcs, h => by
    by_cases hs : S (next M a).p = S a.p
    · rw [Paste.cs_succ_same t hs] at hcs
      obtain ⟨e1, e2⟩ := glue_stay M S X t (next M a) hcs (hs.trans h)
      rw [iter_succ', Paste.next_glue M S a X h, iter_succ']
      exact ⟨e1, e2⟩
    · rw [Paste.cs_succ_cross t hs] at hcs
      exact absurd hcs (List.cons_ne_nil _ _)

omit [NeZero n] in
theorem halting_glue (M : TM m n) (S : Int → Bool) (a X : PConf m n) (h : S a.p = true) :
    halting M (Paste.glue S a X) ↔ halting M a := by
  show M.trans a.q (if S a.p = true then a.f a.p else X.f a.p) = .halt ↔ _
  rw [if_pos h]
  exact Iff.rfl

/-- A zipper that a stretch of the visit brings back as it was, without the
    head crossing the cut before cell `g`: with anything beyond that cut, the
    run never halts. -/
theorem loop_before {M : TM m n} {P : Int} {g bb : Nat} {q1 : Fin m} {t1 t2 : Tape n}
    (X : PConf m n) (hb : 0 < bb) (hloop : vrun M bb q1 t1 = .more q1 t2)
    (hleft : t2.left = t1.left) (hhead : t2.head = t1.head) (hright : eqPad t2.right t1.right = true)
    (hpos : t1.left.length < g) (hcs : vcs M g bb q1 t1 = []) :
    ∀ (i : Nat) (e : PConf m n), Rep P e q1 t1 →
      ¬ halting M (iter M i (Paste.glue (Paste.upTo (P + g - 1)) e X)) := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro e he
    obtain ⟨hno, hrep2⟩ := run_more bb e q1 t1 he q1 t2 hloop
    have hcse : Paste.cs M (Paste.upTo (P + g - 1)) bb e = [] := by
      rw [cs_vcs rfl bb e q1 t1 he q1 t2 hloop]
      exact hcs
    have hS : Paste.upTo (P + g - 1) e.p = true := by
      have := he.p
      exact decide_eq_true (by omega)
    by_cases hi : i < bb
    · have hpre : Paste.cs M (Paste.upTo (P + g - 1)) i e = [] := by
        have e1 := Paste.cs_add M (Paste.upTo (P + g - 1)) (bb - i) i e
        rw [show i + (bb - i) = bb by omega, hcse] at e1
        exact (List.append_eq_nil_iff.1 e1.symm).1
      obtain ⟨e1, e2⟩ := glue_stay M _ X i e hpre hS
      rw [e1, halting_glue M _ _ X e2]
      exact hno i hi
    · obtain ⟨e1, _⟩ := glue_stay M _ X bb e hcse hS
      have e3 : iter M ((i - bb) + bb) (Paste.glue (Paste.upTo (P + g - 1)) e X) =
          iter M (i - bb) (iter M bb (Paste.glue (Paste.upTo (P + g - 1)) e X)) := iter_add M _ _ _
      have e4 : (i - bb) + bb = i := by omega
      rw [e4, e1] at e3
      rw [e3]
      have hrep1 : Rep P (iter M bb e) q1 t1 := by
        have hp2 := hrep2.p
        refine ⟨hrep2.q, by rw [hp2, hleft], hrep2.head.trans hhead, ?_, ?_⟩
        · intro k hk
          rw [← hleft]
          exact hrep2.left k (by rw [hleft]; exact hk)
        · intro k
          rw [hrep2.right k]
          exact getD_of_eqPad _ _ hright k
      exact ih (i - bb) (by omega) _ hrep1

/-- **Lemma P, a visit that never comes back, before the stretch.** After
    `T` steps the visit is on a zipper that a stretch of it brings back as it
    was, without the head reaching `s`. -/
theorem pump_before {M : TM m n} {a s b : List (Fin n)} {T bb : Nat} {q1 : Fin m}
    {t1 t2 : Tape n} (hs : 0 < s.length) (c : PConf m n)
    (hrun : vrun M T c.q (start (a ++ s ++ b)) = .more q1 t1)
    (hcs : vcs M a.length T c.q (start (a ++ s ++ b)) =
      vcs M (a.length + s.length) T c.q (start (a ++ s ++ b)))
    (hb : 0 < bb) (hloop : vrun M bb q1 t1 = .more q1 t2)
    (hleft : t2.left = t1.left) (hhead : t2.head = t1.head) (hright : eqPad t2.right t1.right = true)
    (hpos : t1.left.length < a.length) (hcs0 : vcs M a.length bb q1 t1 = [])
    (j : Nat) (hc : Hold c.f c.p (a ++ pow s (j + 1) ++ b)) :
    ∀ i, ¬ halting M (iter M i c) := by
  obtain ⟨t, ht, _⟩ := Paste.pump_run M (base c (a ++ s ++ b)) (c.p + a.length - 1) s.length
    (by omega) T (show c.p ≤ c.p + (a.length : Int) - 1 by omega) (cs_base hrun hcs) j
  rw [pump_base c a s b hs j hc] at ht
  obtain ⟨_, hrep⟩ := run_more T _ _ _ (rep_base c (a ++ s ++ b)) q1 t1 hrun
  have hep := hrep.p
  rw [pumpEnd_eq_pump _ _ _ (by omega)] at ht
  -- The repeated end is the end up to the first cut, with something beyond.
  have hglue : Paste.pump (iter M T (base c (a ++ s ++ b))) (c.p + a.length - 1) s.length j =
      Paste.glue (Paste.upTo (c.p + a.length - 1)) (iter M T (base c (a ++ s ++ b)))
        (Paste.pump (iter M T (base c (a ++ s ++ b))) (c.p + a.length - 1) s.length j) := by
    refine ext' (pump_q _ _ _ j) (Paste.pump_p _ _ _ j) fun x => ?_
    show _ = (if Paste.upTo (c.p + a.length - 1) x = true then _ else _)
    by_cases hx : x ≤ c.p + a.length - 1
    · rw [if_pos (show Paste.upTo (c.p + a.length - 1) x = true from decide_eq_true hx),
        pump_f_le _ _ _ (by omega)]
    · rw [if_neg (show ¬ Paste.upTo (c.p + a.length - 1) x = true by
        rw [show Paste.upTo (c.p + a.length - 1) x = false from decide_eq_false hx]
        decide)]
  rw [hglue] at ht
  exact never_of_reach ht fun i =>
    loop_before _ hb hloop hleft hhead hright hpos hcs0 i _ hrep

end Visit

/-! ## The table of a side -/

/-- A word, when `rep` is empty: `pre ++ post`. Otherwise a *block*: the
    words `pre ++ repᴸ ++ post` for `L ≥ 1`, `L` the *counter*. -/
structure Entry (n : Nat) where
  pre : List (Fin n)
  rep : List (Fin n)
  post : List (Fin n)

/-- The word of an entry with the counter `L`. -/
def Entry.word (e : Entry n) (L : Nat) : List (Fin n) :=
  e.pre ++ pow e.rep L ++ e.post

/-- The counters an entry has: `0` for a word, `1` and up for a block. -/
def Entry.valid (e : Entry n) (L : Nat) : Bool :=
  if e.rep.isEmpty then decide (L = 0) else decide (1 ≤ L)

/-- How the run that proves the rule of a block ends: on a halting
    instruction; back in state `r`, leaving a word of the block `a`, with the
    counter `c` when the block visited had the least counter the rule is
    used for; never, by a stretch `loopB _ a b k` of the visit that comes
    round beyond the repeated stretch; or never, by a configuration after `a`
    steps that is the same `b` steps later, before it. -/
inductive End (m : Nat) where
  | halts
  | back (r : Fin m) (a : Nat) (c : Nat)
  | beyond (a b k : Nat)
  | before (a b : Nat)

/-- What the table has for an entry and an entering state. `small`: how the
    visit is checked for each counter that is followed directly, the counter
    `0` of a word or the counters `1, …, small.length` of a block. For a
    block and the counters above those, the rule: `cut` cells of the word
    with counter `0` come before the stretch repeated, and `fin` says how the
    visit to that word ends. -/
structure Row (m : Nat) where
  small : List Hint
  cut : Nat
  fin : End m

/-- The table of one side: entries, each with a row for every state. -/
abbrev Table (m n : Nat) := List (Entry n × List (Row m))

def entryAt (T : Table m n) (a : Nat) : Entry n :=
  (T.getD a (⟨[], [], []⟩, [])).1

def rowAt (T : Table m n) (a : Nat) (q : Fin m) : Row m :=
  (T.getD a (⟨[], [], []⟩, [])).2.getD q.val ⟨[], 0, .halts⟩

theorem valid_add {e : Entry n} {c : Nat} (h : e.valid c = true) (hc : 1 ≤ c) (j : Nat) :
    e.valid (c + j) = true := by
  unfold Entry.valid at h ⊢
  cases he : e.rep.isEmpty with
  | true =>
    rw [he, if_pos rfl] at h
    have := of_decide_eq_true h
    omega
  | false =>
    rw [if_neg (by decide)]
    exact decide_eq_true (by omega)

/-- How a margin with the entry `a` and the counter `L` answers a state. -/
inductive SAns (m : Nat) where
  | halts
  | never
  /-- The head comes back in state `r`; the margin then has the entry `a`
      with the counter `L`. -/
  | returns (r : Fin m) (a : Nat) (L : Nat)

section Table

variable [NeZero n]

/-- The only counter with which a word can be a word of the entry. -/
def Entry.guess (e : Entry n) (w : List (Fin n)) : Nat :=
  if e.rep.isEmpty then 0
  else ((strip w).length - e.pre.length - e.post.length) / e.rep.length

/-- The counter with which a word is a word of the entry, if there is one. -/
def Entry.find (e : Entry n) (w : List (Fin n)) : Option Nat :=
  if (e.valid (e.guess w) && eqPad (e.word (e.guess w)) w) = true then some (e.guess w)
  else none

theorem Entry.find_spec {e : Entry n} {w : List (Fin n)} {L : Nat} (h : e.find w = some L) :
    e.valid L = true ∧ eqPad (e.word L) w = true := by
  unfold Entry.find at h
  by_cases hc : (e.valid (e.guess w) && eqPad (e.word (e.guess w)) w) = true
  · rw [if_pos hc] at h
    injection h with h
    rw [← h]
    exact Bool.and_eq_true_iff.1 hc
  · rw [if_neg hc] at h
    exact nomatch h

/-- The first entry of the table a word is a word of, with the counter. -/
def locate : Table m n → List (Fin n) → Option (Nat × Nat)
  | [], _ => none
  | e :: T, w =>
    match e.1.find w with
    | some L => some (0, L)
    | none =>
      match locate T w with
      | some x => some (x.1 + 1, x.2)
      | none => none

theorem locate_spec : ∀ (T : Table m n) (w : List (Fin n)) (a L : Nat),
    locate T w = some (a, L) →
      a < T.length ∧ (entryAt T a).valid L = true ∧ eqPad ((entryAt T a).word L) w = true
  | [], _, _, _, h => nomatch h
  | e :: T, w, a, L, h => by
    cases hf : e.1.find w with
    | some L0 =>
      have h' : some (0, L0) = some (a, L) := by
        have : locate (e :: T) w = some (0, L0) := by simp only [locate, hf]
        rw [this] at h
        exact h
      injection h' with h'
      injection h' with e1 e2
      subst e1
      subst e2
      exact ⟨Nat.succ_pos _, Entry.find_spec hf⟩
    | none =>
      cases hl : locate T w with
      | none =>
        have : locate (e :: T) w = none := by simp only [locate, hf, hl]
        rw [this] at h
        exact nomatch h
      | some x =>
        have : locate (e :: T) w = some (x.1 + 1, x.2) := by simp only [locate, hf, hl]
        rw [this] at h
        injection h with h
        injection h with e1 e2
        subst e1
        subst e2
        obtain ⟨h1, h2, h3⟩ := locate_spec T w x.1 x.2 hl
        exact ⟨Nat.succ_lt_succ h1, h2, h3⟩

/-- The cells from `P` outward hold the word of the entry `a` with the
    counter `L`. -/
def SHolds (T : Table m n) (a L : Nat) (f : Int → Fin n) (P : Int) : Prop :=
  a < T.length ∧ (entryAt T a).valid L = true ∧ Hold f P ((entryAt T a).word L)

theorem SHolds.ext {T : Table m n} {a L : Nat} {f g : Int → Fin n} {P : Int}
    (h : ∀ x, P ≤ x → f x = g x) (hH : SHolds T a L f P) : SHolds T a L g P :=
  ⟨hH.1, hH.2.1, fun i => by
    rw [← h _ (by omega)]
    exact hH.2.2 i⟩

/-- What an answer says of the run from a configuration that has just stepped
    onto the margin. -/
def Says (M : TM m n) (T : Table m n) (c : PConf m n) : SAns m → Prop
  | .halts => ∃ j, halting M (iter M j c)
  | .never => ∀ j, ¬ halting M (iter M j c)
  | .returns r a L => ∃ j, (∀ i, i ≤ j → ¬ halting M (iter M i c)) ∧
      (iter M (j + 1) c).q = r ∧ (iter M (j + 1) c).p = c.p - 1 ∧
      SHolds T a L (iter M (j + 1) c).f c.p ∧ ∀ x, x < c.p → (iter M (j + 1) c).f x = c.f x

/-! ### A visit followed directly -/

/-- The answer by following the visit of the word `w`: with a hint, never;
    without, what `K` steps of the visit give. -/
def direct (M : TM m n) (K : Nat) (T : Table m n) (h : Hint) (q : Fin m) (w : List (Fin n)) :
    SAns m :=
  match h with
  | some _ => .never
  | none =>
    match vrun M K q (start w) with
    | .halt => .halts
    | .back r w' =>
      match locate T w' with
      | some x => .returns r x.1 x.2
      | none => .halts
    | .more _ _ => .never

/-- The check of that answer: the certificate of the hint, or a visit that
    ends within `K` steps, on a word of the table if it comes back. -/
def directB (M : TM m n) (K : Nat) (T : Table m n) (h : Hint) (q : Fin m) (w : List (Fin n)) :
    Bool :=
  match h with
  | some (a, b, k) => loopB M a b k q (start w)
  | none =>
    match vrun M K q (start w) with
    | .halt => true
    | .back _ w' => (locate T w').isSome
    | .more _ _ => false

theorem direct_sound {M : TM m n} {K : Nat} {T : Table m n} {h : Hint} {c : PConf m n}
    {w : List (Fin n)} (hB : directB M K T h c.q w = true) (hc : Hold c.f c.p w) :
    Says M T c (direct M K T h c.q w) := by
  have hrep := rep_start c w hc
  cases h with
  | some x =>
    obtain ⟨a, b, k⟩ := x
    show ∀ j, ¬ halting M (iter M j c)
    exact never_of_loopB hrep hB
  | none =>
    cases hv : vrun M K c.q (start w) with
    | halt =>
      have e : direct M K T none c.q w = .halts := by simp only [direct, hv]
      rw [e]
      obtain ⟨j, _, hj⟩ := run_halt K c c.q _ hrep hv
      exact ⟨j, hj⟩
    | more q' t' =>
      simp only [directB, hv] at hB
      exact Bool.noConfusion hB
    | back r w' =>
      simp only [directB, hv] at hB
      cases hl : locate T w' with
      | none =>
        rw [hl] at hB
        exact Bool.noConfusion hB
      | some x =>
        have e : direct M K T none c.q w = .returns r x.1 x.2 := by simp only [direct, hv, hl]
        rw [e]
        obtain ⟨h1, h2, h3⟩ := locate_spec T w' x.1 x.2 hl
        obtain ⟨j, _, g1, g2, g3, g4, g5⟩ := run_back K c c.q _ hrep r w' hv
        exact ⟨j, g1, g2, g3, ⟨h1, h2, hold_of_eqPad g4 h3⟩, g5⟩

/-! ### The rule of a block -/

/-- A stretch `loopB M a b k` of a visit that comes round, with the cell from
    which the run then holds the zipper that comes round. -/
def loopAt (M : TM m n) (a b k : Nat) (q : Fin m) (t : Tape n) : Option Nat :=
  match vrun M a q t with
  | .more q1 t1 =>
    match vrun M b q1 ⟨t1.left.take k, t1.head, t1.right⟩ with
    | .more q2 t2 =>
      if 0 < b ∧ q2 = q1 ∧ extB ⟨t1.left.take k, t1.head, t1.right⟩ t2 = true then
        some ((t1.left.length - (t1.left.take k).length) +
          (t2.left.length - (t1.left.take k).length))
      else none
    | .halt => none
    | .back _ _ => none
  | .halt => none
  | .back _ _ => none

theorem loopAt_spec {M : TM m n} {a b k I : Nat} {q : Fin m} {t : Tape n}
    (h : loopAt M a b k q t = some I) :
    ∃ q1 t1 t2, vrun M a q t = .more q1 t1 ∧
      vrun M b q1 ⟨t1.left.take k, t1.head, t1.right⟩ = .more q1 t2 ∧ 0 < b ∧
      extB ⟨t1.left.take k, t1.head, t1.right⟩ t2 = true ∧
      I = (t1.left.length - (t1.left.take k).length) +
        (t2.left.length - (t1.left.take k).length) := by
  cases ha : vrun M a q t with
  | halt => simp only [loopAt, ha] at h; exact nomatch h
  | back r w => simp only [loopAt, ha] at h; exact nomatch h
  | more q1 t1 =>
    cases hb : vrun M b q1 ⟨t1.left.take k, t1.head, t1.right⟩ with
    | halt => simp only [loopAt, ha, hb] at h; exact nomatch h
    | back r w => simp only [loopAt, ha, hb] at h; exact nomatch h
    | more q2 t2 =>
      simp only [loopAt, ha, hb] at h
      split at h
      · rename_i hc
        injection h with h
        obtain ⟨h1, h2, h3⟩ := hc
        subst h2
        exact ⟨q2, t1, t2, rfl, hb, h1, h3, h.symm⟩
      · exact nomatch h

/-- How the row answers a counter above those followed directly. -/
def ruleAns (row : Row m) (L : Nat) : SAns m :=
  match row.fin with
  | .halts => .halts
  | .back r a c => .returns r a (c + (L - (row.small.length + 1)))
  | .beyond _ _ _ => .never
  | .before _ _ => .never

/-- The check of the end of a rule: the visit to the word `W` in the state
    `q`, with the cuts before its cells `g` and `g + p`. -/
def endB (M : TM m n) (K : Nat) (T : Table m n) (row : Row m) (q : Fin m) (W : List (Fin n))
    (g p : Nat) : Bool :=
  match row.fin with
  | .halts =>
    match vtr0 M g (g + p) K q (start W) with
    | (.halt, c1, c2) => decide (c1 = c2)
    | (.back _ _, _, _) => false
    | (.more _ _, _, _) => false
  | .back r a cc =>
    match vtr0 M g (g + p) K q (start W) with
    | (.back r' w', c1, c2) =>
      decide (c1 = c2) && decide (r' = r) && decide (g + p ≤ w'.length) && decide (1 ≤ cc) &&
        decide (a < T.length) && (entryAt T a).valid cc &&
        decide (w'.take g ++ pow ((w'.drop g).take p) (row.small.length + 1) ++
          (w'.drop g).take p ++ strip ((w'.drop g).drop p) = (entryAt T a).word cc) &&
        decide (w'.take g ++ pow ((w'.drop g).take p) (row.small.length + 1) ++
          (w'.drop g).take p ++ (w'.drop g).take p ++ strip ((w'.drop g).drop p) =
            (entryAt T a).word (cc + 1))
    | (.halt, _, _) => false
    | (.more _ _, _, _) => false
  | .beyond a0 b0 k =>
    match loopAt M a0 b0 k q (start W) with
    | some I =>
      decide (g + p ≤ I) &&
        match vtr0 M g (g + p) (b0 + a0) q (start W) with
        | (.more _ _, c1, c2) => decide (c1 = c2)
        | (.halt, _, _) => false
        | (.back _ _, _, _) => false
    | none => false
  | .before a0 b0 =>
    match vtr0 M g (g + p) a0 q (start W) with
    | (.more q1 t1, c1, c2) =>
      decide (c1 = c2) && decide (t1.left.length < g) && decide (0 < b0) &&
        match vtr0 M g (g + p) b0 q1 t1 with
        | (.more q2 t2, d1, _) =>
          decide (d1 = []) && decide (q2 = q1) && decide (t2.left = t1.left) &&
            decide (t2.head = t1.head) && eqPad t2.right t1.right
        | (.halt, _, _) => false
        | (.back _ _, _, _) => false
    | (.halt, _, _) => false
    | (.back _ _, _, _) => false

/-- **Lemma S1 for one rule.** With the check of its end, the rule is right
    for every counter: the visit to `a sᴸ⁺¹ b` ends as the row says. -/
theorem end_sound {M : TM m n} {K : Nat} {T : Table m n} {row : Row m} {c : PConf m n}
    {a s b : List (Fin n)} (ha : 0 < a.length) (hs : 0 < s.length)
    (hB : endB M K T row c.q (a ++ s ++ b) a.length s.length = true) (L : Nat)
    (hL : row.small.length < L) (hc : Hold c.f c.p (a ++ pow s (L + 1) ++ b)) :
    Says M T c (ruleAns row L) := by
  have hg : a.length ≠ a.length + s.length := by omega
  cases hfin : row.fin with
  | halts =>
    have e : ruleAns row L = .halts := by simp only [ruleAns, hfin]
    rw [e]
    simp only [endB, hfin] at hB
    cases hv : vtr0 M a.length (a.length + s.length) K c.q (start (a ++ s ++ b)) with
    | mk o cc =>
      obtain ⟨c1, c2⟩ := cc
      rw [hv] at hB
      cases o with
      | back r w => exact Bool.noConfusion hB
      | more q t => exact Bool.noConfusion hB
      | halt =>
        obtain ⟨hrun, hcs⟩ := vtr0_spec hg hv (of_decide_eq_true hB)
        exact pump_halt ha hs c hrun hcs L hc
  | back r a' cc =>
    have e : ruleAns row L = .returns r a' (cc + (L - (row.small.length + 1))) := by
      simp only [ruleAns, hfin]
    rw [e]
    simp only [endB, hfin] at hB
    cases hv : vtr0 M a.length (a.length + s.length) K c.q (start (a ++ s ++ b)) with
    | mk o cs =>
      obtain ⟨c1, c2⟩ := cs
      rw [hv] at hB
      cases o with
      | halt => exact Bool.noConfusion hB
      | more q t => exact Bool.noConfusion hB
      | back r' w' =>
        have hB' : (decide (c1 = c2) && decide (r' = r) &&
            decide (a.length + s.length ≤ w'.length) && decide (1 ≤ cc) &&
            decide (a' < T.length) && (entryAt T a').valid cc &&
            decide (w'.take a.length ++
              pow ((w'.drop a.length).take s.length) (row.small.length + 1) ++
              (w'.drop a.length).take s.length ++ strip ((w'.drop a.length).drop s.length) =
                (entryAt T a').word cc) &&
            decide (w'.take a.length ++
              pow ((w'.drop a.length).take s.length) (row.small.length + 1) ++
              (w'.drop a.length).take s.length ++ (w'.drop a.length).take s.length ++
              strip ((w'.drop a.length).drop s.length) = (entryAt T a').word (cc + 1))) = true :=
          hB
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
          Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hB'
        obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hB'
        obtain ⟨hrun, hcs⟩ := vtr0_spec hg hv (of_decide_eq_true h1)
        rw [of_decide_eq_true h2] at hrun
        obtain ⟨t, g1, g2, g3, g4, g5⟩ := pump_back ha hs c hrun hcs (of_decide_eq_true h3) L hc
        refine ⟨t, g1, g2, g3, ⟨of_decide_eq_true h5,
          valid_add h6 (of_decide_eq_true h4) _, ?_⟩, g5⟩
        have hw := pump_words (of_decide_eq_true h7) (of_decide_eq_true h8)
          (L - (row.small.length + 1))
        have hsplit : w'.take a.length ++ pow ((w'.drop a.length).take s.length) (L + 1) ++
            strip ((w'.drop a.length).drop s.length) =
            (entryAt T a').word (cc + (L - (row.small.length + 1))) := by
          have e1 : L + 1 = (row.small.length + 1) + (L - (row.small.length + 1) + 1) := by omega
          rw [e1, pow_add, ← List.append_assoc]
          exact hw
        rw [← hsplit]
        exact hold_strip g4
  | beyond a0 b0 k =>
    have e : ruleAns row L = .never := by simp only [ruleAns, hfin]
    rw [e]
    simp only [endB, hfin] at hB
    cases hl : loopAt M a0 b0 k c.q (start (a ++ s ++ b)) with
    | none =>
      rw [hl] at hB
      exact Bool.noConfusion hB
    | some I =>
      rw [hl] at hB
      cases hv : vtr0 M a.length (a.length + s.length) (b0 + a0) c.q (start (a ++ s ++ b)) with
      | mk o cs =>
        obtain ⟨c1, c2⟩ := cs
        rw [hv] at hB
        have hB' : (decide (a.length + s.length ≤ I) &&
            match (o, c1, c2) with
            | (.more _ _, c1, c2) => decide (c1 = c2)
            | (.halt, _, _) => false
            | (.back _ _, _, _) => false) = true := hB
        rw [Bool.and_eq_true] at hB'
        obtain ⟨hI, hB2⟩ := hB'
        cases o with
        | halt => exact Bool.noConfusion hB2
        | back r w => exact Bool.noConfusion hB2
        | more q3 t3 =>
          obtain ⟨hrun, hcs⟩ := vtr0_spec hg hv (of_decide_eq_true hB2)
          obtain ⟨q1, t1, t2, k1, k2, k3, k4, k5⟩ := loopAt_spec hl
          have hrep0 := rep_base c (a ++ s ++ b)
          obtain ⟨_, hrep1⟩ := run_more a0 _ _ _ hrep0 q1 t1 k1
          obtain ⟨_, hrep2⟩ := run_more b0 _ _ _ (rep_trunc hrep1 k) q1 t2 k2
          have hrep3 := rep_ext hrep2 k4
          rw [← iter_add] at hrep3
          have eP : c.p + ((t1.left.length - (t1.left.take k).length : Nat) : Int) +
              ((t2.left.length - (t1.left.take k).length : Nat) : Int) = c.p + (I : Int) := by
            rw [k5]
            omega
          have hrep4 : Rep (c.p + (I : Int)) (iter M (b0 + a0) (base c (a ++ s ++ b))) q1
              ⟨t1.left.take k, t1.head, t1.right⟩ := eP ▸ hrep3
          exact pump_beyond ha hs c hrun hcs hrep4 (of_decide_eq_true hI) k3 k2 k4 L hc
  | before a0 b0 =>
    have e : ruleAns row L = .never := by simp only [ruleAns, hfin]
    rw [e]
    simp only [endB, hfin] at hB
    cases hv : vtr0 M a.length (a.length + s.length) a0 c.q (start (a ++ s ++ b)) with
    | mk o cs =>
      obtain ⟨c1, c2⟩ := cs
      rw [hv] at hB
      cases o with
      | halt => exact Bool.noConfusion hB
      | back r w => exact Bool.noConfusion hB
      | more q1 t1 =>
        cases hv2 : vtr0 M a.length (a.length + s.length) b0 q1 t1 with
        | mk o2 ds =>
          obtain ⟨d1, d2⟩ := ds
          have hB' : (decide (c1 = c2) && decide (t1.left.length < a.length) && decide (0 < b0) &&
              match vtr0 M a.length (a.length + s.length) b0 q1 t1 with
              | (.more q2 t2, d1, _) =>
                decide (d1 = []) && decide (q2 = q1) && decide (t2.left = t1.left) &&
                  decide (t2.head = t1.head) && eqPad t2.right t1.right
              | (.halt, _, _) => false
              | (.back _ _, _, _) => false) = true := hB
          rw [hv2, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hB'
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, hB2⟩ := hB'
          cases o2 with
          | halt => exact Bool.noConfusion hB2
          | back r w => exact Bool.noConfusion hB2
          | more q2 t2 =>
            have hB3 : (decide (d1 = []) && decide (q2 = q1) && decide (t2.left = t1.left) &&
                decide (t2.head = t1.head) && eqPad t2.right t1.right) = true := hB2
            rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hB3
            obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := hB3
            obtain ⟨hrun, hcs⟩ := vtr0_spec hg hv (of_decide_eq_true h1)
            have hq2 : q2 = q1 := of_decide_eq_true k2
            subst hq2
            unfold vtr0 at hv2
            rw [vtr_eq hg b0 q2 t1 _ [] [] rfl] at hv2
            injection hv2 with e1 e2
            injection e2 with e2 _
            rw [List.append_nil, of_decide_eq_true k1] at e2
            have hcs0 : vcs M a.length b0 q2 t1 = [] := List.reverse_eq_nil_iff.1 e2
            exact pump_before hs c hrun hcs (of_decide_eq_true h3) e1 (of_decide_eq_true k3)
              (of_decide_eq_true k4) k5 (of_decide_eq_true h2) hcs0 L hc

/-- The check of the rule of the block `e` for the state `q`: the stretch
    after `row.cut` cells of the word with the counter `0` is a period of the
    block, and the visit to that word ends as the row says. -/
def ruleB (M : TM m n) (K : Nat) (T : Table m n) (e : Entry n) (row : Row m) (q : Fin m) :
    Bool :=
  decide (1 ≤ row.cut) && decide (row.cut + e.rep.length ≤ (e.word 0).length) &&
    decide ((e.word 0).take row.cut ++ ((e.word 0).drop row.cut).take e.rep.length ++
      ((e.word 0).drop row.cut).take e.rep.length ++
      ((e.word 0).drop row.cut).drop e.rep.length = e.word 1) &&
    endB M K T row q (e.word 0) row.cut e.rep.length

theorem rule_sound {M : TM m n} {K : Nat} {T : Table m n} {e : Entry n} {row : Row m}
    {c : PConf m n} (hB : ruleB M K T e row c.q = true) (hne : e.rep.isEmpty = false) (L : Nat)
    (hL : row.small.length < L) (hc : Hold c.f c.p (e.word L)) : Says M T c (ruleAns row L) := by
  unfold ruleB at hB
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hB
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hB
  have h1 := of_decide_eq_true h1
  have h2 := of_decide_eq_true h2
  have h3 := of_decide_eq_true h3
  have hp : 0 < e.rep.length := by
    cases hr : e.rep with
    | nil => rw [hr] at hne; exact Bool.noConfusion hne
    | cons x xs => exact Nat.succ_pos _
  have hW : (e.word 0).take row.cut ++ ((e.word 0).drop row.cut).take e.rep.length ++
      ((e.word 0).drop row.cut).drop e.rep.length = e.word 0 := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hla : ((e.word 0).take row.cut).length = row.cut := by
    rw [List.length_take]
    omega
  have hls : (((e.word 0).drop row.cut).take e.rep.length).length = e.rep.length := by
    rw [List.length_take, List.length_drop]
    omega
  have hword := pump_words (c := 0) (u := e.pre) (r := e.rep) (v := e.post) hW h3 L
  rw [Nat.zero_add] at hword
  refine end_sound (K := K) (a := (e.word 0).take row.cut)
    (s := ((e.word 0).drop row.cut).take e.rep.length)
    (b := ((e.word 0).drop row.cut).drop e.rep.length) (by omega) (by omega) ?_ L hL
    (by rw [hword]; exact hc)
  rw [hW, hla, hls]
  exact h4

/-! ### The answers of a table and its check -/

/-- How the margin with the entry `a` and the counter `L` answers the state
    `q`: by following the visit for the counters the row follows, and by the
    rule above them. -/
def sans (M : TM m n) (K : Nat) (T : Table m n) (a L : Nat) (q : Fin m) : SAns m :=
  if a < T.length then
    if (entryAt T a).rep.isEmpty then
      if L = 0 then direct M K T ((rowAt T a q).small.getD 0 none) q ((entryAt T a).word 0)
      else .halts
    else if L ≤ (rowAt T a q).small.length then
      direct M K T ((rowAt T a q).small.getD (L - 1) none) q ((entryAt T a).word L)
    else ruleAns (rowAt T a q) L
  else .halts

/-- The check of a row. -/
def rowB (M : TM m n) (K : Nat) (T : Table m n) (e : Entry n) (row : Row m) (q : Fin m) : Bool :=
  if e.rep.isEmpty then directB M K T (row.small.getD 0 none) q (e.word 0)
  else
    ((List.range row.small.length).all fun i =>
      directB M K T (row.small.getD i none) q (e.word (i + 1))) && ruleB M K T e row q

/-- The first entry is the empty word. -/
def headB (T : Table m n) : Bool :=
  match T with
  | [] => false
  | e :: _ => e.1.pre.isEmpty && e.1.rep.isEmpty && e.1.post.isEmpty

/-- **The check of the table of a side**: the empty word comes first, and the
    row of every entry for every entering state passes. -/
def checkB (M : TM m n) (K : Nat) (T : Table m n) : Bool :=
  headB T && T.all fun x => (List.finRange m).all fun q =>
    !entryB M q || rowB M K T x.1 (x.2.getD q.val ⟨[], 0, .halts⟩) q

/-- **Lemma S1.** The answers of a table that passes are right. -/
theorem sans_sound {M : TM m n} {K : Nat} {T : Table m n} (hT : checkB M K T = true)
    (a L : Nat) (c : PConf m n) (hH : SHolds T a L c.f c.p) (hq : entryB M c.q = true) :
    Says M T c (sans M K T a L c.q) := by
  obtain ⟨ha, hval, hhold⟩ := hH
  have hrow : rowB M K T (entryAt T a) (rowAt T a c.q) c.q = true := by
    unfold checkB at hT
    rw [Bool.and_eq_true] at hT
    have h3 := List.all_eq_true.1 hT.2 _ (getD_mem T a (⟨[], [], []⟩, []) ha)
    have h4 := List.all_eq_true.1 h3 c.q (List.mem_finRange c.q)
    rw [Bool.or_eq_true] at h4
    rcases h4 with h4 | h4
    · rw [hq] at h4
      exact Bool.noConfusion h4
    · exact h4
  unfold sans
  rw [if_pos ha]
  unfold rowB at hrow
  unfold Entry.valid at hval
  cases he : (entryAt T a).rep.isEmpty with
  | true =>
    rw [he, if_pos rfl] at hrow hval
    have hL0 : L = 0 := of_decide_eq_true hval
    rw [if_pos rfl, if_pos hL0]
    rw [hL0] at hhold
    exact direct_sound hrow hhold
  | false =>
    rw [he, if_neg (by decide)] at hrow hval
    have hL1 : 1 ≤ L := of_decide_eq_true hval
    rw [Bool.and_eq_true] at hrow
    rw [if_neg (by decide)]
    by_cases hs : L ≤ (rowAt T a c.q).small.length
    · rw [if_pos hs]
      have h5 := List.all_eq_true.1 hrow.1 (L - 1) (List.mem_range.2 (by omega))
      have e1 : L - 1 + 1 = L := by omega
      rw [e1] at h5
      exact direct_sound h5 hhold
    · rw [if_neg hs]
      exact rule_sound hrow.2 he L (by omega) hhold

end Table

/-! ## The system: a finite control with the counter of the open margin

The left side is known through finitely many states (`Typed.Side`), the right
side through a table that passes. A state of the system is a state of
`Typed`'s system, whose state of the right margin is an entry of the table,
with the counter of that entry. -/

section System

variable [NeZero n]

/-- What a step of the system gives. -/
inductive SRes (m n : Nat) where
  | halted
  | never
  | next (σ : AState m n) (L : Nat)

/-- One step of the system: an instruction on the cells given, and with it,
    if the head leaves them, the answer of that margin. -/
def sstepR (M : TM m n) (ansL : Nat → Fin m → Ans m) (ansR : Nat → Nat → Fin m → SAns m)
    (σ : AState m n) (L : Nat) : SRes m n :=
  match M.trans σ.q σ.t.head with
  | .halt => .halted
  | .step w d q' =>
    match d with
    | .R =>
      match σ.t.right with
      | x :: xs => .next ⟨q', ⟨w :: σ.t.left, x, xs⟩, σ.aL, σ.aR⟩ L
      | [] =>
        match ansR σ.aR L q' with
        | .halts => .halted
        | .never => .never
        | .returns r a' L' => .next ⟨r, ⟨σ.t.left, w, []⟩, σ.aL, a'⟩ L'
    | .L =>
      match σ.t.left with
      | x :: xs => .next ⟨q', ⟨xs, x, w :: σ.t.right⟩, σ.aL, σ.aR⟩ L
      | [] =>
        match ansL σ.aL q' with
        | .halts => .halted
        | .never => .never
        | .returns r a' => .next ⟨r, ⟨[], w, σ.t.right⟩, a', σ.aR⟩ L

omit [NeZero n] in
theorem sstepR_halt {M : TM m n} {ansL : Nat → Fin m → Ans m}
    {ansR : Nat → Nat → Fin m → SAns m} {σ : AState m n} {L : Nat}
    (h : M.trans σ.q σ.t.head = .halt) : sstepR M ansL ansR σ L = .halted := by
  simp only [sstepR, h]

omit [NeZero n] in
theorem sstepR_R_cons {M : TM m n} {ansL : Nat → Fin m → Ans m}
    {ansR : Nat → Nat → Fin m → SAns m} {σ : AState m n} {L : Nat}
    {w x : Fin n} {xs : List (Fin n)} {q' : Fin m} (h : M.trans σ.q σ.t.head = .step w .R q')
    (hr : σ.t.right = x :: xs) :
    sstepR M ansL ansR σ L = .next ⟨q', ⟨w :: σ.t.left, x, xs⟩, σ.aL, σ.aR⟩ L := by
  simp only [sstepR, h, hr]

omit [NeZero n] in
theorem sstepR_R_nil {M : TM m n} {ansL : Nat → Fin m → Ans m}
    {ansR : Nat → Nat → Fin m → SAns m} {σ : AState m n} {L : Nat}
    {w : Fin n} {q' : Fin m} (h : M.trans σ.q σ.t.head = .step w .R q') (hr : σ.t.right = []) :
    sstepR M ansL ansR σ L =
      match ansR σ.aR L q' with
      | .halts => .halted
      | .never => .never
      | .returns r a' L' => .next ⟨r, ⟨σ.t.left, w, []⟩, σ.aL, a'⟩ L' := by
  simp only [sstepR, h, hr]

omit [NeZero n] in
theorem sstepR_L_cons {M : TM m n} {ansL : Nat → Fin m → Ans m}
    {ansR : Nat → Nat → Fin m → SAns m} {σ : AState m n} {L : Nat}
    {w x : Fin n} {xs : List (Fin n)} {q' : Fin m} (h : M.trans σ.q σ.t.head = .step w .L q')
    (hl : σ.t.left = x :: xs) :
    sstepR M ansL ansR σ L = .next ⟨q', ⟨xs, x, w :: σ.t.right⟩, σ.aL, σ.aR⟩ L := by
  simp only [sstepR, h, hl]

omit [NeZero n] in
theorem sstepR_L_nil {M : TM m n} {ansL : Nat → Fin m → Ans m}
    {ansR : Nat → Nat → Fin m → SAns m} {σ : AState m n} {L : Nat}
    {w : Fin n} {q' : Fin m} (h : M.trans σ.q σ.t.head = .step w .L q') (hl : σ.t.left = []) :
    sstepR M ansL ansR σ L =
      match ansL σ.aL q' with
      | .halts => .halted
      | .never => .never
      | .returns r a' => .next ⟨r, ⟨[], w, σ.t.right⟩, a', σ.aR⟩ L := by
  simp only [sstepR, h, hl]

/-- The configuration `c` is in the state `σ` of the system with the counter
    `L`: the head is on the cells given, they hold the zipper, the left margin
    is in its state, and the right margin holds the word of its entry with
    the counter `L`. -/
structure SRel {M : TM m n} (SL : Side M.reflect) (T : Table m n) (σ : AState m n) (L : Nat)
    (c : PConf m n) : Prop where
  q : c.q = σ.q
  head : c.f c.p = σ.t.head
  left : ∀ i : Nat, i < σ.t.left.length → c.f (c.p - 1 - i) = σ.t.left.getD i (blank n)
  right : ∀ i : Nat, i < σ.t.right.length → c.f (c.p + 1 + i) = σ.t.right.getD i (blank n)
  hR : SHolds T σ.aR L c.f (c.p + 1 + σ.t.right.length)
  hL : SL.Holds σ.aL (fun x => c.f (-x)) (-(c.p - 1 - σ.t.left.length))

/-- What one step of the system says of the run. The proof is that of
    `Typed.rel_step`, with Lemma S1 for the right margin. -/
theorem srel_step {M : TM m n} (SL : Side M.reflect) {K : Nat} {T : Table m n}
    (hT : checkB M K T = true) {σ : AState m n} {L : Nat} {c : PConf m n}
    (h : SRel SL T σ L c) :
    match sstepR M SL.ans (sans M K T) σ L with
    | .halted => ∃ j, halting M (iter M j c)
    | .never => ∀ j, ¬ halting M (iter M j c)
    | .next σ' L' => ∃ j, (∀ i, i ≤ j → ¬ halting M (iter M i c)) ∧
        SRel SL T σ' L' (iter M (j + 1) c) := by
  cases hM : M.trans σ.q σ.t.head with
  | halt =>
    rw [sstepR_halt hM]
    refine ⟨0, ?_⟩
    show M.trans c.q (c.f c.p) = .halt
    rw [h.q, h.head]
    exact hM
  | step w d q' =>
    have hM' : M.trans c.q (c.f c.p) = .step w d q' := by rw [h.q, h.head]; exact hM
    have hnh : ¬ halting M c := fun hh => by
      have : M.trans c.q (c.f c.p) = .halt := hh
      rw [hM'] at this
      exact nomatch this
    have hpn : (next M c).p = c.p + d.delta := next_p_of_step hM'
    have hself : (next M c).f c.p = w := next_f_self_of_step hM'
    have hqn : (next M c).q = q' := next_q_of_step hM'
    have hne : ∀ x, x ≠ c.p → (next M c).f x = c.f x := fun x hx => next_f_of_ne M c hx
    have hR1 : SHolds T σ.aR L (next M c).f (c.p + 1 + σ.t.right.length) :=
      SHolds.ext (fun x hx => (hne x (by omega)).symm) h.hR
    have hL1 : SL.Holds σ.aL (fun x => (next M c).f (-x)) (-(c.p - 1 - σ.t.left.length)) :=
      SL.ext _ _ _ _ (fun x hx => (hne (-x) (by omega)).symm) h.hL
    have h0 : ∀ i, i ≤ 0 → ¬ halting M (iter M i c) := fun i hi => by
      have e : i = 0 := by omega
      rw [e]
      exact hnh
    have hleft := h.left
    have hright := h.right
    cases d with
    | R =>
      have hd : Dir.R.delta = 1 := rfl
      cases hr : σ.t.right with
      | cons x xs =>
        rw [sstepR_R_cons hM hr]
        rw [hr] at hright hR1
        rw [List.length_cons] at hright hR1
        refine ⟨0, h0, hqn, ?_, ?_, ?_, ?_, ?_⟩
        · show (next M c).f (next M c).p = x
          have e : (next M c).p = c.p + 1 + ((0 : Nat) : Int) := by omega
          rw [e, hne _ (by omega), hright 0 (by omega), List.getD_cons_zero]
        · intro i hi
          show (next M c).f ((next M c).p - 1 - i) = (w :: σ.t.left).getD i (blank n)
          cases i with
          | zero =>
            have e : (next M c).p - 1 - ((0 : Nat) : Int) = c.p := by omega
            rw [e, hself, List.getD_cons_zero]
          | succ i =>
            have hi' : i + 1 < σ.t.left.length + 1 := hi
            have e : (next M c).p - 1 - ((i + 1 : Nat) : Int) = c.p - 1 - (i : Int) := by omega
            rw [e, hne _ (by omega), List.getD_cons_succ]
            exact hleft i (by omega)
        · intro i hi
          have hi' : i < xs.length := hi
          show (next M c).f ((next M c).p + 1 + i) = xs.getD i (blank n)
          have e : (next M c).p + 1 + (i : Int) = c.p + 1 + ((i + 1 : Nat) : Int) := by omega
          rw [e, hne _ (by omega), hright (i + 1) (by omega), List.getD_cons_succ]
        · show SHolds T σ.aR L (next M c).f ((next M c).p + 1 + (xs.length : Nat))
          have e : (next M c).p + 1 + (xs.length : Int) = c.p + 1 + ((xs.length + 1 : Nat) : Int) := by
            omega
          rw [e]
          exact hR1
        · show SL.Holds σ.aL (fun x => (next M c).f (-x))
            (-((next M c).p - 1 - ((σ.t.left.length + 1 : Nat) : Int)))
          have e : (next M c).p - 1 - ((σ.t.left.length + 1 : Nat) : Int) =
              c.p - 1 - (σ.t.left.length : Int) := by omega
          rw [e]
          exact hL1
      | nil =>
        rw [sstepR_R_nil hM hr]
        rw [hr] at hR1
        have hH : SHolds T σ.aR L (next M c).f (next M c).p := by
          have e : (next M c).p = c.p + 1 + ((([] : List (Fin n)).length : Nat) : Int) := by
            show (next M c).p = c.p + 1 + ((0 : Nat) : Int)
            omega
          rw [e]
          exact hR1
        have hent : entryB M (next M c).q = true := by
          rw [hqn]
          exact entry_of_step hM'
        have hs := sans_sound hT σ.aR L (next M c) hH hent
        rw [hqn] at hs
        cases ha : sans M K T σ.aR L q' with
        | halts =>
          rw [ha] at hs
          obtain ⟨j, hj⟩ := hs
          exact ⟨j + 1, by rw [iter_succ']; exact hj⟩
        | never =>
          rw [ha] at hs
          intro j
          cases j with
          | zero => exact hnh
          | succ j =>
            rw [iter_succ']
            exact hs j
        | returns r a' L' =>
          rw [ha] at hs
          obtain ⟨j, h1, h2, h3, h4, h5⟩ := hs
          refine ⟨j + 1, ?_, ?_⟩
          · intro i hi
            cases i with
            | zero => exact hnh
            | succ i =>
              rw [iter_succ']
              exact h1 i (by omega)
          · rw [iter_succ']
            refine ⟨h2, ?_, ?_, ?_, ?_, ?_⟩
            · show (iter M (j + 1) (next M c)).f (iter M (j + 1) (next M c)).p = w
              rw [h3, h5 _ (by omega)]
              have e : (next M c).p - 1 = c.p := by omega
              rw [e]
              exact hself
            · intro i hi
              show (iter M (j + 1) (next M c)).f ((iter M (j + 1) (next M c)).p - 1 - i) =
                σ.t.left.getD i (blank n)
              rw [h3, h5 _ (by omega), hne _ (by omega)]
              have e : (next M c).p - 1 - 1 - (i : Int) = c.p - 1 - i := by omega
              rw [e]
              exact hleft i hi
            · intro i hi
              exact absurd hi (Nat.not_lt_zero i)
            · show SHolds T a' L' (iter M (j + 1) (next M c)).f
                ((iter M (j + 1) (next M c)).p + 1 + ((0 : Nat) : Int))
              have e : (iter M (j + 1) (next M c)).p + 1 + ((0 : Nat) : Int) = (next M c).p := by
                omega
              rw [e]
              exact h4
            · show SL.Holds σ.aL (fun x => (iter M (j + 1) (next M c)).f (-x))
                (-((iter M (j + 1) (next M c)).p - 1 - (σ.t.left.length : Int)))
              have e : (iter M (j + 1) (next M c)).p - 1 - (σ.t.left.length : Int) =
                  c.p - 1 - (σ.t.left.length : Int) := by omega
              rw [e]
              exact SL.ext _ _ _ _ (fun x hx => (h5 (-x) (by omega)).symm) hL1
    | L =>
      have hd : Dir.L.delta = -1 := rfl
      cases hl : σ.t.left with
      | cons x xs =>
        rw [sstepR_L_cons hM hl]
        rw [hl] at hleft hL1
        rw [List.length_cons] at hleft hL1
        refine ⟨0, h0, hqn, ?_, ?_, ?_, ?_, ?_⟩
        · show (next M c).f (next M c).p = x
          have e : (next M c).p = c.p - 1 - ((0 : Nat) : Int) := by omega
          rw [e, hne _ (by omega), hleft 0 (by omega), List.getD_cons_zero]
        · intro i hi
          have hi' : i < xs.length := hi
          show (next M c).f ((next M c).p - 1 - i) = xs.getD i (blank n)
          have e : (next M c).p - 1 - (i : Int) = c.p - 1 - ((i + 1 : Nat) : Int) := by omega
          rw [e, hne _ (by omega), hleft (i + 1) (by omega), List.getD_cons_succ]
        · intro i hi
          show (next M c).f ((next M c).p + 1 + i) = (w :: σ.t.right).getD i (blank n)
          cases i with
          | zero =>
            have e : (next M c).p + 1 + ((0 : Nat) : Int) = c.p := by omega
            rw [e, hself, List.getD_cons_zero]
          | succ i =>
            have hi' : i + 1 < σ.t.right.length + 1 := hi
            have e : (next M c).p + 1 + ((i + 1 : Nat) : Int) = c.p + 1 + (i : Int) := by omega
            rw [e, hne _ (by omega), List.getD_cons_succ]
            exact hright i (by omega)
        · show SHolds T σ.aR L (next M c).f
            ((next M c).p + 1 + ((σ.t.right.length + 1 : Nat) : Int))
          have e : (next M c).p + 1 + ((σ.t.right.length + 1 : Nat) : Int) =
              c.p + 1 + (σ.t.right.length : Int) := by omega
          rw [e]
          exact hR1
        · show SL.Holds σ.aL (fun x => (next M c).f (-x))
            (-((next M c).p - 1 - (xs.length : Int)))
          have e : (next M c).p - 1 - (xs.length : Int) =
              c.p - 1 - ((xs.length + 1 : Nat) : Int) := by omega
          rw [e]
          exact hL1
      | nil =>
        rw [sstepR_L_nil hM hl]
        rw [hl] at hL1
        have hH : SL.Holds σ.aL (fun x => (next M c).f (-x)) (-(next M c).p) := by
          have e : -(next M c).p = -(c.p - 1 - ((([] : List (Fin n)).length : Nat) : Int)) := by
            show -(next M c).p = -(c.p - 1 - ((0 : Nat) : Int))
            omega
          rw [e]
          exact hL1
        have hM2 : M.reflect.trans c.q (c.f c.p) = .step w .R q' := by
          show (match M.trans c.q (c.f c.p) with
            | .halt => Action.halt
            | .step w d q' => Action.step w d.flip q') = _
          rw [hM']
          rfl
        have hent : entryB M.reflect (next M c).q = true := by
          rw [hqn]
          exact entry_of_step hM2
        have hs := SL.sound_left σ.aL (next M c) hH hent
        rw [hqn] at hs
        cases ha : SL.ans σ.aL q' with
        | halts =>
          rw [ha] at hs
          obtain ⟨j, hj⟩ := hs
          exact ⟨j + 1, by rw [iter_succ']; exact hj⟩
        | never =>
          rw [ha] at hs
          intro j
          cases j with
          | zero => exact hnh
          | succ j =>
            rw [iter_succ']
            exact hs j
        | returns r a' =>
          rw [ha] at hs
          obtain ⟨j, h1, h2, h3, h4, h5⟩ := hs
          refine ⟨j + 1, ?_, ?_⟩
          · intro i hi
            cases i with
            | zero => exact hnh
            | succ i =>
              rw [iter_succ']
              exact h1 i (by omega)
          · rw [iter_succ']
            refine ⟨h2, ?_, ?_, ?_, ?_, ?_⟩
            · show (iter M (j + 1) (next M c)).f (iter M (j + 1) (next M c)).p = w
              rw [h3, h5 _ (by omega)]
              have e : (next M c).p + 1 = c.p := by omega
              rw [e]
              exact hself
            · intro i hi
              exact absurd hi (Nat.not_lt_zero i)
            · intro i hi
              show (iter M (j + 1) (next M c)).f ((iter M (j + 1) (next M c)).p + 1 + i) =
                σ.t.right.getD i (blank n)
              rw [h3, h5 _ (by omega), hne _ (by omega)]
              have e : (next M c).p + 1 + 1 + (i : Int) = c.p + 1 + i := by omega
              rw [e]
              exact hright i hi
            · show SHolds T σ.aR L (iter M (j + 1) (next M c)).f
                ((iter M (j + 1) (next M c)).p + 1 + (σ.t.right.length : Int))
              have e : (iter M (j + 1) (next M c)).p + 1 + (σ.t.right.length : Int) =
                  c.p + 1 + (σ.t.right.length : Int) := by omega
              rw [e]
              exact SHolds.ext (fun x hx => (h5 x (by omega)).symm) hR1
            · show SL.Holds a' (fun x => (iter M (j + 1) (next M c)).f (-x))
                (-((iter M (j + 1) (next M c)).p - 1 - ((0 : Nat) : Int)))
              have e : -((iter M (j + 1) (next M c)).p - 1 - ((0 : Nat) : Int)) =
                  -(next M c).p := by omega
              rw [e]
              exact h4

/-- A step of the system as a step of a control with a counter: `none` once
    it has halted, and the same state again when the run never halts. -/
def sstep (M : TM m n) (ansL : Nat → Fin m → Ans m) (ansR : Nat → Nat → Fin m → SAns m)
    (x : AState m n × Nat) : Option (AState m n × Nat) :=
  match sstepR M ansL ansR x.1 x.2 with
  | .halted => none
  | .never => some x
  | .next σ L => some (σ, L)

omit [NeZero n] in
theorem sstep_eq (M : TM m n) (ansL : Nat → Fin m → Ans m) (ansR : Nat → Nat → Fin m → SAns m)
    (σ : AState m n) (L : Nat) :
    sstep M ansL ansR (σ, L) =
      match sstepR M ansL ansR σ L with
      | .halted => none
      | .never => some (σ, L)
      | .next σ' L' => some (σ', L') :=
  rfl

/-- What the system says of the run after `k` steps: it has halted and so
    does the run; or the run, which has not halted before, is in its state,
    after at least `k` steps unless it never halts. -/
def SSem {M : TM m n} (SL : Side M.reflect) (T : Table m n) (c : PConf m n) (k : Nat) :
    Option (AState m n × Nat) → Prop
  | none => ∃ j, halting M (iter M j c)
  | some y => ∃ j, (∀ i, i < j → ¬ halting M (iter M i c)) ∧ SRel SL T y.1 y.2 (iter M j c) ∧
      (k ≤ j ∨ ∀ i, ¬ halting M (iter M i c))

/-- The system follows the run. -/
theorem srel_run {M : TM m n} (SL : Side M.reflect) {K : Nat} {T : Table m n}
    (hT : checkB M K T = true) (x0 : AState m n × Nat) (c : PConf m n)
    (h0 : SRel SL T x0.1 x0.2 c) :
    ∀ k, SSem SL T c k (Threshold.run (sstep M SL.ans (sans M K T)) k x0)
  | 0 => ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i), h0, Or.inl (Nat.le_refl 0)⟩
  | k + 1 => by
    have ih := srel_run SL hT x0 c h0 k
    show SSem SL T c (k + 1) ((Threshold.run (sstep M SL.ans (sans M K T)) k x0).bind
      (sstep M SL.ans (sans M K T)))
    cases hr : Threshold.run (sstep M SL.ans (sans M K T)) k x0 with
    | none =>
      rw [hr] at ih
      exact ih
    | some y =>
      rw [hr] at ih
      obtain ⟨j, h1, h2, h3⟩ := ih
      have hs := srel_step SL hT h2
      show SSem SL T c (k + 1) (sstep M SL.ans (sans M K T) y)
      unfold sstep
      cases hy : sstepR M SL.ans (sans M K T) y.1 y.2 with
      | halted =>
        rw [hy] at hs
        obtain ⟨j', hj'⟩ := hs
        exact ⟨j' + j, by rw [iter_add]; exact hj'⟩
      | never =>
        rw [hy] at hs
        have hnever : ∀ i, ¬ halting M (iter M i c) := by
          intro i
          by_cases hi : i < j
          · exact h1 i hi
          · have e : i = (i - j) + j := by omega
            rw [e, iter_add]
            exact hs _
        exact ⟨j, h1, h2, Or.inr hnever⟩
      | next σ' L' =>
        rw [hy] at hs
        obtain ⟨j', g1, g2⟩ := hs
        refine ⟨(j' + 1) + j, fun i hi => ?_, by rw [iter_add]; exact g2, ?_⟩
        · by_cases hi0 : i < j
          · exact h1 i hi0
          · have e : i = (i - j) + j := by omega
            rw [e, iter_add]
            exact g1 _ (by omega)
        · rcases h3 with h3 | h3
          · exact Or.inl (by omega)
          · exact Or.inr h3

/-- A blank margin holds the first entry of a table that passes. -/
theorem sholds_blank {M : TM m n} {K : Nat} {T : Table m n} (hT : checkB M K T = true)
    (f : Int → Fin n) (P : Int) (hf : ∀ x, P ≤ x → f x = blank n) : SHolds T 0 0 f P := by
  unfold checkB at hT
  rw [Bool.and_eq_true] at hT
  have hh := hT.1
  cases T with
  | nil => exact Bool.noConfusion hh
  | cons e T' =>
    have hh' : (e.1.pre.isEmpty && e.1.rep.isEmpty && e.1.post.isEmpty) = true := hh
    rw [Bool.and_eq_true, Bool.and_eq_true] at hh'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hh'
    refine ⟨Nat.succ_pos _, ?_, fun i => ?_⟩
    · show e.1.valid 0 = true
      unfold Entry.valid
      rw [h2, if_pos rfl]
      rfl
    · show f (P + i) = (e.1.word 0).getD i (blank n)
      have e0 : e.1.word 0 = [] := by
        unfold Entry.word
        rw [List.isEmpty_iff.1 h1, List.isEmpty_iff.1 h3]
        rfl
      rw [e0, hf _ (by omega)]
      rfl

theorem srel_init {M : TM m n} (SL : Side M.reflect) {K : Nat} {T : Table m n}
    (hT : checkB M K T = true) (q : Fin m) (t : Tape n) :
    SRel SL T (init q t) 0 (PConf.ofTape q 0 t) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · show t.cell 0 0 = t.head
    exact Tape.cell_self t 0
  · intro i hi
    show t.cell 0 (0 - 1 - i) = t.left.getD i (blank n)
    unfold Tape.cell
    rw [if_neg (by omega), if_pos (by omega)]
    have e : (0 - (0 - 1 - (i : Int)) - 1).toNat = i := by omega
    rw [e]
  · intro i hi
    show t.cell 0 (0 + 1 + i) = t.right.getD i (blank n)
    unfold Tape.cell
    rw [if_neg (by omega), if_neg (by omega)]
    have e : (0 + 1 + (i : Int) - 0 - 1).toNat = i := by omega
    rw [e]
  · exact sholds_blank hT _ _ fun x hx => t.cell_right 0 x (by
      have hx' : (0 : Int) + 1 + (t.right.length : Int) ≤ x := hx
      omega)
  · refine SL.blank _ _ fun x hx => ?_
    show t.cell 0 (-x) = blank n
    have hx' : -((0 : Int) - 1 - (t.left.length : Int)) ≤ x := hx
    exact t.cell_left 0 (-x) (by omega)

/-! ### The system is tame -/

omit [NeZero n] in
/-- A step either does not look at the counter, or asks the open margin. -/
theorem sstep_cases (M : TM m n) (ansL : Nat → Fin m → Ans m)
    (ansR : Nat → Nat → Fin m → SAns m) (σ : AState m n) :
    (∃ o : Option (AState m n),
      (∀ σ', o = some σ' →
        σ'.t.left.length + 1 + σ'.t.right.length = σ.t.left.length + 1 + σ.t.right.length) ∧
      ∀ L, sstep M ansL ansR (σ, L) = o.map fun σ' => (σ', L)) ∨
    ∃ (w : Fin n) (q' : Fin m), σ.t.right = [] ∧ ∀ L, sstep M ansL ansR (σ, L) =
      match ansR σ.aR L q' with
      | .halts => none
      | .never => some (σ, L)
      | .returns r a' L' => some (⟨r, ⟨σ.t.left, w, []⟩, σ.aL, a'⟩, L') := by
  cases hM : M.trans σ.q σ.t.head with
  | halt =>
    exact Or.inl ⟨none, (fun σ' h => nomatch h), fun L => by rw [sstep_eq, sstepR_halt hM]; rfl⟩
  | step w d q' =>
    cases d with
    | R =>
      cases hr : σ.t.right with
      | cons x xs =>
        refine Or.inl ⟨some ⟨q', ⟨w :: σ.t.left, x, xs⟩, σ.aL, σ.aR⟩, fun σ' h => ?_, fun L => by
          rw [sstep_eq, sstepR_R_cons hM hr]; rfl⟩
        injection h with h
        rw [← h]
        show (σ.t.left.length + 1) + 1 + xs.length = σ.t.left.length + 1 + (xs.length + 1)
        omega
      | nil =>
        refine Or.inr ⟨w, q', rfl, fun L => ?_⟩
        rw [sstep_eq, sstepR_R_nil hM hr]
        cases ansR σ.aR L q' <;> rfl
    | L =>
      cases hl : σ.t.left with
      | cons x xs =>
        refine Or.inl ⟨some ⟨q', ⟨xs, x, w :: σ.t.right⟩, σ.aL, σ.aR⟩, fun σ' h => ?_, fun L => by
          rw [sstep_eq, sstepR_L_cons hM hl]; rfl⟩
        injection h with h
        rw [← h]
        show xs.length + 1 + (σ.t.right.length + 1) = (xs.length + 1) + 1 + σ.t.right.length
        omega
      | nil =>
        refine Or.inl ⟨match ansL σ.aL q' with
          | .halts => none
          | .never => some σ
          | .returns r a' => some ⟨r, ⟨[], w, σ.t.right⟩, a', σ.aR⟩, fun σ' h => ?_, fun L => ?_⟩
        · cases ha : ansL σ.aL q' with
          | halts => rw [ha] at h; exact nomatch h
          | never =>
            rw [ha] at h
            injection h with h
            rw [← h, hl]
          | returns r a' =>
            rw [ha] at h
            injection h with h
            rw [← h]
        · rw [sstep_eq, sstepR_L_nil hM hl]
          cases ansL σ.aL q' <;> rfl

/-- The answer with the counter `e` larger. -/
def SAns.shift (e : Nat) : SAns m → SAns m
  | .halts => .halts
  | .never => .never
  | .returns r a L => .returns r a (L + e)

omit [NeZero n] in
/-- The system is tame when the answers of the open margin are: from `H` on
    they do not look at the counter and raise it by at most `D`, and below
    `H` they leave a counter of at most `J`. -/
theorem tame_sstep {M : TM m n} {ansL : Nat → Fin m → Ans m}
    {ansR : Nat → Nat → Fin m → SAns m} {H D J : Nat} (hHJ : H ≤ J)
    (hshift : ∀ a L e q, H ≤ L → ansR a (L + e) q = (ansR a L q).shift e)
    (hrise : ∀ a L q r a' L', H ≤ L → ansR a L q = .returns r a' L' → L' ≤ L + D)
    (hjump : ∀ a L q r a' L', L < H → ansR a L q = .returns r a' L' → L' ≤ J) :
    Threshold.Tame (sstep M ansL ansR) H D J := by
  refine ⟨fun σ L e hL => ?_, fun σ L σ' L' hL h => ?_, fun σ L σ' L' hL h => ?_⟩
  · rcases sstep_cases M ansL ansR σ with ⟨o, _, ho⟩ | ⟨w, q', _, ho⟩
    · rw [ho, ho]
      cases o <;> rfl
    · rw [ho, ho, hshift _ _ _ _ hL]
      cases ansR σ.aR L q' <;> rfl
  · rcases sstep_cases M ansL ansR σ with ⟨o, _, ho⟩ | ⟨w, q', _, ho⟩
    · rw [ho] at h
      cases o with
      | none => exact nomatch h
      | some σ1 =>
        have e : L = L' := congrArg Prod.snd (Option.some.inj h)
        omega
    · rw [ho] at h
      cases ha : ansR σ.aR L q' with
      | halts => rw [ha] at h; exact nomatch h
      | never =>
        rw [ha] at h
        have e : L = L' := congrArg Prod.snd (Option.some.inj h)
        omega
      | returns r a1 L1 =>
        rw [ha] at h
        have e : L1 = L' := congrArg Prod.snd (Option.some.inj h)
        have := hrise _ _ _ _ _ _ hL ha
        omega
  · rcases sstep_cases M ansL ansR σ with ⟨o, _, ho⟩ | ⟨w, q', _, ho⟩
    · rw [ho] at h
      cases o with
      | none => exact nomatch h
      | some σ1 =>
        have e : L = L' := congrArg Prod.snd (Option.some.inj h)
        omega
    · rw [ho] at h
      cases ha : ansR σ.aR L q' with
      | halts => rw [ha] at h; exact nomatch h
      | never =>
        rw [ha] at h
        have e : L = L' := congrArg Prod.snd (Option.some.inj h)
        omega
      | returns r a1 L1 =>
        rw [ha] at h
        have e : L1 = L' := congrArg Prod.snd (Option.some.inj h)
        have := hjump _ _ _ _ _ _ hL ha
        omega

omit [NeZero n] in
/-- A step of the system stays on the same number of cells. -/
theorem sstep_width {M : TM m n} {ansL : Nat → Fin m → Ans m}
    {ansR : Nat → Nat → Fin m → SAns m} {x y : AState m n × Nat}
    (h : sstep M ansL ansR x = some y) :
    y.1.t.left.length + 1 + y.1.t.right.length = x.1.t.left.length + 1 + x.1.t.right.length := by
  obtain ⟨σ, L⟩ := x
  rcases sstep_cases M ansL ansR σ with ⟨o, hw, ho⟩ | ⟨w, q', hr, ho⟩
  · rw [ho] at h
    cases o with
    | none => exact nomatch h
    | some σ1 =>
      have e : (σ1, L) = y := Option.some.inj h
      rw [← e]
      exact hw σ1 rfl
  · rw [ho] at h
    cases ha : ansR σ.aR L q' with
    | halts => rw [ha] at h; exact nomatch h
    | never =>
      rw [ha] at h
      have e : (σ, L) = y := Option.some.inj h
      rw [← e]
    | returns r a1 L1 =>
      rw [ha] at h
      have e : ((⟨r, ⟨σ.t.left, w, []⟩, σ.aL, a1⟩ : AState m n), L1) = y := Option.some.inj h
      rw [← e]
      rw [hr]

end System

/-! ## The threshold, the rise and the jump of a table -/

/-- The largest value of `f` on a list. -/
def lmax {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => max (f x) (lmax f xs)

theorem le_lmax {α : Type} (f : α → Nat) : ∀ (l : List α) (x : α), x ∈ l → f x ≤ lmax f l
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    show f x ≤ max (f y) (lmax f ys)
    rcases List.mem_cons.1 h with e | h'
    · rw [e]
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_lmax f ys x h') (Nat.le_max_right _ _)

theorem getD_le_lmax {α : Type} (f : α → Nat) (d : α) :
    ∀ (l : List α) (i : Nat), f (l.getD i d) ≤ max (f d) (lmax f l)
  | [], _ => Nat.le_max_left _ _
  | x :: xs, 0 => by
    show f x ≤ max (f d) (max (f x) (lmax f xs))
    omega
  | x :: xs, i + 1 => by
    show f (xs.getD i d) ≤ max (f d) (max (f x) (lmax f xs))
    have := getD_le_lmax f d xs i
    omega

/-- The counter a row adds to when its rule comes back. -/
def Row.inc (r : Row m) : Nat :=
  match r.fin with
  | .back _ _ c => c
  | .halts => 0
  | .beyond _ _ _ => 0
  | .before _ _ => 0

/-- The threshold of a table: above every counter a row follows directly. -/
def thrOf (T : Table m n) : Nat :=
  lmax (fun x : Entry n × List (Row m) => lmax (fun r : Row m => r.small.length) x.2) T + 1

/-- The most a rule of the table adds to the counter. -/
def riseOf (T : Table m n) : Nat :=
  lmax (fun x : Entry n × List (Row m) => lmax Row.inc x.2) T

theorem small_lt_thr (T : Table m n) (a : Nat) (q : Fin m) :
    (rowAt T a q).small.length < thrOf T := by
  have h1 : (rowAt T a q).small.length ≤
      max 0 (lmax (fun r : Row m => r.small.length) (T.getD a (⟨[], [], []⟩, [])).2) :=
    getD_le_lmax (fun r : Row m => r.small.length) ⟨[], 0, .halts⟩ _ q.val
  have h2 : lmax (fun r : Row m => r.small.length) (T.getD a (⟨[], [], []⟩, [])).2 ≤
      max 0 (lmax (fun x : Entry n × List (Row m) =>
        lmax (fun r : Row m => r.small.length) x.2) T) :=
    getD_le_lmax (fun x : Entry n × List (Row m) => lmax (fun r : Row m => r.small.length) x.2)
      (⟨[], [], []⟩, []) T a
  unfold thrOf
  omega

theorem inc_le_rise (T : Table m n) (a : Nat) (q : Fin m) : (rowAt T a q).inc ≤ riseOf T := by
  have h1 : (rowAt T a q).inc ≤ max 0 (lmax Row.inc (T.getD a (⟨[], [], []⟩, [])).2) :=
    getD_le_lmax Row.inc (⟨[], 0, .halts⟩ : Row m) _ q.val
  have h2 : lmax Row.inc (T.getD a (⟨[], [], []⟩, [])).2 ≤
      max 0 (lmax (fun x : Entry n × List (Row m) => lmax Row.inc x.2) T) :=
    getD_le_lmax (fun x : Entry n × List (Row m) => lmax Row.inc x.2) (⟨[], [], []⟩, []) T a
  unfold riseOf
  omega

theorem ruleAns_shift (row : Row m) {L : Nat} (e : Nat) (hL : row.small.length < L) :
    ruleAns row (L + e) = (ruleAns row L).shift e := by
  cases hfin : row.fin with
  | halts => simp only [ruleAns, hfin, SAns.shift]
  | beyond a b k => simp only [ruleAns, hfin, SAns.shift]
  | before a b => simp only [ruleAns, hfin, SAns.shift]
  | back r a c =>
    have e1 : ruleAns row (L + e) = .returns r a (c + (L + e - (row.small.length + 1))) := by
      simp only [ruleAns, hfin]
    have e2 : ruleAns row L = .returns r a (c + (L - (row.small.length + 1))) := by
      simp only [ruleAns, hfin]
    rw [e1, e2]
    show SAns.returns r a (c + (L + e - (row.small.length + 1))) =
      SAns.returns r a (c + (L - (row.small.length + 1)) + e)
    have e3 : c + (L + e - (row.small.length + 1)) = c + (L - (row.small.length + 1)) + e := by
      omega
    rw [e3]

theorem ruleAns_rise (row : Row m) {L : Nat} {r : Fin m} {a' L' : Nat}
    (h : ruleAns row L = .returns r a' L') : L' ≤ L + row.inc := by
  cases hfin : row.fin with
  | halts =>
    have e : ruleAns row L = .halts := by simp only [ruleAns, hfin]
    rw [e] at h
    exact nomatch h
  | beyond a b k =>
    have e : ruleAns row L = .never := by simp only [ruleAns, hfin]
    rw [e] at h
    exact nomatch h
  | before a b =>
    have e : ruleAns row L = .never := by simp only [ruleAns, hfin]
    rw [e] at h
    exact nomatch h
  | back r0 a c =>
    have e : ruleAns row L = .returns r0 a (c + (L - (row.small.length + 1))) := by
      simp only [ruleAns, hfin]
    rw [e] at h
    injection h with _ _ h3
    have e2 : row.inc = c := by
      unfold Row.inc
      rw [hfin]
    omega

section Bounds

variable [NeZero n]

/-- From the threshold on the answers do not look at the counter. -/
theorem sans_shift (M : TM m n) (K : Nat) (T : Table m n) (a L e : Nat) (q : Fin m)
    (hL : thrOf T ≤ L) : sans M K T a (L + e) q = (sans M K T a L q).shift e := by
  have hs := small_lt_thr T a q
  unfold sans
  by_cases ha : a < T.length
  · rw [if_pos ha, if_pos ha]
    cases he : (entryAt T a).rep.isEmpty with
    | true =>
      rw [if_pos rfl, if_pos rfl, if_neg (show ¬ L + e = 0 by omega),
        if_neg (show ¬ L = 0 by omega)]
      rfl
    | false =>
      rw [if_neg (show ¬ (false = true) by decide), if_neg (show ¬ (false = true) by decide),
        if_neg (show ¬ L + e ≤ (rowAt T a q).small.length by omega),
        if_neg (show ¬ L ≤ (rowAt T a q).small.length by omega)]
      exact ruleAns_shift _ e (by omega)
  · rw [if_neg ha, if_neg ha]
    rfl

/-- From the threshold on an answer raises the counter by at most the rise
    of the table. -/
theorem sans_rise (M : TM m n) (K : Nat) (T : Table m n) (a L : Nat) (q r : Fin m)
    (a' L' : Nat) (hL : thrOf T ≤ L) (h : sans M K T a L q = .returns r a' L') :
    L' ≤ L + riseOf T := by
  have hs := small_lt_thr T a q
  have hi := inc_le_rise T a q
  unfold sans at h
  by_cases ha : a < T.length
  · rw [if_pos ha] at h
    cases he : (entryAt T a).rep.isEmpty with
    | true =>
      rw [he, if_pos rfl, if_neg (show ¬ L = 0 by omega)] at h
      exact nomatch h
    | false =>
      rw [he, if_neg (show ¬ (false = true) by decide),
        if_neg (show ¬ L ≤ (rowAt T a q).small.length by omega)] at h
      have := ruleAns_rise _ h
      omega
  · rw [if_neg ha] at h
    exact nomatch h

/-- The counter an answer leaves. -/
def SAns.ctr : SAns m → Nat
  | .returns _ _ L => L
  | .halts => 0
  | .never => 0

/-- A bound on the counters the answers leave below the threshold. -/
def jumpOf (M : TM m n) (K : Nat) (T : Table m n) : Nat :=
  thrOf T + lmax (fun a => lmax (fun L => lmax (fun q => (sans M K T a L q).ctr)
    (List.finRange m)) (List.range (thrOf T))) (List.range T.length)

theorem sans_jump (M : TM m n) (K : Nat) (T : Table m n) (a L : Nat) (q r : Fin m)
    (a' L' : Nat) (hL : L < thrOf T) (h : sans M K T a L q = .returns r a' L') :
    L' ≤ jumpOf M K T := by
  by_cases ha : a < T.length
  · have h1 := le_lmax (fun q => (sans M K T a L q).ctr) (List.finRange m) q
      (List.mem_finRange q)
    have h2 := le_lmax (fun L => lmax (fun q => (sans M K T a L q).ctr) (List.finRange m))
      (List.range (thrOf T)) L (List.mem_range.2 hL)
    have h3 := le_lmax (fun a => lmax (fun L => lmax (fun q => (sans M K T a L q).ctr)
      (List.finRange m)) (List.range (thrOf T))) (List.range T.length) a (List.mem_range.2 ha)
    have e : (sans M K T a L q).ctr = L' := by
      rw [h]
      rfl
    rw [e] at h1
    have h2' : lmax (fun q => (sans M K T a L q).ctr) (List.finRange m) ≤
        lmax (fun L => lmax (fun q => (sans M K T a L q).ctr) (List.finRange m))
          (List.range (thrOf T)) := h2
    have h3' : lmax (fun L => lmax (fun q => (sans M K T a L q).ctr) (List.finRange m))
        (List.range (thrOf T)) ≤
        lmax (fun a => lmax (fun L => lmax (fun q => (sans M K T a L q).ctr)
          (List.finRange m)) (List.range (thrOf T))) (List.range T.length) := h3
    unfold jumpOf
    omega
  · unfold sans at h
    rw [if_neg ha] at h
    exact nomatch h

/-- The system of a table is tame. -/
theorem tame_of_table (M : TM m n) (ansL : Nat → Fin m → Ans m) (K : Nat) (T : Table m n) :
    Threshold.Tame (sstep M ansL (sans M K T)) (thrOf T) (riseOf T) (jumpOf M K T) :=
  tame_sstep (Nat.le_add_right _ _) (sans_shift M K T) (sans_rise M K T) (sans_jump M K T)

/-! ## The decision -/

/-- Up to `k` steps of the system: has it halted? -/
def srun (M : TM m n) (ansL : Nat → Fin m → Ans m) (ansR : Nat → Nat → Fin m → SAns m) :
    Nat → AState m n → Nat → Bool
  | 0, _, _ => false
  | k + 1, σ, L =>
    match sstepR M ansL ansR σ L with
    | .halted => true
    | .never => false
    | .next σ' L' => srun M ansL ansR k σ' L'

theorem run_succ_front {S : Type} (step : Threshold.Conf S → Option (Threshold.Conf S)) (k : Nat)
    (x : Threshold.Conf S) :
    Threshold.run step (k + 1) x = (step x).bind (Threshold.run step k) := by
  rw [Nat.add_comm k 1, Threshold.run_add]
  rfl

theorem run_self {S : Type} {step : Threshold.Conf S → Option (Threshold.Conf S)}
    {x : Threshold.Conf S} (h : step x = some x) : ∀ k, Threshold.run step k x = some x
  | 0 => rfl
  | k + 1 => by
    show (Threshold.run step k x).bind step = some x
    rw [run_self h k]
    exact h

omit [NeZero n] in
theorem srun_iff (M : TM m n) (ansL : Nat → Fin m → Ans m) (ansR : Nat → Nat → Fin m → SAns m) :
    ∀ (k : Nat) (σ : AState m n) (L : Nat),
      srun M ansL ansR k σ L = true ↔ Threshold.run (sstep M ansL ansR) k (σ, L) = none
  | 0, _, _ => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | k + 1, σ, L => by
    rw [run_succ_front]
    cases hs : sstepR M ansL ansR σ L with
    | halted =>
      have e1 : srun M ansL ansR (k + 1) σ L = true := by simp only [srun, hs]
      have e2 : sstep M ansL ansR (σ, L) = none := by rw [sstep_eq, hs]
      rw [e1, e2]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    | never =>
      have e1 : srun M ansL ansR (k + 1) σ L = false := by simp only [srun, hs]
      have e2 : sstep M ansL ansR (σ, L) = some (σ, L) := by rw [sstep_eq, hs]
      rw [e1, e2]
      show false = true ↔ Threshold.run (sstep M ansL ansR) k (σ, L) = none
      rw [run_self e2 k]
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
    | next σ' L' =>
      have e1 : srun M ansL ansR (k + 1) σ L = srun M ansL ansR k σ' L' := by
        simp only [srun, hs]
      have e2 : sstep M ansL ansR (σ, L) = some (σ', L') := by rw [sstep_eq, hs]
      rw [e1, e2]
      exact srun_iff M ansL ansR k σ' L'

/-- The number of control states of the system on the cells of `t`, with
    `sL` states of the left margin and `sR` entries of the right. -/
def statesOf (m n : Nat) (t : Tape n) (sL sR : Nat) : Nat :=
  n ^ Absorb.width t * Absorb.width t * m * sL * sR

/-- The decider: follow the system for as long as a halting run of a tame
    system can take. -/
def sdecide (M : TM m n) (ansL : Nat → Fin m → Ans m) (ansR : Nat → Nat → Fin m → SAns m)
    (sL sR H D J : Nat) (q : Fin m) (t : Tape n) : Bool :=
  srun M ansL ansR
    (statesOf m n t sL sR * (Threshold.cap (statesOf m n t sL sR) H D J 0 + 1)) (init q t) 0

omit [NeZero n] in
theorem run_width {M : TM m n} {ansL : Nat → Fin m → Ans m}
    {ansR : Nat → Nat → Fin m → SAns m} {x0 : AState m n × Nat} :
    ∀ (k : Nat) (y : AState m n × Nat), Threshold.run (sstep M ansL ansR) k x0 = some y →
      y.1.t.left.length + 1 + y.1.t.right.length =
        x0.1.t.left.length + 1 + x0.1.t.right.length
  | 0, y, h => by
    have e : x0 = y := Option.some.inj h
    rw [e]
  | k + 1, y, h => by
    have h' : (Threshold.run (sstep M ansL ansR) k x0).bind (sstep M ansL ansR) = some y := h
    cases hr : Threshold.run (sstep M ansL ansR) k x0 with
    | none =>
      rw [hr] at h'
      exact nomatch h'
    | some z =>
      rw [hr] at h'
      rw [sstep_width h', run_width k z hr]

/-- **The theorem for one orientation.** With a side known through finitely
    many states on the left and a table that passes on the right, the machine
    is decided by following the system. -/
theorem decided_of_table {M : TM m n} (SL : Side M.reflect) {K : Nat} {T : Table m n}
    (hT : checkB M K T = true) :
    MachineDecidedBy M (sdecide M SL.ans (sans M K T) SL.size T.length (thrOf T) (riseOf T)
      (jumpOf M K T)) := by
  intro q t
  have hrel := srel_init SL hT q t
  have hsem := srel_run SL hT (init q t, 0) _ hrel
  have hfit : ∀ k σ L, Threshold.run (sstep M SL.ans (sans M K T)) k (init q t, 0) = some (σ, L) →
      Fits (Absorb.width t) SL.size T.length σ := by
    intro k σ L hk
    have h := hsem k
    rw [hk] at h
    obtain ⟨j, _, hr, _⟩ := h
    exact ⟨run_width k (σ, L) hk, SL.lt _ _ _ hr.hL, hr.hR.1⟩
  have hC : Threshold.Coded (sstep M SL.ans (sans M K T)) (init q t, 0)
      (statesOf m n t SL.size T.length) (acode (Absorb.width t) SL.size T.length) :=
    ⟨fun k σ L hk => acode_lt (hfit k σ L hk),
      fun k k' σ σ' L L' hk hk' he => acode_inj (hfit k σ L hk) (hfit k' σ' L' hk') he⟩
  have hiff := Threshold.halts_iff (tame_of_table M SL.ans K T) (init q t) 0 hC
  constructor
  · intro hd
    have hnone := (srun_iff _ _ _ _ _ _).1 hd
    have h := hsem (statesOf m n t SL.size T.length *
      (Threshold.cap (statesOf m n t SL.size T.length) (thrOf T) (riseOf T) (jumpOf M K T) 0 + 1))
    rw [hnone] at h
    obtain ⟨j, hj⟩ := h
    exact ⟨j + 1, PConf.run_of_halting M j q t 0 hj⟩
  · rintro ⟨k, hk⟩
    obtain ⟨T0, hT0⟩ := PConf.halting_of_run M k q t 0 hk
    have hex : ∃ k, Threshold.run (sstep M SL.ans (sans M K T)) k (init q t, 0) = none := by
      cases hr : Threshold.run (sstep M SL.ans (sans M K T)) (T0 + 1) (init q t, 0) with
      | none => exact ⟨T0 + 1, hr⟩
      | some y =>
        exfalso
        have h := hsem (T0 + 1)
        rw [hr] at h
        obtain ⟨j, h1, _, h3⟩ := h
        rcases h3 with h3 | h3
        · exact h1 T0 (by omega) hT0
        · exact h3 T0 hT0
    exact (srun_iff _ _ _ _ _ _).2 (hiff.1 hex)

end Bounds

/-! ## The theorem -/

theorem reflect_reflect (M : TM m n) : M.reflect.reflect = M := by
  cases M with
  | mk tr =>
    show TM.mk _ = TM.mk tr
    congr 1
    funext q s
    show (match (match tr q s with
        | .halt => Action.halt
        | .step w d q' => Action.step w d.flip q') with
      | .halt => Action.halt
      | .step w d q' => Action.step w d.flip q') = tr q s
    cases tr q s with
    | halt => rfl
    | step w d q' => cases d <;> rfl

/-- What is given for a machine: which side sweeps, what is known of the other
    side (a table of `Margin` or a typing), and the table of the side that
    sweeps. -/
structure Cert (m n : Nat) where
  /-- The side that sweeps is the left one. -/
  left : Bool
  fin : Typed.Cert m n
  tab : Table m n

section Theorem

variable [NeZero n]

/-- The check of what is given: the side that does not sweep passes the check
    of `Typed`, and the table of the side that sweeps passes. The side that
    sweeps is read on the right, of the mirror image if it is the left one. -/
def certB (D K : Nat) (M : TM m n) (c : Cert m n) : Bool :=
  if c.left then Typed.certB M D K c.fin && checkB M.reflect K c.tab
  else Typed.certB M.reflect D K c.fin && checkB M K c.tab

/-- The decider: follow the system, on the mirror image if the side that
    sweeps is the left one. -/
def decideC (K : Nat) (c : Cert m n) (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  if c.left then
    sdecide M.reflect (Typed.certAns M K c.fin) (sans M.reflect K c.tab) (Typed.certSize c.fin)
      c.tab.length (thrOf c.tab) (riseOf c.tab) (jumpOf M.reflect K c.tab) q t.reflect
  else
    sdecide M (Typed.certAns M.reflect K c.fin) (sans M K c.tab) (Typed.certSize c.fin)
      c.tab.length (thrOf c.tab) (riseOf c.tab) (jumpOf M K c.tab) q t

/-- **`Sweep`.** A machine one of whose sides has a closed list of words or a
    typing, and the other a table of words and blocks that passes, is decided
    by following the system. -/
theorem decided_of_cert {D K : Nat} {c : Cert m n} {M : TM m n} (h : certB D K M c = true) :
    MachineDecidedBy M (decideC K c M) := by
  unfold certB at h
  cases hl : c.left with
  | false =>
    rw [hl, if_neg (by decide), Bool.and_eq_true] at h
    obtain ⟨S, hS1, hS2⟩ := Typed.side_of_cert h.1
    have hd := decided_of_table S h.2
    rw [hS1, hS2] at hd
    have e : decideC K c M = sdecide M (Typed.certAns M.reflect K c.fin) (sans M K c.tab)
        (Typed.certSize c.fin) c.tab.length (thrOf c.tab) (riseOf c.tab) (jumpOf M K c.tab) := by
      funext q t
      unfold decideC
      rw [hl, if_neg (by decide)]
    rw [e]
    exact hd
  | true =>
    rw [hl, if_pos rfl, Bool.and_eq_true] at h
    have hrr := reflect_reflect M
    have h1 : Typed.certB M.reflect.reflect D K c.fin = true := by
      rw [hrr]
      exact h.1
    obtain ⟨S, hS1, hS2⟩ := Typed.side_of_cert h1
    have hd := machineDecidedBy_reflect (decided_of_table S h.2)
    rw [hS1, hS2, hrr] at hd
    have e : decideC K c M = fun q t => sdecide M.reflect (Typed.certAns M K c.fin)
        (sans M.reflect K c.tab) (Typed.certSize c.fin) c.tab.length (thrOf c.tab)
        (riseOf c.tab) (jumpOf M.reflect K c.tab) q t.reflect := by
      funext q t
      unfold decideC
      rw [hl, if_pos rfl]
    rw [e]
    exact hd

/-- The family, for any way of finding what to give. Nothing is assumed of
    `find`: what it gives is checked. -/
def familyWith (find : TM m n → Cert m n) (D K : Nat) : Family m n where
  test M := certB D K M (find M)
  decide M := decideC K (find M) M
  sound _ h := decided_of_cert h

end Theorem

/-! ## Finding what to give

Nothing in this section is proved. It is the search of
`examples/multipliers.rs` (`visit`, `split` and `side`), step for step, and
what it finds is checked by `certB`. -/

section Search

variable [NeZero n]

/-- A moment at which the head stood on a cell not visited before: the place,
    the cells behind the head, the innermost place since, and the time. -/
structure Mark (n : Nat) where
  pos : Nat
  left : List (Fin n)
  inner : Nat
  time : Nat

/-- What the search says of a visit. -/
inductive Found (m n : Nat) where
  | halts
  /-- With the certificate `loopB M a b k`. From then on the head stays on
      the cells from `lo` to `hi`, or from `lo` on. -/
  | never (a b k lo : Nat) (hi : Option Nat)
  /-- In state `r`, leaving the word `w`. -/
  | returns (r : Fin m) (w : List (Fin n))
  | unknown

def setAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, y => y :: xs
  | x :: xs, i + 1, y => x :: setAt xs i y

/-- The marks with the innermost place brought down to `p`. -/
def lower (p : Nat) : List (Option (Mark n)) → List (Option (Mark n))
  | [] => []
  | none :: ms => none :: lower p ms
  | some mr :: ms => (if p < mr.inner then some { mr with inner := p } else some mr) :: lower p ms

/-- Always true. Asked at every step, it has the marks worked out then and
    not at the end. -/
def settled : List (Option (Mark n)) → Bool
  | [] => true
  | none :: ms => settled ms
  | some mr :: ms => Nat.ble mr.inner mr.pos && settled ms

/-- The crossing sequences of the cuts, from those behind the head and those
    beyond it: the place `i` holds that of the cut before the cell `i`. -/
def cutsOf (cl cr : List (List (Fin m))) : List (List (Fin m)) :=
  [] :: (cl.reverse ++ cr)

/-- Follow a visit for up to `fuel` steps. `pos` is the place of the head,
    `fresh` the first place not visited, `marks` for each state the last
    moment the head stood in it on such a place, `kq kt kpos ktime` a
    configuration kept from the time `ktime`, renewed at the times
    `16, 32, 64, …`, and `lo hi` the places the head has been on since. With
    `rec`, `cl` and `cr` are the crossing sequences of the cuts behind the
    head, nearest first, and beyond it. -/
def visitS (M : TM m n) (rec : Bool) :
    Nat → Nat → Fin m → Tape n → Nat → Nat → List (Option (Mark n)) →
      Fin m → Tape n → Nat → Nat → Nat → Nat → Nat →
      List (List (Fin m)) → List (List (Fin m)) → Found m n × List (List (Fin m))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => (.unknown, [])
  | fuel + 1, time, q, t, pos, fresh, marks, kq, kt, kpos, ktime, lo, hi, renew, cl, cr =>
    if 0 < time ∧ kq = q ∧ kpos = pos ∧ kt.left = t.left ∧
        eqPad (kt.head :: kt.right) (t.head :: t.right) = true then
      (.never ktime (time - ktime) (pos - lo) lo (some hi), cutsOf cl cr)
    else
      let kq1 := if time = renew then q else kq
      let kt1 := if time = renew then t else kt
      let kpos1 := if time = renew then pos else kpos
      let ktime1 := if time = renew then time else ktime
      let lo1 := if time = renew then pos else if pos < lo then pos else lo
      let hi1 := if time = renew then pos else if hi < pos then pos else hi
      let renew1 := if time = renew then renew * 2 else renew
      let hit : Option (Mark n) :=
        if fresh ≤ pos then
          match marks.getD q.val none with
          | some mr =>
            if mr.left.take (mr.pos - mr.inner) = t.left.take (mr.pos - mr.inner) then some mr
            else none
          | none => none
        else none
      match hit with
      | some mr =>
        (.never mr.time (time - mr.time) (mr.pos - mr.inner) (mr.inner + (pos - mr.pos)) none,
          cutsOf cl cr)
      | none =>
        let marks1 :=
          if fresh ≤ pos then setAt marks q.val (some ⟨pos, t.left, pos, time⟩) else marks
        let fresh1 := if fresh ≤ pos then pos + 1 else fresh
        let marks2 := lower pos marks1
        if settled marks2 = true then
          match M.trans q t.head with
          | .halt => (.halts, cutsOf cl cr)
          | .step w d q' =>
            match d with
            | .R =>
              if rec = true then
                match cr with
                | [] =>
                  visitS M rec fuel (time + 1) q' ⟨w :: t.left, t.right.headD (blank n), t.right.tail⟩
                    (pos + 1) fresh1 marks2 kq1 kt1 kpos1 ktime1 lo1 hi1 renew1 ([q'] :: cl) []
                | c :: cr' =>
                  visitS M rec fuel (time + 1) q' ⟨w :: t.left, t.right.headD (blank n), t.right.tail⟩
                    (pos + 1) fresh1 marks2 kq1 kt1 kpos1 ktime1 lo1 hi1 renew1 ((q' :: c) :: cl) cr'
              else
                visitS M rec fuel (time + 1) q' ⟨w :: t.left, t.right.headD (blank n), t.right.tail⟩
                  (pos + 1) fresh1 marks2 kq1 kt1 kpos1 ktime1 lo1 hi1 renew1 cl cr
            | .L =>
              match t.left with
              | [] => (.returns q' (strip (w :: t.right)), cutsOf cl cr)
              | l :: ls =>
                if rec = true then
                  match cl with
                  | [] =>
                    visitS M rec fuel (time + 1) q' ⟨ls, l, w :: t.right⟩
                      (pos - 1) fresh1 marks2 kq1 kt1 kpos1 ktime1 lo1 hi1 renew1 [] ([q'] :: cr)
                  | c :: cl' =>
                    visitS M rec fuel (time + 1) q' ⟨ls, l, w :: t.right⟩
                      (pos - 1) fresh1 marks2 kq1 kt1 kpos1 ktime1 lo1 hi1 renew1 cl' ((q' :: c) :: cr)
                else
                  visitS M rec fuel (time + 1) q' ⟨ls, l, w :: t.right⟩
                    (pos - 1) fresh1 marks2 kq1 kt1 kpos1 ktime1 lo1 hi1 renew1 cl cr
        else (.unknown, [])

/-- The search from the first cell of the word `w`. -/
def visitS0 (M : TM m n) (rec : Bool) (K : Nat) (q : Fin m) (w : List (Fin n)) :
    Found m n × List (List (Fin m)) :=
  visitS M rec K 0 q (start w) 0 w.length (List.replicate m none) q (start w) 0 0 0 0 16 [] []

/-- The units of a periodic stretch, in the order of the tool. -/
def units (n : Nat) [NeZero n] : List (List (Fin n)) :=
  ([[1], [0, 1], [1, 0], [0, 0, 1], [0, 1, 0], [1, 0, 0], [0, 1, 1], [1, 0, 1], [1, 1, 0], [0]] :
    List (List Nat)).map fun u =>
      u.map fun k => (⟨k % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩ : Fin n)

/-- How many times `u` stands at the start of `w`, and what follows. -/
def countU (u : List (Fin n)) : Nat → List (Fin n) → Nat × List (Fin n)
  | 0, w => (0, w)
  | f + 1, w =>
    if u.isPrefixOf w = true then
      ((countU u f (w.drop u.length)).1 + 1, (countU u f (w.drop u.length)).2)
    else (0, w)

/-- The stretches of the unit `u` in `w`, which starts at the place `i`,
    against the best so far: where it starts, its unit, how many units. -/
def scanU (u : List (Fin n)) :
    Nat → Nat → List (Fin n) → Nat × List (Fin n) × Nat → Nat × List (Fin n) × Nat
  | 0, _, _, best => best
  | f + 1, i, w, best =>
    if w.length < u.length then best
    else
      let r := countU u w.length w
      let best' := if best.2.2 * best.2.1.length < r.1 * u.length then (i, u, r.1) else best
      if r.1 = 0 then
        match w with
        | [] => best'
        | _ :: w' => scanU u f (i + 1) w' best'
      else scanU u f (i + r.1 * u.length) r.2 best'

/-- The longest periodic stretch of `w`: where it starts, its unit, how many
    units. Earlier units and earlier starts win ties. -/
def split (w : List (Fin n)) : Nat × List (Fin n) × Nat :=
  (units n).foldl (fun best u => scanU u (w.length + 1) 0 w best) (0, (units n).headD [], 0)

/-- What the search files: a word, or a block. With the *period* `p`, a
    number of cells, the block is the words `x uᵏ y` with `k·|u| ≥ 3p` and
    `k·|u| ≡ r` modulo `p`. The tool has `p = 12`. -/
inductive Item (n : Nat) where
  | word (w : List (Fin n))
  | block (x u y : List (Fin n)) (r : Nat)

def Item.same : Item n → Item n → Bool
  | .word w, .word w' => decide (w = w')
  | .block x u y r, .block x' u' y' r' =>
    decide (x = x') && decide (u = u') && decide (y = y') && decide (r = r')
  | .word _, .block _ _ _ _ => false
  | .block _ _ _ _, .word _ => false

/-- The entry of an item: for a block the counter `L` is that of the word
    with `2p + r + p·L` cells in its periodic part. -/
def Item.entry (p : Nat) : Item n → Entry n
  | .word w => ⟨w, [], []⟩
  | .block x u y r => ⟨x ++ pow u ((2 * p + r) / u.length), pow u (p / u.length), y⟩

/-- The items found, in the order they were found, and how many of them are
    words and blocks. -/
structure Items (n : Nat) where
  all : List (Item n)
  words : Nat
  blocks : Nat

/-- The place of an item in a list, or the length of the list. -/
def place (it : Item n) : List (Item n) → Nat
  | [] => 0
  | x :: xs => if x.same it = true then 0 else place it xs + 1

/-- The items with one more, if it is new, and its place. -/
def Items.insert (s : Items n) (it : Item n) : Items n × Nat :=
  if place it s.all < s.all.length then (s, place it s.all)
  else
    match it with
    | .word _ => (⟨s.all ++ [it], s.words + 1, s.blocks⟩, place it s.all)
    | .block _ _ _ _ => (⟨s.all ++ [it], s.words, s.blocks + 1⟩, place it s.all)

/-- File a word: under its block if it has one, as itself if not. `none`
    past the bounds of the tool, or if the unit of the block does not divide
    the period (it always divides 12). -/
def add (p : Nat) (w : List (Fin n)) (s : Items n) : Option (Items n) :=
  let sp := split w
  let cells := sp.2.2 * sp.2.1.length
  if 3 * p ≤ cells ∧ sp.1 ≤ 4 ∧ w.length - sp.1 - cells ≤ 4 then
    if p % sp.2.1.length = 0 then
      let s' := (s.insert (.block (w.take sp.1) sp.2.1 (w.drop (sp.1 + cells)) (cells % p))).1
      if s'.blocks ≤ 600 then some s' else none
    else none
  else if 72 < w.length then none
  else
    let s' := (s.insert (.word w)).1
    if s'.words ≤ 400 then some s' else none

/-- The visits of one word in the states `qs` in turn: a row for each, and
    the items with what the visits leave. -/
def scanWord (M : TM m n) (p K : Nat) (w : List (Fin n)) :
    List (Fin m) → Items n → Option (List (Row m) × Items n)
  | [], s => some ([], s)
  | q :: qs, s =>
    if entryB M q = true then
      match (visitS0 M false K q w).1 with
      | .unknown => none
      | .halts => (scanWord M p K w qs s).map fun z => (⟨[none], 0, .halts⟩ :: z.1, z.2)
      | .never a b k _ _ =>
        (scanWord M p K w qs s).map fun z => (⟨[some (a, b, k)], 0, .halts⟩ :: z.1, z.2)
      | .returns _ out =>
        match add p out s with
        | none => none
        | some s' => (scanWord M p K w qs s').map fun z => (⟨[none], 0, .halts⟩ :: z.1, z.2)
    else (scanWord M p K w qs s).map fun z => (⟨[none], 0, .halts⟩ :: z.1, z.2)

/-- The first of `c` cuts from `b1` on that is crossed as the cut `p` cells
    further is, and passes `ok`. -/
def findCut (cuts : List (List (Fin m))) (p : Nat) (ok : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | c + 1, b1 =>
    if cuts.getD b1 [] = cuts.getD (b1 + p) [] ∧ ok b1 = true then some b1
    else findCut cuts p ok c (b1 + 1)

/-- The words of a block whose answer by the rule would be too short for a
    block: each is visited, and what it leaves is filed. Gives a hint for
    each, and the cells of the periodic part of the first answer long
    enough. -/
def smalls (M : TM m n) (p K : Nat) (q : Fin m) (x u y : List (Fin n)) (r cells2 : Nat) :
    Nat → Nat → Items n → List Hint → Option (List Hint × Nat × Items n)
  | 0, _, _, _ => none
  | f + 1, len, s, hs =>
    if 3 * p ≤ len + cells2 - (2 * p + r) then some (hs, len + cells2 - (2 * p + r), s)
    else
      match (visitS0 M false K q (x ++ pow u (len / u.length) ++ y)).1 with
      | .returns _ small =>
        match add p small s with
        | some s' => smalls M p K q x u y r cells2 f (len + p) s' (hs ++ [none])
        | none => none
      | .halts => none
      | .never _ _ _ _ _ => none
      | .unknown => none

/-- The rules of one block for the states `qs` in turn. -/
def scanBlock (M : TM m n) (p K : Nat) (x u y : List (Fin n)) (r : Nat) :
    List (Fin m) → Items n → Option (List (Row m) × Items n)
  | [], s => some ([], s)
  | q :: qs, s =>
    if entryB M q = true then
      match visitS0 M true K q (x ++ pow u ((2 * p + r) / u.length) ++ y) with
      | (.unknown, _) => none
      | (.halts, cuts) =>
        match findCut cuts p (fun _ => true) (x.length + p + r + 1 - max x.length 1)
            (max x.length 1) with
        | none => none
        | some b1 => (scanBlock M p K x u y r qs s).map fun z => (⟨[], b1, .halts⟩ :: z.1, z.2)
      | (.never a b k lo hi, cuts) =>
        match findCut cuts p (fun b1 => decide (b1 + p ≤ lo) ||
            (match hi with
              | some h => decide (h < b1)
              | none => false)) (x.length + p + r + 1 - max x.length 1) (max x.length 1) with
        | none => none
        | some b1 =>
          (scanBlock M p K x u y r qs s).map fun z =>
            (⟨[], b1, if b1 + p ≤ lo then .beyond a b k else .before a b⟩ :: z.1, z.2)
      | (.returns q2 out, cuts) =>
        match findCut cuts p (fun _ => true) (x.length + p + r + 1 - max x.length 1)
            (max x.length 1) with
        | none => none
        | some b1 =>
          let sp := split out
          let cells2 := sp.2.2 * sp.2.1.length
          if p % sp.2.1.length ≠ 0 ∨ b1 < sp.1 ∨ sp.1 + cells2 < b1 + p ∨ 4 < sp.1 ∨
              4 < out.length - sp.1 - cells2 then none
          else
            match smalls M p K q x u y r cells2 4 (3 * p + r) s [] with
            | none => none
            | some (hs, len2, s1) =>
              let ins := s1.insert
                (.block (out.take sp.1) sp.2.1 (out.drop (sp.1 + cells2)) (len2 % p))
              if 600 < ins.1.blocks then none
              else
                (scanBlock M p K x u y r qs ins.1).map fun z =>
                  (⟨hs, b1, .back q2 ins.2 ((len2 - 2 * p) / p)⟩ :: z.1, z.2)
    else (scanBlock M p K x u y r qs s).map fun z => (⟨[], 0, .halts⟩ :: z.1, z.2)

/-- The items from the `i`th on in turn, until none is left. Gives the table
    and whether it has a block. -/
def grow (M : TM m n) (p K : Nat) :
    Nat → Items n → Nat → Table m n → Option (Table m n × Bool)
  | 0, _, _, _ => none
  | f + 1, s, i, acc =>
    match s.all.drop i with
    | [] => some (acc.reverse, decide (0 < s.blocks))
    | it :: _ =>
      match (match it with
          | .word w => scanWord M p K w (List.finRange m) s
          | .block x u y r =>
            if (2 * p + r) % u.length = 0 then scanBlock M p K x u y r (List.finRange m) s
            else none) with
      | none => none
      | some z => grow M p K f z.2 (i + 1) ((it.entry p, z.1) :: acc)

/-- The table of the right side of `M` with the period `p`, if the search
    closes within the bounds of the tool, and whether it has a block. With
    `p = 12` it is the tool's. -/
def sideS (p K : Nat) (M : TM m n) : Option (Table m n × Bool) :=
  if 0 < p then grow M p K 1002 ⟨[.word []], 1, 0⟩ 0 [] else none

/-- A table without blocks as a table of `Margin`. -/
def toMargin (T : Table m n) : Margin.Table n :=
  T.map fun x => (x.1.pre, x.2.map fun r => r.small.getD 0 none)

/-- What the search gives for `M` with the period `p`: one side has a table
    without blocks and the other a table with one. -/
def findAt (p K : Nat) (M : TM m n) : Option (Cert m n) :=
  match sideS p K M, sideS p K M.reflect with
  | some (TR, true), some (TL, false) => some ⟨false, .margin (toMargin TL), TR⟩
  | some (TR, false), some (TL, true) => some ⟨true, .margin (toMargin TR), TL⟩
  | _, _ => none

/-- What the search gives at the first of the periods `ps` at which it gives
    something that passes. -/
def pick (D K : Nat) (M : TM m n) : List Nat → Option (Cert m n)
  | [] => none
  | p :: ps =>
    match findAt p K M with
    | some c => if certB D K M c = true then some c else pick D K M ps
    | none => pick D K M ps

theorem pick_sound {D K : Nat} {M : TM m n} {c : Cert m n} :
    ∀ ps : List Nat, pick D K M ps = some c → certB D K M c = true
  | [], h => nomatch h
  | p :: ps, h => by
    cases hf : findAt p K M with
    | none =>
      have e : pick D K M (p :: ps) = pick D K M ps := by simp only [pick, hf]
      rw [e] at h
      exact pick_sound ps h
    | some c' =>
      by_cases hc : certB D K M c' = true
      · have e : pick D K M (p :: ps) = some c' := by
          simp only [pick, hf]
          exact if_pos hc
        rw [e] at h
        injection h with h
        rw [← h]
        exact hc
      · have e : pick D K M (p :: ps) = pick D K M ps := by
          simp only [pick, hf]
          exact if_neg hc
        rw [e] at h
        exact pick_sound ps h

/-- The test: at one of the periods `ps` the search gives a table of words
    for one side and a table of words and blocks for the other, and they
    pass. Words of a table of words have at most `D` cells, and a visit is
    followed for `K` steps. With `ps = [12]` the search is the tool's. -/
def test (ps : List Nat) (D K : Nat) (M : TM m n) : Bool :=
  (pick D K M ps).isSome

/-- The decider: follow the system of what the search gives. -/
def decide (ps : List Nat) (D K : Nat) (M : TM m n) : Fin m → Tape n → Bool :=
  match pick D K M ps with
  | some c => decideC K c M
  | none => fun _ _ => false

/-- A machine that passes the test is decided. -/
theorem machineDecidedBy (ps : List Nat) (D K : Nat) (M : TM m n)
    (h : test ps D K M = true) : MachineDecidedBy M (decide ps D K M) := by
  unfold test at h
  cases hp : pick D K M ps with
  | none =>
    rw [hp] at h
    exact Bool.noConfusion h
  | some c =>
    have e : decide ps D K M = decideC K c M := by
      unfold decide
      rw [hp]
    rw [e]
    exact decided_of_cert (pick_sound ps hp)

/-- The periods tried, the shortest first: the divisors of the tool's 12. A
    shorter period gives a smaller table. -/
def periods : List Nat := [1, 2, 3, 4, 6, 12]

/-- The family `Sweep`, with the bounds of the tool. -/
def family : Family m n where
  test := test periods 72 60000
  decide := decide periods 72 60000
  sound M h := machineDecidedBy periods 72 60000 M h

end Search

end Sweeper

end Utmost
