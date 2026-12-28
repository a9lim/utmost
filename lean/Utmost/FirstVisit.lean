import Utmost.Crossing
import Utmost.Symmetry

/-!
# Machines that turn only on cells they have not visited

Call a move to the left made right after a move to the right a *turn*. This
file decides halting for the machines in which a turn can only happen on a
cell the head is on for the first time, and whose symbol is not blank; and,
by reflection, for their mirror images. It is stated for any number of states
and symbols.

**The condition** (`Fresh M`, with boolean test `freshB`). No instruction
that moves left is both in a state that some move to the right leads to and
on a symbol that is blank or that some instruction moving left writes.

**Why it means that.** Take the rightmost cell the head has been on so far
(`hi`). Every cell strictly between the head and that cell, and that cell
itself when the head is left of it, was last left by a move to the left, so
it holds a symbol an instruction moving left wrote (`written`). Cells beyond
it hold what the tape started with (`untouched`). At a turn the head has just
arrived by a move right and now moves left, so the symbol it reads is neither
blank nor written by a move left: the cell is beyond every cell visited, and
it was not blank at the start.

**The count.** So a run on a tape with `k` non-blank cells right of the head
makes at most `k` turns, and it crosses any boundary from right to left at
most `k + 1` times, since between two such crossings there is a turn
(`lcross_le`; the induction carries the non-blank cells not yet passed). The
crossing lemma in the form with a bound for each tape
(`Crossing.machineDecidedBy_on`) gives the decider.

The bound on the running time that comes out is exponential in the length of
the tape. The time such a machine really takes is quadratic, by an argument
that follows the head stretch by stretch
(`decidability/targets/2x3-structure.md`, C4); that argument is not here.
-/

namespace Utmost

namespace FirstVisit

open PConf Crossing

variable {m n : Nat}

/-! ## What instructions lead to and write -/

/-- Some instruction moving right leads to state `p`. -/
def leadsR (M : TM m n) (p : Fin m) : Bool :=
  (List.finRange m).any fun q => (List.finRange n).any fun s =>
    match M.trans q s with
    | .step _ .R p' => decide (p' = p)
    | _ => false

/-- Some instruction moving left writes `w`. -/
def writesL (M : TM m n) (w : Fin n) : Bool :=
  (List.finRange m).any fun q => (List.finRange n).any fun s =>
    match M.trans q s with
    | .step w' .L _ => decide (w' = w)
    | _ => false

theorem leadsR_of {M : TM m n} {q : Fin m} {s w : Fin n} {p : Fin m}
    (h : M.trans q s = .step w .R p) : leadsR M p = true := by
  refine List.any_eq_true.2 ⟨q, List.mem_finRange q, ?_⟩
  refine List.any_eq_true.2 ⟨s, List.mem_finRange s, ?_⟩
  simp only [h, decide_true]

theorem writesL_of {M : TM m n} {q : Fin m} {s w : Fin n} {p : Fin m}
    (h : M.trans q s = .step w .L p) : writesL M w = true := by
  refine List.any_eq_true.2 ⟨q, List.mem_finRange q, ?_⟩
  refine List.any_eq_true.2 ⟨s, List.mem_finRange s, ?_⟩
  simp only [h, decide_true]

/-! ## The rightmost cell visited -/

/-- The rightmost cell the head has been on in the first `t` steps. -/
def hi (M : TM m n) (c : PConf m n) : Nat → Int
  | 0 => c.p
  | t + 1 => if hi M c t < (iter M (t + 1) c).p then (iter M (t + 1) c).p else hi M c t

theorem p_le_hi (M : TM m n) (c : PConf m n) : ∀ t, (iter M t c).p ≤ hi M c t
  | 0 => Int.le_refl _
  | t + 1 => by
    show _ ≤ (if _ then _ else _)
    by_cases h : hi M c t < (iter M (t + 1) c).p
    · rw [if_pos h]; exact Int.le_refl _
    · rw [if_neg h]; omega

/-- It moves by one cell at a time, and only when the head moves onto the
    cell after it. -/
theorem hi_succ (M : TM m n) (c : PConf m n) (t : Nat) :
    (hi M c (t + 1) = hi M c t ∧ (iter M (t + 1) c).p ≤ hi M c t) ∨
      (hi M c (t + 1) = hi M c t + 1 ∧ (iter M (t + 1) c).p = hi M c t + 1) := by
  have h1 := p_le_hi M c t
  have h2 : (iter M (t + 1) c).p = (iter M t c).p ∨ (iter M (t + 1) c).p = (iter M t c).p - 1 ∨
      (iter M (t + 1) c).p = (iter M t c).p + 1 := next_p M (iter M t c)
  show ((if _ then _ else _) = _ ∧ _) ∨ ((if _ then _ else _) = _ ∧ _)
  by_cases h : hi M c t < (iter M (t + 1) c).p
  · rw [if_pos h]; exact Or.inr ⟨by omega, by omega⟩
  · rw [if_neg h]; exact Or.inl ⟨rfl, by omega⟩

/-- Cells beyond the rightmost visited hold what the tape started with. -/
theorem untouched (M : TM m n) (c : PConf m n) :
    ∀ t x, hi M c t < x → (iter M t c).f x = c.f x
  | 0, _, _ => rfl
  | t + 1, x, hx => by
    have h1 := p_le_hi M c t
    have h2 := hi_succ M c t
    have e : (iter M (t + 1) c).f x = (iter M t c).f x :=
      next_f_of_ne M (iter M t c) (by omega)
    rw [e]
    exact untouched M c t x (by omega)

/-- Cells right of the head and not beyond the rightmost visited hold a symbol
    that an instruction moving left writes. -/
theorem written (M : TM m n) (c : PConf m n) :
    ∀ t x, (iter M t c).p < x → x ≤ hi M c t → writesL M ((iter M t c).f x) = true
  | 0, x, h1, h2 => by
    have h3 : c.p < x := h1
    have h4 : x ≤ c.p := h2
    omega
  | t + 1, x, h1, h2 => by
    have hp := p_le_hi M c t
    have hs := hi_succ M c t
    cases hM : M.trans (iter M t c).q ((iter M t c).f (iter M t c).p) with
    | halt =>
      have e : iter M (t + 1) c = iter M t c := next_of_halt hM
      have hpe : (iter M (t + 1) c).p = (iter M t c).p := by rw [e]
      rw [e]
      exact written M c t x (by omega) (by omega)
    | step w d q' =>
      have hpn : (iter M (t + 1) c).p = (iter M t c).p + d.delta := next_p_of_step hM
      cases d with
      | L =>
        have hd : (iter M (t + 1) c).p = (iter M t c).p - 1 := hpn
        by_cases hx : x = (iter M t c).p
        · have e : (iter M (t + 1) c).f x = w := by
            rw [hx]; exact next_f_self_of_step hM
          rw [e]
          exact writesL_of hM
        · have e : (iter M (t + 1) c).f x = (iter M t c).f x := next_f_of_ne M (iter M t c) hx
          rw [e]
          exact written M c t x (by omega) (by omega)
      | R =>
        have hd : (iter M (t + 1) c).p = (iter M t c).p + 1 := hpn
        have e : (iter M (t + 1) c).f x = (iter M t c).f x :=
          next_f_of_ne M (iter M t c) (by omega)
        rw [e]
        exact written M c t x (by omega) (by omega)

/-! ## The condition -/

variable [NeZero n]

/-- No instruction that moves left is in a state a move right leads to and on
    a symbol that is blank or written by a move left. -/
def Fresh (M : TM m n) : Prop :=
  ∀ q s w p, M.trans q s = .step w .L p → leadsR M q = true →
    s ≠ blank n ∧ writesL M s = false

/-- Boolean test for `Fresh`. -/
def freshB (M : TM m n) : Bool :=
  (List.finRange m).all fun q => (List.finRange n).all fun s =>
    match M.trans q s with
    | .step _ .L _ => !(leadsR M q && (decide (s = blank n) || writesL M s))
    | _ => true

theorem fresh_of_check (M : TM m n) (h : freshB M = true) : Fresh M := by
  intro q s w p hM hq
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h q (List.mem_finRange q)) s
    (List.mem_finRange s)
  simp only [hM, hq, Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_false_iff_not] at h1
  exact h1

/-! ## Counting the non-blank cells ahead -/

/-- The number of non-blank cells among the `k` cells right of `h`. -/
def nz (f : Int → Fin n) (h : Int) : Nat → Nat
  | 0 => 0
  | k + 1 => (if f (h + 1) = blank n then 0 else 1) + nz f (h + 1) k

theorem nz_le (f : Int → Fin n) : ∀ (k : Nat) (h : Int), nz f h k ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    show (if _ then 0 else 1) + nz f (h + 1) k ≤ k + 1
    have := nz_le f k (h + 1)
    by_cases hb : f (h + 1) = blank n
    · rw [if_pos hb]; omega
    · rw [if_neg hb]; omega

/-- The non-blank cells between `h` and `E`. -/
def ahead (f : Int → Fin n) (E h : Int) : Nat :=
  nz f h (E - h).toNat

theorem ahead_succ_le (f : Int → Fin n) (E h : Int) : ahead f E (h + 1) ≤ ahead f E h := by
  unfold ahead
  by_cases hE : h < E
  · have e : (E - h).toNat = (E - (h + 1)).toNat + 1 := by omega
    rw [e]
    show _ ≤ (if _ then 0 else 1) + nz f (h + 1) (E - (h + 1)).toNat
    omega
  · have e1 : (E - (h + 1)).toNat = 0 := by omega
    rw [e1]
    exact Nat.zero_le _

theorem ahead_succ_lt (f : Int → Fin n) {E h : Int} (hE : h < E) (hb : f (h + 1) ≠ blank n) :
    ahead f E (h + 1) + 1 ≤ ahead f E h := by
  unfold ahead
  have e : (E - h).toNat = (E - (h + 1)).toNat + 1 := by omega
  rw [e]
  show _ ≤ (if _ then 0 else 1) + nz f (h + 1) (E - (h + 1)).toNat
  rw [if_neg hb]
  omega

/-! ## The crossings -/

/-- Crossings of `β` from right to left, plus the non-blank cells not yet
    passed, never exceed where they started by more than one; and they do not
    exceed it at all at a moment when the head is right of `β` and about to
    move left. -/
theorem lcross_inv {M : TM m n} (H : Fresh M) (c : PConf m n) (E : Int)
    (hE : ∀ x, E < x → c.f x = blank n) (β : Int) :
    ∀ t, lcross M c β t + ahead c.f E (hi M c t) ≤ ahead c.f E c.p + 1 ∧
      (β < (iter M t c).p →
        (∃ w p, M.trans (iter M t c).q ((iter M t c).f (iter M t c).p) = .step w .L p) →
        lcross M c β t + ahead c.f E (hi M c t) ≤ ahead c.f E c.p)
  | 0 => by
    constructor
    · show 0 + ahead c.f E c.p ≤ ahead c.f E c.p + 1
      omega
    · intro _ _
      show 0 + ahead c.f E c.p ≤ ahead c.f E c.p
      omega
  | t + 1 => by
    obtain ⟨ihA, ihB⟩ := lcross_inv H c E hE β t
    have hp := p_le_hi M c t
    have hs := hi_succ M c t
    cases hM : M.trans (iter M t c).q ((iter M t c).f (iter M t c).p) with
    | halt =>
      have e : iter M (t + 1) c = iter M t c := next_of_halt hM
      have el : lcross M c β (t + 1) = lcross M c β t :=
        lcross_succ_neg M c β t (by rw [e]; omega)
      have eh : hi M c (t + 1) = hi M c t := by
        rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · rw [e] at h2; omega
      rw [el, eh, e]
      exact ⟨ihA, ihB⟩
    | step w d q' =>
      have hpn : (iter M (t + 1) c).p = (iter M t c).p + d.delta := next_p_of_step hM
      cases d with
      | L =>
        have hd : (iter M (t + 1) c).p = (iter M t c).p - 1 := hpn
        have eh : hi M c (t + 1) = hi M c t := by
          rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1
          · omega
        rw [eh]
        by_cases hβ : β < (iter M t c).p
        · have hB := ihB hβ ⟨w, q', hM⟩
          by_cases hx : β < (iter M (t + 1) c).p
          · have el : lcross M c β (t + 1) = lcross M c β t :=
              lcross_succ_neg M c β t (by omega)
            rw [el]
            exact ⟨ihA, fun _ _ => hB⟩
          · have el : lcross M c β (t + 1) = lcross M c β t + 1 :=
              lcross_succ_pos M c β t ⟨hβ, hx⟩
            rw [el]
            exact ⟨by omega, fun h _ => absurd h hx⟩
        · have el : lcross M c β (t + 1) = lcross M c β t :=
            lcross_succ_neg M c β t (by omega)
          rw [el]
          exact ⟨ihA, fun h _ => by omega⟩
      | R =>
        have hd : (iter M (t + 1) c).p = (iter M t c).p + 1 := hpn
        have el : lcross M c β (t + 1) = lcross M c β t :=
          lcross_succ_neg M c β t (by omega)
        rw [el]
        have hmono : ahead c.f E (hi M c (t + 1)) ≤ ahead c.f E (hi M c t) := by
          rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1]; exact Nat.le_refl _
          · rw [h1]; exact ahead_succ_le c.f E _
        refine ⟨by omega, ?_⟩
        rintro _ ⟨w2, p2, hM2⟩
        -- A turn: the cell is new and was not blank.
        have hq : (iter M (t + 1) c).q = q' := next_q_of_step hM
        rw [hq] at hM2
        obtain ⟨hnb, hnw⟩ := H _ _ _ _ hM2 (leadsR_of hM)
        have ef : (iter M (t + 1) c).f (iter M (t + 1) c).p =
            (iter M t c).f ((iter M t c).p + 1) := by
          rw [hd]
          exact next_f_of_ne M (iter M t c) (by omega)
        rw [ef] at hnb hnw
        have hnew : hi M c t < (iter M t c).p + 1 := by
          refine Decidable.byContradiction fun hcon => ?_
          have := written M c t ((iter M t c).p + 1) (by omega) (by omega)
          rw [this] at hnw
          exact Bool.noConfusion hnw
        have ehi : hi M c t = (iter M t c).p := by omega
        have e0 : (iter M t c).f ((iter M t c).p + 1) = c.f (hi M c t + 1) := by
          rw [ehi]
          exact untouched M c t _ (by omega)
        rw [e0] at hnb
        have hlt : hi M c t < E := by
          refine Decidable.byContradiction fun hcon => ?_
          exact hnb (hE _ (by omega))
        have e1 : hi M c (t + 1) = hi M c t + 1 := by
          rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩
          · omega
          · exact h1
        have := ahead_succ_lt c.f hlt hnb
        rw [e1]
        omega

/-- A run crosses any boundary from right to left at most once more than
    there are cells right of the head that may hold a symbol. -/
theorem lcross_le {M : TM m n} (H : Fresh M) (c : PConf m n) (k : Nat)
    (hE : ∀ x, c.p + (k : Nat) < x → c.f x = blank n) (β : Int) (t : Nat) :
    lcross M c β t ≤ k + 1 := by
  have h1 := (lcross_inv H c (c.p + (k : Nat)) hE β t).1
  have h2 : ahead c.f (c.p + (k : Nat)) c.p ≤ k := by
    unfold ahead
    have e : (c.p + (k : Nat) - c.p).toNat = k := by omega
    rw [e]
    exact nz_le c.f k c.p
  omega

/-! ## The decider and the family -/

/-- The bound on crossings for a tape: twice the cells right of the head, and
    three. -/
def bound (t : Tape n) : Nat :=
  2 * t.right.length + 3

theorem boundedOn {M : TM m n} (H : Fresh M) : BoundedOn M bound := by
  intro q t T _ β
  have h1 := cross_length_le M (PConf.ofTape q 0 t) β T
  have h2 := lcross_le H (PConf.ofTape q 0 t) t.right.length
    (fun x hx => t.cell_right 0 x hx) β T
  unfold bound
  by_cases h3 : β < (iter M T (PConf.ofTape q 0 t)).p
  · rw [if_pos h3] at h1
    omega
  · rw [if_neg h3] at h1
    omega

/-- The decider for a machine that passes the test or whose mirror image
    does. -/
def decide (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  if freshB M then decideOn bound M q t else decideOn bound M.reflect q t.reflect

/-- Halting is decidable for every machine that turns from right to left only
    on cells it has not visited, and for every mirror image of one. -/
theorem machineDecidedBy (M : TM m n) (h : (freshB M || freshB M.reflect) = true) :
    MachineDecidedBy M (decide M) := by
  intro q t
  unfold decide
  cases hF : freshB M with
  | true =>
    exact machineDecidedBy_on M bound (boundedOn (fresh_of_check M hF)) q t
  | false =>
    rw [hF, Bool.false_or] at h
    have hd := machineDecidedBy_on M.reflect bound (boundedOn (fresh_of_check M.reflect h)) q
      t.reflect
    exact hd.trans (haltsFrom_reflect M q t)

/-- The machines that turn in one of the two directions only on cells they
    have not visited. -/
def family : Family m n where
  test M := freshB M || freshB M.reflect
  decide := decide
  sound := machineDecidedBy

end FirstVisit

end Utmost
