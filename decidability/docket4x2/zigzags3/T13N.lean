import Utmost.Local
import Utmost.Cell

/-!
# `0LB---_0LC0RD_1LD1LB_1RB1LA` (T13): the stopping set, closed and halting nowhere

Scratch for a T13 proof (`decidability/targets/4x2-zigzags.md` section 13): the clean bouncer as
a predicate `N`, with `N_step` (closed) and `nonhalt`. What a `decided` theorem still needs is
`reaches_all`: every run halts or enters `N` (the garbage-eating). Checked with
`lake env lean` from `lean/`; not part of any Lake target.
-/

namespace Decidability.M4N2.Zigzags.T13

open Utmost

/-- Standard-format TM (4, 2): `0LB---_0LC0RD_1LD1LB_1RB1LA` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

theorem code_eq : machine.code = 825667178 := by decide +kernel

abbrev Sym := Fin 2

def hd0 (l : List Sym) : Sym := l.headD 0

theorem sym_cases (x : Sym) : x = 0 ∨ x = 1 := by
  revert x; decide

def allZero : List Sym → Bool
  | [] => true
  | a :: l => decide (a = 0) && allZero l

/-- `l ∈ (0 1)* 0*`, nearest first. -/
def p : List Sym → Bool
  | [] => true
  | [a] => decide (a = 0)
  | a :: b :: l => decide (a = 0) && ((decide (b = 0) && allZero l) || (decide (b = 1) && p l))

/-- `l ∈ (1 (0 1)* | ε) 0*`, nearest first. -/
def q (l : List Sym) : Bool := allZero l || (decide (hd0 l = 1) && p l.tail)

/-- The clean bouncer. -/
def N (s : Fin 4) (t : Tape 2) : Bool :=
  match s with
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => (decide (t.head = 1) && decide (hd0 t.left = 1) && p t.left.tail && p t.right)
      || (decide (t.head = 0) && q t.left && q t.right)
  | ⟨2, _⟩ => (decide (t.head = 1) && p t.left && p t.right)
      || (decide (t.head = 0) && allZero t.left && decide (hd0 t.right = 0) && q t.right.tail)
  | _ => decide (t.head = 0) && p t.left && q t.right

/-! ## Lists -/

theorem allZero_tail {l : List Sym} (h : allZero l = true) : hd0 l = 0 ∧ allZero l.tail = true := by
  cases l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l =>
    simp only [allZero, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, h.2⟩

theorem allZero_cons0 {l : List Sym} (h : allZero l = true) : allZero (0 :: l) = true := by
  show (decide ((0 : Sym) = 0) && allZero l) = true
  rw [h]; rfl

theorem p_of_allZero : ∀ {l : List Sym}, allZero l = true → p l = true
  | [], _ => rfl
  | [a], h => by
    simp only [allZero, Bool.and_eq_true, decide_eq_true_eq] at h
    show decide (a = 0) = true
    exact decide_eq_true h.1
  | a :: b :: l, h => by
    simp only [allZero, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ha, hb, hl⟩ := h
    show (decide (a = 0) && ((decide (b = 0) && allZero l) || (decide (b = 1) && p l))) = true
    rw [decide_eq_true ha, decide_eq_true hb, hl]; rfl

theorem p_01 (l : List Sym) : p (0 :: 1 :: l) = p l := by
  show (decide ((0 : Sym) = 0) && ((decide ((1 : Sym) = 0) && allZero l)
    || (decide ((1 : Sym) = 1) && p l))) = p l
  cases p l <;> cases allZero l <;> rfl

/-- What `p` says about a list: blank, or `0 1` and `p` again. -/
theorem p_cases : ∀ {l : List Sym}, p l = true →
    allZero l = true ∨ ∃ l', l = 0 :: 1 :: l' ∧ p l' = true
  | [], _ => Or.inl rfl
  | [a], h => by
    left
    change decide (a = 0) = true at h
    show (decide (a = 0) && true) = true
    rw [h]; rfl
  | a :: b :: l, h => by
    change (decide (a = 0) && ((decide (b = 0) && allZero l) || (decide (b = 1) && p l))) = true at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, ⟨rfl, hl⟩ | ⟨rfl, hl⟩⟩ := h
    · exact Or.inl (allZero_cons0 (allZero_cons0 hl))
    · exact Or.inr ⟨l, rfl, hl⟩

theorem p_hd {l : List Sym} (h : p l = true) : hd0 l = 0 := by
  rcases p_cases h with h | ⟨l', rfl, _⟩
  · exact (allZero_tail h).1
  · rfl

theorem q_one (l : List Sym) (h : p l = true) : q (1 :: l) = true := by
  show (allZero (1 :: l) || (decide ((1 : Sym) = 1) && p l)) = true
  rw [h]; cases allZero (1 :: l) <;> rfl

theorem q_of_allZero {l : List Sym} (h : allZero l = true) : q l = true := by
  show (allZero l || _) = true
  rw [h]; rfl

theorem p_tail {l : List Sym} (h : p l = true) : q l.tail = true := by
  rcases p_cases h with h | ⟨l', rfl, h'⟩
  · exact q_of_allZero (allZero_tail h).2
  · exact q_one l' h'

theorem q_cases {l : List Sym} (h : q l = true) :
    allZero l = true ∨ (hd0 l = 1 ∧ p l.tail = true) := by
  change (allZero l || (decide (hd0 l = 1) && p l.tail)) = true at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem p_zero {l : List Sym} (h : q l = true) : p (0 :: l) = true := by
  rcases q_cases h with h | ⟨h1, h2⟩
  · exact p_of_allZero (allZero_cons0 h)
  · cases l with
    | nil => rfl
    | cons a l =>
      change a = 1 at h1; subst h1
      rw [p_01]; exact h2

theorem p_of_hd_q {r : List Sym} (h0 : hd0 r = 0) (h : q r.tail = true) : p r = true := by
  cases r with
  | nil => rfl
  | cons a r => change a = 0 at h0; subst h0; exact p_zero h

/-! ## Closed, and halting nowhere -/

theorem fin4_cases (s : Fin 4) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
  revert s; decide

theorem N_step (s : Fin 4) (t : Tape 2) (h : N s t = true) :
    ∃ s' t', step machine (.running s t) = .running s' t' ∧ N s' t' = true := by
  obtain ⟨l, a, r⟩ := t
  rcases fin4_cases s with rfl | rfl | rfl | rfl <;> rcases sym_cases a with rfl | rfl
  · exact absurd h Bool.false_ne_true
  · exact absurd h Bool.false_ne_true
  · -- B0
    refine ⟨2, ⟨l.tail, hd0 l, 0 :: r⟩, by cases l <;> rfl, ?_⟩
    change ((decide ((0 : Sym) = 1) && decide (hd0 l = 1) && p l.tail && p r)
      || (decide ((0 : Sym) = 0) && q l && q r)) = true at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h0, _⟩, _⟩, _⟩ | ⟨⟨_, hl⟩, hr⟩ := h
    · exact absurd h0 (by decide)
    show ((decide (hd0 l = 1) && p l.tail && p (0 :: r))
      || (decide (hd0 l = 0) && allZero l.tail && decide (hd0 (0 :: r) = 0) && q r)) = true
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases q_cases hl with hl | ⟨h1, h2⟩
    · exact Or.inr ⟨⟨⟨(allZero_tail hl).1, (allZero_tail hl).2⟩, rfl⟩, hr⟩
    · exact Or.inl ⟨⟨h1, h2⟩, p_zero hr⟩
  · -- B1
    refine ⟨3, ⟨0 :: l, hd0 r, r.tail⟩, by cases r <;> rfl, ?_⟩
    change ((decide ((1 : Sym) = 1) && decide (hd0 l = 1) && p l.tail && p r)
      || (decide ((1 : Sym) = 0) && q l && q r)) = true at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨_, h1⟩, h2⟩, hr⟩ | ⟨⟨h0, _⟩, _⟩ := h
    · show (decide (hd0 r = 0) && p (0 :: l) && q r.tail) = true
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨p_hd hr, ?_⟩, p_tail hr⟩
      cases l with
      | nil => exact absurd h1 (by decide)
      | cons b l => change b = 1 at h1; subst h1; rw [p_01]; exact h2
    · exact absurd h0 (by decide)
  · -- C0
    refine ⟨3, ⟨l.tail, hd0 l, 1 :: r⟩, by cases l <;> rfl, ?_⟩
    change ((decide ((0 : Sym) = 1) && p l && p r)
      || (decide ((0 : Sym) = 0) && allZero l && decide (hd0 r = 0) && q r.tail)) = true at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, _⟩, _⟩ | ⟨⟨⟨_, hl⟩, h0⟩, hr⟩ := h
    · exact absurd h0 (by decide)
    show (decide (hd0 l = 0) && p l.tail && q (1 :: r)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨(allZero_tail hl).1, p_of_allZero (allZero_tail hl).2⟩, q_one r (p_of_hd_q h0 hr)⟩
  · -- C1
    refine ⟨1, ⟨l.tail, hd0 l, 1 :: r⟩, by cases l <;> rfl, ?_⟩
    change ((decide ((1 : Sym) = 1) && p l && p r)
      || (decide ((1 : Sym) = 0) && allZero l && decide (hd0 r = 0) && q r.tail)) = true at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, hl⟩, hr⟩ | ⟨⟨⟨h0, _⟩, _⟩, _⟩ := h
    · show ((decide (hd0 l = 1) && decide (hd0 l.tail = 1) && p l.tail.tail && p (1 :: r))
        || (decide (hd0 l = 0) && q l.tail && q (1 :: r))) = true
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨⟨p_hd hl, p_tail hl⟩, q_one r hr⟩
    · exact absurd h0 (by decide)
  · -- D0
    refine ⟨1, ⟨1 :: l, hd0 r, r.tail⟩, by cases r <;> rfl, ?_⟩
    change (decide ((0 : Sym) = 0) && p l && q r) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, hl⟩, hr⟩ := h
    show ((decide (hd0 r = 1) && decide (hd0 (1 :: l) = 1) && p (1 :: l).tail && p r.tail)
      || (decide (hd0 r = 0) && q (1 :: l) && q r.tail)) = true
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases q_cases hr with hr | ⟨h1, h2⟩
    · exact Or.inr ⟨⟨(allZero_tail hr).1, q_one l hl⟩, q_of_allZero (allZero_tail hr).2⟩
    · exact Or.inl ⟨⟨⟨h1, rfl⟩, hl⟩, h2⟩
  · -- D1
    change (decide ((1 : Sym) = 0) && p l && q r) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact absurd h.1.1 (by decide)

theorem N_run : ∀ (k : Nat) (s : Fin 4) (t : Tape 2), N s t = true →
    ∃ s' t', run machine k (.running s t) = .running s' t' ∧ N s' t' = true
  | 0, s, t, h => ⟨s, t, rfl, h⟩
  | k + 1, s, t, h => by
    obtain ⟨s', t', hst, h'⟩ := N_step s t h
    obtain ⟨s'', t'', hr, h''⟩ := N_run k s' t' h'
    refine ⟨s'', t'', ?_, h''⟩
    show run machine k (step machine (.running s t)) = _
    rw [hst]; exact hr

theorem nonhalt (s : Fin 4) (t : Tape 2) (h : N s t = true) : ¬ HaltsFrom machine s t := by
  rintro ⟨k, hk⟩
  obtain ⟨s', t', hr, _⟩ := N_run k s t h
  rw [hr] at hk
  exact absurd hk Bool.false_ne_true

end Decidability.M4N2.Zigzags.T13

#print axioms Decidability.M4N2.Zigzags.T13.nonhalt
#print axioms Decidability.M4N2.Zigzags.T13.code_eq
