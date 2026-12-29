import Utmost.Local
import Utmost.Cell
import Utmost.Blanks

/-!
# `0LB---_0LC0RD_1LD1LB_1RB1LA` (T13): a zigzag that eats garbage, by hand

A hole of `(4, 2)` (code 825,667,178), T13 of the zigzags (`decidability/targets/4x2-zigzags.md`,
sections 13 to 18). `A`: 0 → 0LB, 1 halts. `B`: 0 → 0LC, 1 → 0RD. `C`: 0 → 1LD, 1 → 1LB.
`D`: 0 → 1RB, 1 → 1LA.

**The stopping set** `N` (`Utmost/Local.lean`'s `machineDecidedBy_of_stop`): the clean bouncer,
both sides of the head alternating out to blanks, by state. It is closed and halts nowhere
(`N_step`, `nonhalt`).

**Blocks.** A half-tape is alternating cells, then blocks `(n, g)` (`enc`), nearest the head
first: `n` walls (equal neighbours) and `g` alternating cells, out to blanks (`decode`). `B` on a
0 with `d` cells to the first block `P` on the left and `e` to the first block `U` on the right is
`Bst d P e U`; `D` after a turn is `Dst τ P e U`. A *cycle* is a left sweep (`B` passing two cells
at a time and moving single walls from `P` to `U`: LB1, LC1, LC1b), a turn (LB0, LC0, the LC1
variants, or the sea edge when `P` is empty), and a right sweep (`D` carrying `U`'s blocks back
to `P`) that ends with R1 at the next cycle start (`d ≥ 3`). The `sim_*` lemmas are these
events.

**The measure** (section 18): `Φ` at left-sweep states and `Ψ` at right-sweep states weigh the
blocks by their walls (`sP`, `sU`), with corrections at the first and last blocks, and `σ` reads
the walls as a binary number from the sea edge. Along a cycle `Φ` and `Ψ` never rise, and `σ` falls at every unit,
crossing and turn except the sea edge, where `Φ` falls by one instead; LC1 onto the sea edge jumps
straight to the next cycle start with `Φ` one lower (`phi_lc1s`). So `(Φ, σ)` falls
lexicographically from one cycle start to the next (`cyc_main`). A cycle that empties the
interior lands in `N` (`exit_N`, `term_lb1`), and one whose `B` reads `0 1 1` halts
(`sim_halt`). Any other configuration reaches a cycle start within one cycle (`lsw` and `rsw`
with the bookkeeping switched off, `B0_any`, `D_any`, `all_reach`).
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


/-! ## Steps and views -/

/-- The run from `(q, t)` halts or enters `N`. -/
def G (q : Fin 4) (t : Tape 2) : Prop :=
  Rank.Reaches machine (stopAt N) (.running q t)

theorem hs {q q' : Fin 4} {t t' : Tape 2} (hst : step machine (.running q t) = .running q' t')
    (h : G q' t') : G q t := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + 1, ?_⟩
  show stopAt N (run machine k (step machine (.running q t))) = true
  rw [hst]
  exact hk

theorem g_N {q : Fin 4} {t : Tape 2} (h : N q t = true) : G q t := ⟨0, h⟩

theorem step_A0 (l r : List Sym) :
    step machine (.running 0 ⟨l, 0, r⟩) = .running 1 ⟨l.tail, hd0 l, 0 :: r⟩ := by
  cases l <;> rfl
theorem g_A1 (l r : List Sym) : G 0 ⟨l, 1, r⟩ := ⟨1, rfl⟩
theorem step_B0 (l r : List Sym) :
    step machine (.running 1 ⟨l, 0, r⟩) = .running 2 ⟨l.tail, hd0 l, 0 :: r⟩ := by
  cases l <;> rfl
theorem step_B1 (l r : List Sym) :
    step machine (.running 1 ⟨l, 1, r⟩) = .running 3 ⟨0 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl
theorem step_C0 (l r : List Sym) :
    step machine (.running 2 ⟨l, 0, r⟩) = .running 3 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl
theorem step_C1 (l r : List Sym) :
    step machine (.running 2 ⟨l, 1, r⟩) = .running 1 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl
theorem step_D0 (l r : List Sym) :
    step machine (.running 3 ⟨l, 0, r⟩) = .running 1 ⟨1 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl
theorem step_D1 (l r : List Sym) :
    step machine (.running 3 ⟨l, 1, r⟩) = .running 0 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

/-- `B` on a 0, `l` to its left (nearest first), `r` to its right. -/
def Bv (l r : List Sym) : Prop := G 1 ⟨l, 0, r⟩
/-- `D` on the first cell of `w`. -/
def Dr (l w : List Sym) : Prop := G 3 ⟨l, hd0 w, w.tail⟩

@[simp] theorem hd0_nil : hd0 [] = 0 := rfl
@[simp] theorem hd0_cons (a : Sym) (l : List Sym) : hd0 (a :: l) = a := rfl

/-! ## Macro steps -/

/-- `B` passes a `1 0` pair. -/
theorem bpass (l r : List Sym) (h0 : hd0 l = 0) (h : Bv l.tail (1 :: 0 :: r)) : Bv (1 :: l) r := by
  apply hs (step_B0 _ _); apply hs (step_C1 _ _)
  rcases l with _ | ⟨a, l⟩
  · exact h
  · obtain rfl : a = 0 := h0
    exact h

/-- LB1: a `11` singleton moves one cell left as `00`. -/
theorem lb1 (l r : List Sym) (h0 : hd0 l = 0) (h : Bv l.tail (0 :: 1 :: 0 :: r)) :
    Bv (1 :: 1 :: l) r := by
  apply hs (step_B0 _ _); apply hs (step_C1 _ _); apply hs (step_B1 _ _)
  apply hs (step_D1 _ _); apply hs (step_A0 _ _)
  rcases l with _ | ⟨a, l⟩
  · exact h
  · obtain rfl : a = 0 := h0
    exact h

/-- LB0: the turn on a `11` block of at least two walls. -/
theorem lb0 (l r : List Sym) (h : Dr (0 :: 1 :: 0 :: l) (0 :: r)) : Bv (1 :: 1 :: 1 :: l) r :=
  hs (step_B0 _ _) (hs (step_C1 _ _) (hs (step_B1 _ _) (hs (step_D1 _ _)
    (hs (step_A0 _ _) (hs (step_B1 _ _) (hs (step_D0 _ _) (hs (step_B1 _ _) h)))))))

/-- LC0: the turn on a `00` block of at least two walls, or on the sea. -/
theorem lc0 (l r : List Sym) (h0 : hd0 l = 0) (h1 : hd0 l.tail = 0)
    (h : Dr (0 :: 1 :: l.tail.tail) (0 :: r)) : Bv l r := by
  apply hs (step_B0 _ _)
  rcases l with _ | ⟨a, l⟩
  · exact hs (step_C0 _ _) (hs (step_D0 _ _) (hs (step_B1 _ _) h))
  · obtain rfl : a = 0 := h0
    apply hs (step_C0 _ _)
    rcases l with _ | ⟨b, l⟩
    · exact hs (step_D0 _ _) (hs (step_B1 _ _) h)
    · obtain rfl : b = 0 := h1
      exact hs (step_D0 _ _) (hs (step_B1 _ _) h)

/-- The halt: `B` on 0 with `0 1 1` to its left. -/
theorem bhalt (l r : List Sym) : Bv (0 :: 1 :: 1 :: l) r :=
  hs (step_B0 _ _) (hs (step_C0 _ _) (hs (step_D1 _ _) (by cases l <;> exact g_A1 _ _)))

/-- LC1: a `00` singleton three from the next wall moves one cell left as `11`. -/
theorem lc1 (l r : List Sym) (h0 : hd0 l = 0) (h : Bv l.tail (0 :: 1 :: 1 :: 0 :: r)) :
    Bv (0 :: 1 :: 0 :: l) r := by
  apply hs (step_B0 _ _); apply hs (step_C0 _ _); apply hs (step_D1 _ _); apply hs (step_A0 _ _)
  rcases l with _ | ⟨a, l⟩
  · exact h
  · obtain rfl : a = 0 := h0
    exact h

/-- LC1*: the turn on a `00` singleton at least four from the next wall. -/
theorem lc1s (l r : List Sym) (h : Dr (0 :: 0 :: l) (0 :: 1 :: 0 :: r)) :
    Bv (0 :: 1 :: 0 :: 1 :: l) r :=
  hs (step_B0 _ _) (hs (step_C0 _ _) (hs (step_D1 _ _) (hs (step_A0 _ _) (hs (step_B1 _ _)
    (hs (step_D0 _ _) (hs (step_B1 _ _) (hs (step_D1 _ _) (hs (step_A0 _ _) (hs (step_B1 _ _)
      (by cases l <;> exact h))))))))))

/-- `D` passes a `0 1` pair, turning it to `1 0`. -/
theorem dpass (L w : List Sym) (h : Dr (0 :: 1 :: L) w) : Dr L (0 :: 1 :: w) :=
  hs (step_D0 _ _) (hs (step_B1 _ _) h)

/-- `D` crosses a `1`, two cells after a pass. -/
theorem dbounce (L w : List Sym) (h : Dr (0 :: 1 :: 0 :: L) w) : Dr (0 :: 1 :: L) (1 :: w) :=
  hs (step_D1 _ _) (hs (step_A0 _ _) (hs (step_B1 _ _) (hs (step_D0 _ _) (hs (step_B1 _ _) h))))

/-- R1: `D` on a `0 0` wall deletes it and starts the next left sweep. -/
theorem r1 (L w : List Sym) (h0 : hd0 w = 0) (h1 : hd0 w.tail = 0) (h : Bv (1 :: L) w.tail.tail) :
    Dr L w := by
  rcases w with _ | ⟨a, w⟩
  · exact hs (step_D0 _ _) h
  · obtain rfl : a = 0 := h0
    rcases w with _ | ⟨b, w⟩
    · exact hs (step_D0 _ _) h
    · obtain rfl : b = 0 := h1
      exact hs (step_D0 _ _) h

/-! ## Blanks written out at the far end change nothing -/

theorem allZero_eq (l : List Sym) : allZero l = (decide (hd0 l = 0) && allZero l.tail) := by
  cases l <;> rfl

theorem p_eq (l : List Sym) : p l = (decide (hd0 l = 0) && ((decide (hd0 l.tail = 0) &&
    allZero l.tail.tail) || (decide (hd0 l.tail = 1) && p l.tail.tail))) := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · rfl
  · revert a; decide
  · rfl

theorem len_tail2 {l l' : List Sym} {k : Nat} (hk : l.length + l'.length ≤ k + 1) :
    l.tail.length + l'.tail.length ≤ k := by
  simp only [List.length_tail]; omega

theorem nil_of_len {l l' : List Sym} (hk : l.length + l'.length ≤ 0) : l = [] ∧ l' = [] :=
  ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩

theorem sc_hd {l l' : List Sym} (h : SameCells l l') : hd0 l = hd0 l' := h.headD

theorem allZero_same : ∀ (k : Nat) {l l' : List Sym}, l.length + l'.length ≤ k →
    SameCells l l' → allZero l = allZero l'
  | 0, l, l', hk, _ => by obtain ⟨rfl, rfl⟩ := nil_of_len hk; rfl
  | k + 1, l, l', hk, h => by
    rw [allZero_eq l, allZero_eq l', sc_hd h, allZero_same k (len_tail2 hk) h.tail]

theorem p_same : ∀ (k : Nat) {l l' : List Sym}, l.length + l'.length ≤ k →
    SameCells l l' → p l = p l'
  | 0, l, l', hk, _ => by obtain ⟨rfl, rfl⟩ := nil_of_len hk; rfl
  | k + 1, l, l', hk, h => by
    have h2 : l.tail.tail.length + l'.tail.tail.length ≤ k := by
      simp only [List.length_tail]; omega
    rw [p_eq l, p_eq l', sc_hd h, sc_hd h.tail,
      allZero_same _ (Nat.le_refl _) h.tail.tail, p_same k h2 h.tail.tail]

theorem allZero_sc {l l' : List Sym} (h : SameCells l l') : allZero l = allZero l' :=
  allZero_same _ (Nat.le_refl _) h
theorem p_sc {l l' : List Sym} (h : SameCells l l') : p l = p l' :=
  p_same _ (Nat.le_refl _) h
theorem q_sc {l l' : List Sym} (h : SameCells l l') : q l = q l' := by
  unfold q; rw [allZero_sc h, sc_hd h, p_sc h.tail]

theorem N_same (s : Fin 4) {t t' : Tape 2} (h : t.Same t') : N s t = N s t' := by
  obtain ⟨hh, hl, hr⟩ := h
  rcases t with ⟨l, a, r⟩; rcases t' with ⟨l', a', r'⟩
  simp only at hh hl hr; subst hh
  unfold N
  rw [sc_hd hl, p_sc hl.tail, p_sc hr, q_sc hl, q_sc hr, allZero_sc hl, sc_hd hr, q_sc hr.tail, p_sc hl]

theorem G_same {s : Fin 4} {t t' : Tape 2} (h : G s t) (hst : t.Same t') : G s t' := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have hc := run_same machine k (c := .running s t) (c' := .running s t') ⟨rfl, hst⟩
  revert hk hc
  generalize run machine k (.running s t) = c
  generalize run machine k (.running s t') = c'
  intro hk hc
  rcases c with t1 | ⟨s1, t1⟩ <;> rcases c' with t2 | ⟨s2, t2⟩
  · rfl
  · exact absurd hc id
  · exact absurd hc id
  · obtain ⟨rfl, h12⟩ := hc
    show N s1 t2 = true
    rw [← N_same s1 h12]; exact hk

/-- Blanks appended to the left half. -/
theorem same_left (l r : List Sym) (a : Sym) (k : Nat) :
    Tape.Same (⟨l ++ List.replicate k 0, a, r⟩ : Tape 2) ⟨l, a, r⟩ :=
  ⟨rfl, sameCells_append_replicate l k, SameCells.refl _⟩
theorem same_right (l r : List Sym) (a : Sym) (k : Nat) :
    Tape.Same (⟨l, a, r ++ List.replicate k 0⟩ : Tape 2) ⟨l, a, r⟩ :=
  ⟨rfl, SameCells.refl _, sameCells_append_replicate r k⟩

/-! ## Blocks

A wall is a pair of equal neighbouring cells. The tape at a left-sweep start is read from the
head outward on each side as a list of blocks `(n, g)`: `n` adjacent walls of one type, then `g`
alternating cells out to the next block (or the sea). A block's type is the parity of its gap
against the next block out (the sea is `00`), so `ty` reads the types from the far end. -/

/-- The cell of parity `t`. -/
def sym (t : Nat) : Sym := ⟨t % 2, Nat.mod_lt _ (by decide)⟩

/-- `k` cells alternating from `sym t`. -/
def alt (t : Nat) : Nat → List Sym
  | 0 => []
  | k + 1 => sym t :: alt (t + 1) k

abbrev Blk := Nat × Nat

/-- The type of the first block (the parity of its cells), read from the sea. -/
def ty : List Blk → Nat
  | [] => 0
  | (_, g) :: bs => ty bs + g + 1

/-- The cells of a block list, from the junction outward. A block's first cell is the cell
    before the list (the wall at the junction), so a block of `n` walls writes `n - 1` cells of
    its type, then the `g` alternating cells out to the next block. -/
def enc : List Blk → List Sym
  | [] => []
  | (n, g) :: bs => List.replicate (n - 1) (sym (ty bs + g + 1)) ++ alt (ty bs + g + 1) g ++ enc bs

/-- Every block has a wall and every gap at least two cells. -/
def good : List Blk → Prop
  | [] => True
  | (n, g) :: bs => 1 ≤ n ∧ 2 ≤ g ∧ good bs

theorem sym_eq {t t' : Nat} (h : t % 2 = t' % 2) : sym t = sym t' := Fin.ext h
theorem sym_zero : sym 0 = 0 := rfl
theorem sym_one : sym 1 = 1 := rfl

theorem alt_eq {t t' : Nat} (h : t % 2 = t' % 2) : ∀ k, alt t k = alt t' k
  | 0 => rfl
  | k + 1 => by
    show sym t :: alt (t + 1) k = sym t' :: alt (t' + 1) k
    rw [sym_eq h, alt_eq (t := t + 1) (t' := t' + 1) (by omega) k]

theorem alt_succ (t k : Nat) : alt t (k + 1) = sym t :: alt (t + 1) k := rfl

theorem alt_two (t k : Nat) : alt t (k + 2) = sym t :: sym (t + 1) :: alt t k := by
  rw [alt_succ, alt_succ, alt_eq (t := t + 1 + 1) (t' := t) (by omega)]

theorem alt0_two (k : Nat) : alt 0 (k + 2) = 0 :: 1 :: alt 0 k := alt_two 0 k
theorem alt1_two (k : Nat) : alt 1 (k + 2) = 1 :: 0 :: alt 1 k := alt_two 1 k
theorem alt0_succ (k : Nat) : alt 0 (k + 1) = 0 :: alt 1 k := rfl
theorem alt1_succ (k : Nat) : alt 1 (k + 1) = 1 :: alt 0 k := by
  rw [alt_succ, alt_eq (t := 1 + 1) (t' := 0) (by omega)]; rfl

theorem alt_add (t : Nat) : ∀ a b, alt t (a + b) = alt t a ++ alt (t + a) b
  | 0, b => by simp [alt]
  | a + 1, b => by
    rw [Nat.add_right_comm, alt_succ, alt_succ, alt_add (t + 1) a b, Nat.add_right_comm t 1 a]; rfl

/-- `alt` with its parity normalised to `0` or `1`. -/
theorem alt_mod (t k : Nat) : alt t k = alt (t % 2) k := alt_eq (by omega) k
theorem sym_mod (t : Nat) : sym t = sym (t % 2) := sym_eq (by omega)

/-! ## Left-sweep starts and right-sweep states -/

/-- `B` on a 0: `d` from the first block on the left (`d - 1` alternating cells, starting
    `1`), the blocks `P` beyond; `e` from the first block on the right, `U` beyond. -/
def Bst (d : Nat) (P : List Blk) (e : Nat) (U : List Blk) : Prop :=
  Bv (alt 1 (d - 1) ++ enc P) (alt 1 e ++ enc U)

/-- `D` on a 0 after a turn: `τ` from the first block on the left (`τ - 1` alternating cells
    starting `0`), `e` from the first block on the right. -/
def Dst (τ : Nat) (P : List Blk) (e : Nat) (U : List Blk) : Prop :=
  Dr (alt 0 (τ - 1) ++ enc P) (alt 0 (e + 1) ++ enc U)

/-- Junctions and blocks consistent: the wall types match the cells around the head. -/
def wfB (d : Nat) (P : List Blk) (e : Nat) (U : List Blk) : Prop :=
  1 ≤ d ∧ (d + 1) % 2 = ty P % 2 ∧ e % 2 = ty U % 2 ∧ good P ∧ good U

def wfD (τ : Nat) (P : List Blk) (e : Nat) (U : List Blk) : Prop :=
  3 ≤ τ ∧ τ % 2 = ty P % 2 ∧ e % 2 = ty U % 2 ∧ good P ∧ good U

/-- One `B` pass. -/
theorem bst_pass {D : Nat} (P : List Blk) (e : Nat) (U : List Blk) (hD : 1 ≤ D)
    (h : Bst D P (e + 2) U) : Bst (D + 2) P e U := by
  obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  unfold Bst at h ⊢
  rw [show D + 1 + 2 - 1 = D + 2 by omega, alt1_two, List.cons_append, List.cons_append]
  apply bpass _ _ rfl
  rw [alt1_two] at h
  simpa using h

/-- `B` passes until the first block is one or two cells away. -/
theorem bst_passes (P : List Blk) (U : List Blk) {d : Nat} (hd : 1 ≤ d) :
    ∀ (k e : Nat), Bst d P (e + 2 * k) U → Bst (d + 2 * k) P e U
  | 0, e, h => h
  | k + 1, e, h => by
    rw [show d + 2 * (k + 1) = (d + 2 * k) + 2 by omega]
    apply bst_pass P e U (by omega)
    apply bst_passes P U hd k (e + 2)
    rw [show e + 2 + 2 * k = e + 2 * (k + 1) by omega]; exact h

/-- One `D` pass. -/
theorem dst_pass (τ : Nat) (P : List Blk) (e : Nat) (U : List Blk) (hτ : 1 ≤ τ)
    (h : Dst (τ + 2) P e U) : Dst τ P (e + 2) U := by
  unfold Dst at h ⊢
  rw [show e + 2 + 1 = (e + 1) + 2 by omega, alt0_two, List.cons_append, List.cons_append]
  apply dpass
  rw [show τ + 2 - 1 = (τ - 1) + 2 by omega, alt0_two] at h
  simpa using h

theorem dst_passes (P : List Blk) (U : List Blk) :
    ∀ (k τ e : Nat), 1 ≤ τ → Dst (τ + 2 * k) P e U → Dst τ P (e + 2 * k) U
  | 0, _, _, _, h => h
  | k + 1, τ, e, hτ, h => by
    rw [show e + 2 * (k + 1) = (e + 2 * k) + 2 by omega]
    apply dst_pass τ P _ U hτ
    apply dst_passes P U k (τ + 2) e (by omega)
    rw [show τ + 2 + 2 * k = τ + 2 * (k + 1) by omega]; exact h

/-! ## The measures

`Φ` on left-sweep states, `Ψ` on right-sweep states (§18 of the notes), and `σ`, the interior walls
as a binary number from the left sea edge. -/

/-- `2n + 2` for each block. -/
def sP : List Blk → Int
  | [] => 0
  | (n, _) :: P => 2 * n + 2 + sP P

/-- `2n` for each block, and 2 more for a `11` block. -/
def sU : List Blk → Int
  | [] => 0
  | (n, h) :: U => 2 * n + (if (ty U + h) % 2 = 0 then 2 else 0) + sU U

/-- The last (outermost) block of `P` is `00`. -/
def botI : List Blk → Int
  | [] => 0
  | [(_, g)] => if g % 2 = 1 then 1 else 0
  | _ :: b :: P => botI (b :: P)

/-- The first wall is `00`. -/
def iF (P U : List Blk) : Int :=
  match P with
  | [] => (match U with | [] => 0 | _ :: _ => if ty U % 2 = 0 then 1 else 0)
  | _ :: _ => botI P

/-- The first wall is `00`, or will be once the right sweep has crossed it. -/
def iD (P U : List Blk) : Int :=
  match P with
  | [] => (match U with | [] => 0 | _ :: _ => 1)
  | _ :: _ => botI P

/-- The last block, in `U`, with `g0` the left gap of `U`'s first block. -/
def cU (g0 : Nat) : List Blk → Int
  | [] => 0
  | [(n, h)] => if h % 2 = 0 ∧ n = 1 ∧ g0 = 3 then 2 else 0
  | (_, h) :: b :: U => cU h (b :: U)

/-- The last block, in `P` (the top of `P`, when `U` is empty). -/
def cP : List Blk → Int
  | [] => 0
  | (n, g) :: P =>
    if (ty P + g) % 2 = 1 then (if 2 ≤ n then -4 else if 4 ≤ g then -2 else 0)
    else (if n = 1 then -2 else 0)

def cB (g0 : Nat) (P U : List Blk) : Int :=
  match U with
  | [] => cP P
  | _ :: _ => cU g0 U

def Φ (d : Nat) (P : List Blk) (e : Nat) (U : List Blk) : Int :=
  iF P U + sP P + sU U + cB (d + e) P U

def Ψ (τ : Nat) (P : List Blk) (e : Nat) (U : List Blk) : Int :=
  iD P U + sP P + sU U + (match U with | [] => cP P | _ :: _ => cU (τ + e - 2) U - 2)

/-- `2^a + 2^(a+1) + … + 2^(a+n-1)`. -/
def run (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 ^ a + run (a + 1) n

/-- The position of `P`'s first (innermost) wall, from the sea edge. -/
def hgt : List Blk → Nat
  | [] => 0
  | (n, g) :: P => hgt P + g + (n - 1)

def σP : List Blk → Nat
  | [] => 0
  | (n, g) :: P => σP P + run (hgt P + g) n

/-- `U`'s walls, its first wall at `b`. -/
def σU (b : Nat) : List Blk → Nat
  | [] => 0
  | (n, h) :: U => run b n + σU (b + (n - 1) + h) U

def σB (d : Nat) (P : List Blk) (e : Nat) (U : List Blk) : Nat := σP P + σU (hgt P + d + e) U
def σD (τ : Nat) (P : List Blk) (e : Nat) (U : List Blk) : Nat := σP P + σU (hgt P + τ + e) U

/-- At a left-sweep state: an odd `e` (a `11` wall first on the right) is at least 4 from `P`. -/
def J (d e : Nat) : Prop := e % 2 = 0 ∨ 4 ≤ d + e
def JD (τ e : Nat) : Prop := e % 2 = 0 ∨ 5 ≤ τ + e

theorem run_one (a : Nat) : run a 1 = 2 ^ a := by simp [run]

theorem run_add (a m k : Nat) : run a (m + k) = run a m + run (a + m) k := by
  induction m generalizing a with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.add_right_comm, run, run, ih (a + 1), Nat.add_assoc, Nat.add_comm 1 m, Nat.add_assoc]

theorem run_shift (a c n : Nat) : run (a + c) n = 2 ^ c * run a n := by
  induction n generalizing a with
  | zero => simp [run]
  | succ n ih =>
    rw [run, run, Nat.add_right_comm, ih (a + 1), Nat.pow_add, Nat.mul_add, Nat.mul_comm (2 ^ a)]

theorem run_pos (a n : Nat) (h : 1 ≤ n) : 1 ≤ run a n := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [run]; have := Nat.one_le_two_pow (n := a); omega

theorem run_lt_shift (a c n : Nat) (hc : 1 ≤ c) (hn : 1 ≤ n) : run a n < run (a + c) n := by
  rw [run_shift]
  have h1 := run_pos a n hn
  have h2 : 2 ≤ 2 ^ c := by
    obtain ⟨c, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := c); omega
  calc run a n < 2 * run a n := by omega
    _ ≤ 2 ^ c * run a n := Nat.mul_le_mul_right _ h2

theorem run_lt_len (a m n : Nat) (h : m < n) : run a m < run a n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
  rw [run_add]; have := run_pos (a + m) (k + 1) (by omega); omega

/-! ## Equations -/

@[simp] theorem ty_nil : ty [] = 0 := rfl
@[simp] theorem ty_cons (n g : Nat) (P : List Blk) : ty ((n, g) :: P) = ty P + g + 1 := rfl
@[simp] theorem sP_nil : sP [] = 0 := rfl
@[simp] theorem sP_cons (n g : Nat) (P : List Blk) : sP ((n, g) :: P) = 2 * n + 2 + sP P := rfl
@[simp] theorem sU_nil : sU [] = 0 := rfl
@[simp] theorem sU_cons (n h : Nat) (U : List Blk) :
    sU ((n, h) :: U) = 2 * n + (if (ty U + h) % 2 = 0 then 2 else 0) + sU U := rfl
@[simp] theorem botI_one (n g : Nat) : botI [(n, g)] = if g % 2 = 1 then 1 else 0 := rfl
@[simp] theorem botI_cons2 (a b : Blk) (P : List Blk) : botI (a :: b :: P) = botI (b :: P) := rfl
@[simp] theorem iF_cons (a : Blk) (P U : List Blk) : iF (a :: P) U = botI (a :: P) := rfl
@[simp] theorem iF_nil_nil : iF [] [] = 0 := rfl
@[simp] theorem iF_nil_cons (c : Blk) (U : List Blk) :
    iF [] (c :: U) = if ty (c :: U) % 2 = 0 then 1 else 0 := rfl
@[simp] theorem iD_cons (a : Blk) (P U : List Blk) : iD (a :: P) U = botI (a :: P) := rfl
@[simp] theorem iD_nil_nil : iD [] [] = 0 := rfl
@[simp] theorem iD_nil_cons (c : Blk) (U : List Blk) : iD [] (c :: U) = 1 := rfl
@[simp] theorem cU_nil (g0 : Nat) : cU g0 [] = 0 := rfl
@[simp] theorem cU_one (g0 n h : Nat) :
    cU g0 [(n, h)] = if h % 2 = 0 ∧ n = 1 ∧ g0 = 3 then 2 else 0 := rfl
@[simp] theorem cU_cons2 (g0 n h : Nat) (b : Blk) (U : List Blk) :
    cU g0 ((n, h) :: b :: U) = cU h (b :: U) := rfl
@[simp] theorem cP_nil : cP [] = 0 := rfl
@[simp] theorem cP_cons (n g : Nat) (P : List Blk) :
    cP ((n, g) :: P) = if (ty P + g) % 2 = 1 then (if 2 ≤ n then -4 else if 4 ≤ g then -2 else 0)
      else (if n = 1 then -2 else 0) := rfl
@[simp] theorem cB_nil (g0 : Nat) (P : List Blk) : cB g0 P [] = cP P := rfl
@[simp] theorem cB_cons (g0 : Nat) (P : List Blk) (c : Blk) (U : List Blk) :
    cB g0 P (c :: U) = cU g0 (c :: U) := rfl
@[simp] theorem hgt_nil : hgt [] = 0 := rfl
@[simp] theorem hgt_cons (n g : Nat) (P : List Blk) : hgt ((n, g) :: P) = hgt P + g + (n - 1) := rfl
@[simp] theorem σP_nil : σP [] = 0 := rfl
@[simp] theorem σP_cons (n g : Nat) (P : List Blk) : σP ((n, g) :: P) = σP P + run (hgt P + g) n := rfl
@[simp] theorem σU_nil (b : Nat) : σU b [] = 0 := rfl
@[simp] theorem σU_cons (b n h : Nat) (U : List Blk) :
    σU b ((n, h) :: U) = run b n + σU (b + (n - 1) + h) U := rfl

/-- The first gap is irrelevant once `U` has two blocks. -/
theorem cU_two (g0 g1 : Nat) (a b : Blk) (U : List Blk) : cU g0 (a :: b :: U) = cU g1 (a :: b :: U) := rfl

/-- A single `00` block, or a `11` block more than 3 from its left neighbour, costs nothing. -/
theorem cU_one_zero (g0 n h : Nat) (h' : h % 2 = 1 ∨ n ≠ 1 ∨ g0 ≠ 3) : cU g0 [(n, h)] = 0 := by
  rw [cU_one]; split
  · omega
  · rfl

theorem cU_le (g0 : Nat) : ∀ U : List Blk, cU g0 U ≤ 2
  | [] => by simp
  | [(n, h)] => by rw [cU_one]; split <;> omega
  | (_, h) :: b :: U => by rw [cU_cons2]; exact cU_le h (b :: U)

theorem cU_nonneg (g0 : Nat) : ∀ U : List Blk, 0 ≤ cU g0 U
  | [] => by simp
  | [(n, h)] => by rw [cU_one]; split <;> omega
  | (_, h) :: b :: U => by rw [cU_cons2]; exact cU_nonneg h (b :: U)

theorem cP_le (P : List Blk) : cP P ≤ 0 := by
  cases P with
  | nil => simp
  | cons a P => obtain ⟨n, g⟩ := a; rw [cP_cons]; (repeat' split) <;> omega

theorem botI_nonneg : ∀ P : List Blk, 0 ≤ botI P
  | [] => Int.le_refl _
  | [(n, g)] => by rw [botI_one]; split <;> omega
  | _ :: b :: P => by rw [botI_cons2]; exact botI_nonneg (b :: P)

theorem botI_le : ∀ P : List Blk, botI P ≤ 1
  | [] => by simp [botI]
  | [(n, g)] => by rw [botI_one]; split <;> omega
  | _ :: b :: P => by rw [botI_cons2]; exact botI_le (b :: P)

theorem sP_nonneg : ∀ P : List Blk, 0 ≤ sP P
  | [] => Int.le_refl _
  | (n, g) :: P => by rw [sP_cons]; have := sP_nonneg P; omega

theorem sU_nonneg : ∀ U : List Blk, 0 ≤ sU U
  | [] => Int.le_refl _
  | (n, h) :: U => by rw [sU_cons]; have := sU_nonneg U; split <;> omega

theorem iF_nonneg (P U : List Blk) : 0 ≤ iF P U := by
  cases P with
  | nil => cases U with
    | nil => simp
    | cons c U => rw [iF_nil_cons]; split <;> omega
  | cons a P => rw [iF_cons]; exact botI_nonneg _

/-- `Φ` is a natural number. -/
theorem Φ_nonneg (d : Nat) (P : List Blk) (e : Nat) (U : List Blk) (hP : good P) :
    0 ≤ Φ d P e U := by
  unfold Φ
  have h1 := iF_nonneg P U; have h2 := sP_nonneg P; have h3 := sU_nonneg U
  cases U with
  | cons c U => rw [cB_cons]; have := cU_nonneg (d + e) (c :: U); omega
  | nil =>
    rw [cB_nil]
    cases P with
    | nil => simp
    | cons a P =>
      obtain ⟨n, g⟩ := a
      have hn : 1 ≤ n := hP.1
      have := sP_nonneg P
      rw [sP_cons, cP_cons] at *; (repeat' split) <;> omega

/-- Split `if p ∧ q` into nested conditions, so that no negated conjunction reaches `omega`. -/
theorem ite_and' {α : Type} (p q : Prop) [Decidable p] [Decidable q] (a b : α) :
    (if p ∧ q then a else b) = if p then (if q then a else b) else b := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-! ## Cells of a block with a known type -/

theorem enc_blk (n g : Nat) (P : List Blk) (t : Nat) (ht : (ty P + g + 1) % 2 = t % 2) :
    enc ((n, g) :: P) = List.replicate (n - 1) (sym t) ++ alt t g ++ enc P := by
  show List.replicate (n - 1) (sym (ty P + g + 1)) ++ alt (ty P + g + 1) g ++ enc P = _
  rw [sym_eq ht, alt_eq ht]

theorem alt1_one : alt 1 1 = [1] := rfl
theorem alt0_one : alt 0 1 = [0] := rfl
@[simp] theorem alt_zero (t : Nat) : alt t 0 = [] := rfl

theorem rep_succ (k : Nat) (a : Sym) : List.replicate (k + 1) a = a :: List.replicate k a := rfl

/-! ## Left-sweep units -/

/-- LB1: a `11` singleton two cells left moves one cell left as `00`. -/
theorem sim_lb1 (g e : Nat) (P U : List Blk) (hg : 2 ≤ g) (hP : (ty P + g) % 2 = 0)
    (he : e % 2 = ty U % 2) (h : Bst (g - 1) P 0 ((1, e + 3) :: U)) : Bst 2 ((1, g) :: P) e U := by
  obtain ⟨g, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
  unfold Bst at h ⊢
  rw [enc_blk 1 (g + 2) P 1 (by omega)]
  rw [enc_blk 1 (e + 3) U 0 (by omega), show g + 2 - 1 - 1 = g by omega] at h
  simp only [show 2 - 1 = 1 from rfl, alt1_two, alt0_succ, alt1_succ, Nat.sub_self,
    List.replicate, List.nil_append, List.cons_append, alt_zero] at h ⊢
  exact lb1 _ _ rfl h

/-- LC1 onto the sea edge: the edge is jumped and becomes `U`'s first wall. -/
theorem sim_lc1s (e : Nat) (U : List Blk) (he : e % 2 = ty U % 2)
    (h : Bst 1 [] 0 ((1, 2) :: (1, e + 2) :: U)) : Bst 1 [(1, 3)] e U := by
  unfold Bst at h ⊢
  rw [enc_blk 1 3 [] 0 rfl]
  rw [enc_blk 1 2 ((1, e + 2) :: U) 0 (by simp; omega), enc_blk 1 (e + 2) U 1 (by omega)] at h
  simp only [Nat.sub_self, alt_zero, alt0_succ, alt1_succ, List.replicate, List.nil_append,
    List.cons_append] at h ⊢
  exact lc1 [] _ rfl h

/-- LC1 onto a block of two or more walls: its first wall is jumped. -/
theorem sim_lc1b (n g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 0) (he : e % 2 = ty U % 2)
    (h : Bst 1 ((n + 1, g) :: P) 0 ((1, 2) :: (1, e + 2) :: U)) :
    Bst 1 ((1, 3) :: (n + 2, g) :: P) e U := by
  unfold Bst at h ⊢
  rw [enc_blk 1 3 _ 0 (by simp; omega), enc_blk (n + 2) g P 0 (by omega)]
  rw [enc_blk (n + 1) g P 0 (by omega), enc_blk 1 2 ((1, e + 2) :: U) 0 (by simp; omega),
    enc_blk 1 (e + 2) U 1 (by omega)] at h
  simp only [Nat.sub_self, alt_zero, alt0_succ, alt1_succ, List.replicate, List.nil_append,
    List.cons_append, Nat.add_sub_cancel, sym_zero] at h ⊢
  exact lc1 _ _ rfl h

/-- LC1 onto a singleton: the singleton is jumped. -/
theorem sim_lc1 (g e : Nat) (P U : List Blk) (hg : 2 ≤ g) (hP : (ty P + g + 1) % 2 = 0)
    (he : e % 2 = ty U % 2) (h : Bst g P 0 ((1, 2) :: (1, e + 2) :: U)) :
    Bst 1 ((1, 3) :: (1, g) :: P) e U := by
  obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  unfold Bst at h ⊢
  rw [enc_blk 1 3 _ 0 (by simp; omega), enc_blk 1 (g + 1) P 0 (by omega)]
  rw [enc_blk 1 2 ((1, e + 2) :: U) 0 (by simp; omega), enc_blk 1 (e + 2) U 1 (by omega)] at h
  simp only [Nat.sub_self, alt_zero, alt0_succ, alt1_succ, List.replicate, List.nil_append,
    List.cons_append, Nat.add_sub_cancel] at h ⊢
  exact lc1 _ _ rfl h

/-! ## Turns -/

theorem sim_lb0_4 (n g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 1)
    (h : Dst 5 ((n + 1, g) :: P) e U) : Bst 2 ((n + 4, g) :: P) e U := by
  unfold Bst Dst at *
  rw [enc_blk (n + 4) g P 1 hP]
  rw [enc_blk (n + 1) g P 1 hP] at h
  simp only [show 2 - 1 = 1 from rfl, show 5 - 1 = 4 from rfl, Nat.add_sub_cancel, alt_zero,
    alt0_succ, alt1_succ, rep_succ, List.nil_append, List.cons_append, sym_one,
    show n + 4 - 1 = n + 3 from rfl] at h ⊢
  exact lb0 _ _ h

theorem sim_lb0_3 (g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 1)
    (h : Dst (4 + g) P e U) : Bst 2 ((3, g) :: P) e U := by
  unfold Bst Dst at *
  rw [enc_blk 3 g P 1 hP]
  rw [show 4 + g - 1 = g + 3 by omega] at h
  simp only [show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl, alt_zero, alt0_succ, alt1_succ,
    rep_succ, List.replicate, List.nil_append, List.cons_append, sym_one] at h ⊢
  exact lb0 _ _ h

theorem sim_lb0_2 (g e : Nat) (P U : List Blk) (hP : (ty P + g + 4) % 2 = 1)
    (h : Dst 4 ((1, g + 2) :: P) e U) : Bst 2 ((2, g + 3) :: P) e U := by
  unfold Bst Dst at *
  rw [enc_blk 2 (g + 3) P 1 (by omega)]
  rw [enc_blk 1 (g + 2) P 0 (by omega)] at h
  simp only [show 2 - 1 = 1 from rfl, show 4 - 1 = 3 from rfl, Nat.sub_self, alt_zero, alt0_succ,
    alt1_succ, rep_succ, List.replicate, List.nil_append, List.cons_append, sym_one] at h ⊢
  exact lb0 _ _ h

theorem sim_lb0_2m (n g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 0)
    (h : Dst 4 ((n + 2, g) :: P) e U) : Bst 2 ((2, 2) :: (n + 1, g) :: P) e U := by
  unfold Bst Dst at *
  rw [enc_blk 2 2 _ 1 (by simp; omega), enc_blk (n + 1) g P 0 hP]
  rw [enc_blk (n + 2) g P 0 hP] at h
  simp only [show 2 - 1 = 1 from rfl, show 4 - 1 = 3 from rfl, Nat.add_sub_cancel, alt_zero,
    alt0_succ, alt1_succ, rep_succ, List.replicate, List.nil_append, List.cons_append, sym_one,
    sym_zero] at h ⊢
  exact lb0 _ _ h

theorem sim_lb0_2s (e : Nat) (U : List Blk) (h : Dst 4 [] e U) : Bst 2 [(2, 2)] e U := by
  unfold Bst Dst at *
  rw [enc_blk 2 2 [] 1 rfl]
  simp only [show 2 - 1 = 1 from rfl, show 4 - 1 = 3 from rfl, alt_zero, alt0_succ, alt1_succ,
    rep_succ, List.replicate, List.nil_append, List.cons_append, sym_one, enc, List.append_nil] at h ⊢
  apply lb0
  exact G_same h (same_left [0, 1, 0] _ _ 1).symm

theorem sim_lc0_4 (n g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 0)
    (h : Dst 4 ((n + 1, g) :: P) e U) : Bst 1 ((n + 4, g) :: P) e U := by
  unfold Bst Dst at *
  rw [enc_blk (n + 4) g P 0 hP]
  rw [enc_blk (n + 1) g P 0 hP] at h
  simp only [Nat.sub_self, show 4 - 1 = 3 from rfl, Nat.add_sub_cancel, alt_zero, alt0_succ,
    alt1_succ, rep_succ, List.nil_append, List.cons_append, sym_zero,
    show n + 4 - 1 = n + 3 from rfl] at h ⊢
  exact lc0 _ _ rfl rfl h

theorem sim_lc0_3 (g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 0)
    (h : Dst (3 + g) P e U) : Bst 1 ((3, g) :: P) e U := by
  unfold Bst Dst at *
  rw [enc_blk 3 g P 0 hP]
  rw [show 3 + g - 1 = g + 2 by omega] at h
  simp only [Nat.sub_self, show 3 - 1 = 2 from rfl, alt_zero, alt0_succ, alt1_succ, rep_succ,
    List.replicate, List.nil_append, List.cons_append, sym_zero] at h ⊢
  exact lc0 _ _ rfl rfl h

theorem sim_lc0_2 (g e : Nat) (P U : List Blk) (hP : (ty P + g + 4) % 2 = 0)
    (h : Dst 3 ((1, g + 2) :: P) e U) : Bst 1 ((2, g + 3) :: P) e U := by
  unfold Bst Dst at *
  rw [enc_blk 2 (g + 3) P 0 (by omega)]
  rw [enc_blk 1 (g + 2) P 1 (by omega)] at h
  simp only [Nat.sub_self, show 3 - 1 = 2 from rfl, show 2 - 1 = 1 from rfl, alt_zero, alt0_succ,
    alt1_succ, rep_succ, List.replicate, List.nil_append, List.cons_append, sym_zero] at h ⊢
  exact lc0 _ _ rfl rfl h

theorem sim_lc0_2m (n g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 1)
    (h : Dst 3 ((n + 2, g) :: P) e U) : Bst 1 ((2, 2) :: (n + 1, g) :: P) e U := by
  unfold Bst Dst at *
  rw [enc_blk 2 2 _ 0 (by simp; omega), enc_blk (n + 1) g P 1 hP]
  rw [enc_blk (n + 2) g P 1 hP] at h
  simp only [Nat.sub_self, show 3 - 1 = 2 from rfl, show 2 - 1 = 1 from rfl, Nat.add_sub_cancel,
    alt_zero, alt0_succ, alt1_succ, rep_succ, List.replicate, List.nil_append, List.cons_append,
    sym_zero, sym_one] at h ⊢
  exact lc0 _ _ rfl rfl h

theorem sim_sea (e : Nat) (U : List Blk) (h : Dst 4 [] e U) : Bst 1 [] e U := by
  unfold Bst Dst at *
  simp only [Nat.sub_self, show 4 - 1 = 3 from rfl, alt_zero, alt0_succ, alt1_succ, enc,
    List.append_nil, List.cons_append] at h ⊢
  apply lc0 [] _ rfl rfl
  exact G_same h (same_left [0, 1] _ _ 1)

theorem sim_lc1s_6 (g e : Nat) (P U : List Blk) (hP : (ty P + g + 7) % 2 = 0)
    (h : Dst 4 ((2, g + 2) :: P) e U) : Bst 1 ((1, g + 6) :: P) e U := by
  unfold Bst Dst at *
  rw [enc_blk 1 (g + 6) P 0 hP]
  rw [enc_blk 2 (g + 2) P 0 (by omega)] at h
  simp only [Nat.sub_self, show 4 - 1 = 3 from rfl, show 2 - 1 = 1 from rfl, alt_zero, alt0_succ,
    alt1_succ, rep_succ, List.replicate, List.nil_append, List.cons_append, sym_zero] at h ⊢
  exact lc1s _ _ (dpass _ _ h)

theorem sim_lc1s_5m (n g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 0)
    (h : Dst 4 ((n + 3, g) :: P) e U) : Bst 1 ((1, 5) :: (n + 1, g) :: P) e U := by
  unfold Bst Dst at *
  rw [enc_blk 1 5 _ 0 (by simp; omega), enc_blk (n + 1) g P 0 hP]
  rw [enc_blk (n + 3) g P 0 hP] at h
  simp only [Nat.sub_self, show 4 - 1 = 3 from rfl, Nat.add_sub_cancel, alt_zero, alt0_succ,
    alt1_succ, rep_succ, List.replicate, List.nil_append, List.cons_append, sym_zero,
    show n + 3 - 1 = n + 2 from rfl] at h ⊢
  exact lc1s _ _ (dpass _ _ h)

theorem sim_lc1s_5s (e : Nat) (U : List Blk) (h : Dst 4 [] e U) : Bst 1 [(1, 5)] e U := by
  unfold Bst Dst at *
  rw [enc_blk 1 5 [] 0 rfl]
  simp only [Nat.sub_self, show 4 - 1 = 3 from rfl, alt_zero, alt0_succ, alt1_succ, enc,
    List.replicate, List.nil_append, List.append_nil, List.cons_append] at h ⊢
  apply lc1s; apply dpass
  exact G_same h (same_left [0, 1, 0] _ _ 2).symm

theorem sim_lc1s_4a (n g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 1)
    (h : Dst 4 ((1, 2) :: (n + 1, g) :: P) e U) : Bst 1 ((1, 4) :: (n + 2, g) :: P) e U := by
  unfold Bst Dst at *
  rw [enc_blk 1 4 _ 0 (by simp; omega), enc_blk (n + 2) g P 1 hP]
  rw [enc_blk 1 2 _ 0 (by simp; omega), enc_blk (n + 1) g P 1 hP] at h
  simp only [Nat.sub_self, show 4 - 1 = 3 from rfl, Nat.add_sub_cancel, alt_zero, alt0_succ,
    alt1_succ, List.replicate, List.nil_append, List.cons_append, sym_one] at h ⊢
  exact lc1s _ _ (dpass _ _ h)

theorem sim_lc1s_4b (g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 1)
    (h : Dst 4 ((1, g + 1) :: P) e U) : Bst 1 ((1, 4) :: (1, g) :: P) e U := by
  unfold Bst Dst at *
  rw [enc_blk 1 4 _ 0 (by simp; omega), enc_blk 1 g P 1 hP]
  rw [enc_blk 1 (g + 1) P 0 (by omega)] at h
  simp only [Nat.sub_self, show 4 - 1 = 3 from rfl, alt_zero, alt0_succ, alt1_succ,
    List.replicate, List.nil_append, List.cons_append] at h ⊢
  exact lc1s _ _ (dpass _ _ h)

theorem sim_halt (n g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 1) (hn : 1 ≤ n)
    (hg : 1 ≤ g) : Bst 1 ((1, 2) :: (n, g) :: P) e U := by
  unfold Bst
  rw [enc_blk 1 2 _ 0 (by simp; omega), enc_blk n g P 1 hP]
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  cases n with
  | zero =>
    simp only [Nat.sub_self, alt_zero, alt0_succ, alt1_succ, List.replicate, List.nil_append,
      List.cons_append]
    exact bhalt _ _
  | succ n =>
    simp only [Nat.sub_self, Nat.add_sub_cancel, alt_zero, alt0_succ, alt1_succ, rep_succ,
      List.nil_append, List.cons_append, sym_one]
    exact bhalt _ _

/-! ## Right sweeps -/

theorem bleft (τ : Nat) (Pm : List Blk) (hτ : 1 ≤ τ) :
    (1 : Sym) :: (alt 0 (τ - 1) ++ enc Pm) = alt 1 (τ + 1 - 1) ++ enc Pm := by
  obtain ⟨τ, rfl⟩ : ∃ k, τ = k + 1 := ⟨τ - 1, by omega⟩
  simp [alt1_succ]

theorem sim_r1_nil (τ : Nat) (Pm : List Blk) (hτ : 1 ≤ τ) (h : Bst (τ + 1) Pm 0 []) :
    Dst τ Pm 0 [] := by
  unfold Bst Dst at *
  apply r1 _ _ rfl rfl
  rw [bleft τ Pm hτ]; simpa [enc, alt0_succ] using h

theorem sim_r1_big (τ n h : Nat) (Pm U : List Blk) (hτ : 1 ≤ τ) (hU : (ty U + h + 1) % 2 = 0)
    (H : Bst (τ + 1) Pm 0 ((n + 1, h) :: U)) : Dst τ Pm 0 ((n + 2, h) :: U) := by
  unfold Bst Dst at *
  rw [enc_blk (n + 2) h U 0 hU]
  rw [enc_blk (n + 1) h U 0 hU] at H
  apply r1 _ _ rfl rfl
  rw [bleft τ Pm hτ]
  simpa [rep_succ, alt0_succ] using H

theorem sim_r1_one (τ h : Nat) (Pm U : List Blk) (hτ : 1 ≤ τ) (hU : (ty U + h + 1) % 2 = 0)
    (hh : 1 ≤ h) (H : Bst (τ + 1) Pm (h - 1) U) : Dst τ Pm 0 ((1, h) :: U) := by
  obtain ⟨h, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  unfold Bst Dst at *
  rw [enc_blk 1 (h + 1) U 0 hU]
  apply r1 _ _ rfl rfl
  rw [bleft τ Pm hτ]
  simpa [alt0_succ] using H

theorem dbounces (L w : List Sym) : ∀ k, Dr (0 :: 1 :: (List.replicate k 0 ++ L)) w →
    Dr (0 :: 1 :: L) (List.replicate k 1 ++ w)
  | 0, h => h
  | k + 1, h => by
    rw [rep_succ, List.cons_append]
    apply dbounce
    apply dbounces (0 :: L) w k
    simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using h

theorem sim_cross (τ n h : Nat) (Pm U : List Blk) (hτ : 2 ≤ τ) (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hP : τ % 2 = ty Pm % 2) (hU : (ty U + h + 1) % 2 = 1)
    (H : Dst 4 ((n, τ - 1) :: Pm) (h - 2) U) : Dst τ Pm 1 ((n, h) :: U) := by
  obtain ⟨h, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
  obtain ⟨τ, rfl⟩ : ∃ k, τ = k + 1 := ⟨τ - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold Dst at *
  rw [enc_blk (n + 1) (h + 2) U 1 hU]
  rw [enc_blk (n + 1) (τ + 1 - 1) Pm 0 (by omega)] at H
  simp only [Nat.add_sub_cancel, show 4 - 1 = 3 from rfl, alt_zero, alt0_succ, alt1_succ,
    List.nil_append, List.cons_append, List.append_assoc, sym_one, sym_zero] at H ⊢
  apply dpass
  apply dbounces _ _ n
  apply dbounce
  simpa [List.append_assoc] using H

/-! ## Units: the measure falls -/

theorem two_pow_le_add (a : Nat) : ∀ k, 2 ^ a ≤ 2 ^ (a + k)
  | 0 => Nat.le_refl _
  | k + 1 => by
    rw [← Nat.add_assoc, Nat.pow_succ]; have := two_pow_le_add a k; omega

theorem two_pow_lt {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k + 1 := ⟨b - a - 1, by omega⟩
  rw [Nat.pow_succ]; have := two_pow_le_add a k; have := Nat.one_le_two_pow (n := a); omega

/-- Unfold the measures at known list shapes and close by cases. -/
macro "meas_tac" : tactic => `(tactic| (
  simp (config := { decide := true }) only [Φ, Ψ, cB_nil, cB_cons, sP_cons, sP_nil, sU_cons,
    sU_nil, iF_cons, iF_nil_nil, iF_nil_cons, iD_cons, iD_nil_nil, iD_nil_cons, botI_one,
    botI_cons2, cU_one, cU_cons2, cU_nil, cP_cons, cP_nil, ty_cons, ty_nil, J, JD, true_and,
    and_true, false_and, and_false, false_or, or_false, true_or, or_true, not_true, not_false_eq_true,
    ite_true, ite_false, Nat.zero_add, Nat.add_zero, ite_and'] at *
  repeat' split
  all_goals first | omega | contradiction))

theorem phi_lb1 (g e : Nat) (P U : List Blk) (hP : (ty P + g) % 2 = 0) (he : e % 2 = ty U % 2)
    (_hJ : J 2 e) (hne : P ≠ [] ∨ U ≠ []) :
    Φ (g - 1) P 0 ((1, e + 3) :: U) ≤ Φ 2 ((1, g) :: P) e U := by
  rcases P with _ | ⟨⟨n0, g0⟩, P⟩ <;> rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  · exact absurd hne (by simp)
  all_goals clear hne
  all_goals meas_tac

theorem phi_lc1b (n g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 0)
    (he : e % 2 = ty U % 2) (_hJ : J 1 e) :
    Φ 1 ((n + 1, g) :: P) 0 ((1, 2) :: (1, e + 2) :: U) ≤ Φ 1 ((1, 3) :: (n + 2, g) :: P) e U := by
  rcases P with _ | ⟨⟨n0, g0⟩, P⟩ <;> rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  all_goals meas_tac

theorem phi_lc1 (g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 0)
    (he : e % 2 = ty U % 2) (_hJ : J 1 e) :
    Φ g P 0 ((1, 2) :: (1, e + 2) :: U) ≤ Φ 1 ((1, 3) :: (1, g) :: P) e U := by
  rcases P with _ | ⟨⟨n0, g0⟩, P⟩ <;> rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  all_goals meas_tac

theorem phi_lc1s (e : Nat) (U : List Blk) (he : e % 2 = ty U % 2) (_hJ : J 1 e) :
    Φ 5 [] 1 ((1, e + 2) :: U) < Φ 1 [(1, 3)] e U := by
  rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  all_goals meas_tac

/-! ## Turns: `Ψ` of the right-sweep state is at most `Φ` -/

theorem psi_lb0_4 (n g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 1)
    (he : e % 2 = ty U % 2) (_hJ : J 2 e) : Ψ 5 ((n + 1, g) :: P) e U ≤ Φ 2 ((n + 4, g) :: P) e U := by
  rcases P with _ | ⟨⟨n0, g0⟩, P⟩ <;> rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  all_goals meas_tac

theorem psi_lb0_3 (g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 1)
    (he : e % 2 = ty U % 2) (_hJ : J 2 e) (_hg : 2 ≤ g) : Ψ (4 + g) P e U ≤ Φ 2 ((3, g) :: P) e U := by
  rcases P with _ | ⟨⟨n0, g0⟩, P⟩ <;> rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  all_goals meas_tac

theorem psi_lb0_2 (g e : Nat) (P U : List Blk) (hP : (ty P + g + 4) % 2 = 1)
    (he : e % 2 = ty U % 2) (_hJ : J 2 e) : Ψ 4 ((1, g + 2) :: P) e U ≤ Φ 2 ((2, g + 3) :: P) e U := by
  rcases P with _ | ⟨⟨n0, g0⟩, P⟩ <;> rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  all_goals meas_tac

theorem psi_lb0_2m (n g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 0)
    (he : e % 2 = ty U % 2) (_hJ : J 2 e) :
    Ψ 4 ((n + 2, g) :: P) e U ≤ Φ 2 ((2, 2) :: (n + 1, g) :: P) e U := by
  rcases P with _ | ⟨⟨n0, g0⟩, P⟩ <;> rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  all_goals meas_tac

theorem psi_lb0_2s (e : Nat) (U : List Blk) (he : e % 2 = ty U % 2) (_hJ : J 2 e) :
    Ψ 4 [] e U ≤ Φ 2 [(2, 2)] e U := by
  rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  all_goals meas_tac

theorem psi_lc0_4 (n g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 0)
    (he : e % 2 = ty U % 2) (_hJ : J 1 e) : Ψ 4 ((n + 1, g) :: P) e U ≤ Φ 1 ((n + 4, g) :: P) e U := by
  rcases P with _ | ⟨⟨n0, g0⟩, P⟩ <;> rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  all_goals meas_tac

theorem psi_lc0_3 (g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 0)
    (he : e % 2 = ty U % 2) (_hJ : J 1 e) (_hg : 2 ≤ g) : Ψ (3 + g) P e U ≤ Φ 1 ((3, g) :: P) e U := by
  rcases P with _ | ⟨⟨n0, g0⟩, P⟩ <;> rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  all_goals meas_tac

theorem psi_lc0_2 (g e : Nat) (P U : List Blk) (hP : (ty P + g + 4) % 2 = 0)
    (he : e % 2 = ty U % 2) (_hJ : J 1 e) : Ψ 3 ((1, g + 2) :: P) e U ≤ Φ 1 ((2, g + 3) :: P) e U := by
  rcases P with _ | ⟨⟨n0, g0⟩, P⟩ <;> rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  all_goals meas_tac

theorem psi_lc0_2m (n g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 1)
    (he : e % 2 = ty U % 2) (_hJ : J 1 e) :
    Ψ 3 ((n + 2, g) :: P) e U ≤ Φ 1 ((2, 2) :: (n + 1, g) :: P) e U := by
  rcases P with _ | ⟨⟨n0, g0⟩, P⟩ <;> rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  all_goals meas_tac

theorem psi_sea (e : Nat) (U : List Blk) (he : e % 2 = ty U % 2) (_hJ : J 1 e) (hU : U ≠ []) :
    Ψ 4 [] e U + 1 ≤ Φ 1 [] e U := by
  rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  · exact absurd rfl hU
  all_goals clear hU
  all_goals meas_tac

theorem psi_lc1s_6 (g e : Nat) (P U : List Blk) (hP : (ty P + g + 7) % 2 = 0)
    (he : e % 2 = ty U % 2) (_hJ : J 1 e) : Ψ 4 ((2, g + 2) :: P) e U ≤ Φ 1 ((1, g + 6) :: P) e U := by
  rcases P with _ | ⟨⟨n0, g0⟩, P⟩ <;> rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  all_goals meas_tac

theorem psi_lc1s_5m (n g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 0)
    (he : e % 2 = ty U % 2) (_hJ : J 1 e) :
    Ψ 4 ((n + 3, g) :: P) e U ≤ Φ 1 ((1, 5) :: (n + 1, g) :: P) e U := by
  rcases P with _ | ⟨⟨n0, g0⟩, P⟩ <;> rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  all_goals meas_tac

theorem psi_lc1s_5s (e : Nat) (U : List Blk) (he : e % 2 = ty U % 2) (_hJ : J 1 e) :
    Ψ 4 [] e U ≤ Φ 1 [(1, 5)] e U := by
  rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  all_goals meas_tac

theorem psi_lc1s_4a (n g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 1)
    (he : e % 2 = ty U % 2) (_hJ : J 1 e) :
    Ψ 4 ((1, 2) :: (n + 1, g) :: P) e U ≤ Φ 1 ((1, 4) :: (n + 2, g) :: P) e U := by
  rcases P with _ | ⟨⟨n0, g0⟩, P⟩ <;> rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  all_goals meas_tac

theorem psi_lc1s_4b (g e : Nat) (P U : List Blk) (hP : (ty P + g + 1) % 2 = 1)
    (he : e % 2 = ty U % 2) (_hJ : J 1 e) :
    Ψ 4 ((1, g + 1) :: P) e U ≤ Φ 1 ((1, 4) :: (1, g) :: P) e U := by
  rcases P with _ | ⟨⟨n0, g0⟩, P⟩ <;> rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  all_goals meas_tac

/-! ## Right sweeps -/

theorem psi_cross (τ n h : Nat) (Pm U : List Blk) (hτ : 3 ≤ τ) (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hP : τ % 2 = ty Pm % 2) (hU : (ty U + h + 1) % 2 = 1) (_hJ : JD τ 1) :
    Ψ 4 ((n, τ - 1) :: Pm) (h - 2) U ≤ Ψ τ Pm 1 ((n, h) :: U) := by
  rcases Pm with _ | ⟨⟨n0, g0⟩, Pm⟩ <;> rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  all_goals meas_tac

theorem phi_r1_nil (τ : Nat) (Pm : List Blk) : Φ (τ + 1) Pm 0 [] ≤ Ψ τ Pm 0 [] := by
  rcases Pm with _ | ⟨⟨n0, g0⟩, Pm⟩
  all_goals meas_tac

theorem phi_r1_big (τ n h : Nat) (Pm U : List Blk) (hU : (ty U + h + 1) % 2 = 0) :
    Φ (τ + 1) Pm 0 ((n + 1, h) :: U) ≤ Ψ τ Pm 0 ((n + 2, h) :: U) := by
  rcases Pm with _ | ⟨⟨n0, g0⟩, Pm⟩ <;> rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  all_goals meas_tac

theorem phi_r1_one (τ h : Nat) (Pm U : List Blk) (hτ : 3 ≤ τ) (_hh : 2 ≤ h)
    (hU : (ty U + h + 1) % 2 = 0) :
    Φ (τ + 1) Pm (h - 1) U ≤ Ψ τ Pm 0 ((1, h) :: U) := by
  rcases Pm with _ | ⟨⟨n0, g0⟩, Pm⟩ <;> rcases U with _ | ⟨⟨n1, h1⟩, _ | ⟨⟨n2, h2⟩, U⟩⟩
  all_goals meas_tac

/-! ## `σ` falls at every unit, turn and crossing -/

theorem run_zero (a : Nat) : run a 0 = 0 := rfl
theorem run_succ' (a n : Nat) : run a (n + 1) = run a n + 2 ^ (a + n) := by
  rw [run_add, run_one]

theorem run_mono (a b n : Nat) (h : a ≤ b) : run a n ≤ run b n := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  rw [run_shift]
  have := Nat.one_le_two_pow (n := k)
  exact Nat.le_mul_of_pos_left _ this

theorem σU_mono : ∀ (U : List Blk) (a b : Nat), a ≤ b → σU a U ≤ σU b U
  | [] => fun _ _ _ => Nat.le_refl _
  | (n, h) :: U => fun a b hab => by
    rw [σU_cons, σU_cons]
    have := run_mono a b n hab
    have := σU_mono U (a + (n - 1) + h) (b + (n - 1) + h) (by omega)
    omega

/-- Normalise `σ` at known list shapes to a linear combination of powers of two. -/
macro "sig_tac" : tactic => `(tactic| (
  simp +arith only [σB, σD, σP_cons, σP_nil, σU_cons, σU_nil, hgt_cons, hgt_nil, run_succ',
    run_zero, Nat.sub_self, Nat.reduceSubDiff, Nat.add_zero, Nat.zero_add, Nat.pow_succ,
    Nat.add_sub_cancel]))

theorem sig_lb1 (g e : Nat) (P U : List Blk) :
    σB (g + 1) P 0 ((1, e + 3) :: U) < σB 2 ((1, g + 2) :: P) e U := by
  have key : σB (g + 1) P 0 ((1, e + 3) :: U) + 2 ^ (hgt P + g) * 2 = σB 2 ((1, g + 2) :: P) e U := by
    sig_tac
  have := Nat.one_le_two_pow (n := hgt P + g); omega

theorem sig_lc1b (n g e : Nat) (P U : List Blk) :
    σB 1 ((n + 1, g) :: P) 0 ((1, 2) :: (1, e + 2) :: U) < σB 1 ((1, 3) :: (n + 2, g) :: P) e U := by
  have key : σB 1 ((n + 1, g) :: P) 0 ((1, 2) :: (1, e + 2) :: U) + 2 ^ (hgt P + g + n) * 8 =
      σB 1 ((1, 3) :: (n + 2, g) :: P) e U := by
    sig_tac
  have := Nat.one_le_two_pow (n := hgt P + g + n); omega

theorem sig_lc1 (g e : Nat) (P U : List Blk) :
    σB g P 0 ((1, 2) :: (1, e + 2) :: U) < σB 1 ((1, 3) :: (1, g) :: P) e U := by
  have key : σB g P 0 ((1, 2) :: (1, e + 2) :: U) + 2 ^ (hgt P + g) * 4 =
      σB 1 ((1, 3) :: (1, g) :: P) e U := by
    sig_tac
  have := Nat.one_le_two_pow (n := hgt P + g); omega

theorem sig_lb0_4 (n g e : Nat) (P U : List Blk) :
    σD 5 ((n + 1, g) :: P) e U < σB 2 ((n + 4, g) :: P) e U := by
  have key : σD 5 ((n + 1, g) :: P) e U + 2 ^ (hgt P + g + n) * 14 = σB 2 ((n + 4, g) :: P) e U := by
    sig_tac
  have := Nat.one_le_two_pow (n := hgt P + g + n); omega

theorem sig_lb0_3 (g e : Nat) (P U : List Blk) : σD (4 + g) P e U < σB 2 ((3, g) :: P) e U := by
  have key : σD (4 + g) P e U + 2 ^ (hgt P + g) * 7 = σB 2 ((3, g) :: P) e U := by sig_tac
  have := Nat.one_le_two_pow (n := hgt P + g); omega

theorem sig_lb0_2 (g e : Nat) (P U : List Blk) :
    σD 4 ((1, g + 2) :: P) e U < σB 2 ((2, g + 3) :: P) e U := by
  have key : σD 4 ((1, g + 2) :: P) e U + 2 ^ (hgt P + g) * 20 = σB 2 ((2, g + 3) :: P) e U := by
    sig_tac
  have := Nat.one_le_two_pow (n := hgt P + g); omega

theorem sig_lb0_2m (n g e : Nat) (P U : List Blk) :
    σD 4 ((n + 2, g) :: P) e U < σB 2 ((2, 2) :: (n + 1, g) :: P) e U := by
  have key : σD 4 ((n + 2, g) :: P) e U + 2 ^ (hgt P + g + n) * 10 =
      σB 2 ((2, 2) :: (n + 1, g) :: P) e U := by
    sig_tac
  have := Nat.one_le_two_pow (n := hgt P + g + n); omega

theorem sig_lb0_2s (e : Nat) (U : List Blk) : σD 4 [] e U < σB 2 [(2, 2)] e U := by
  have h1 := σU_mono U (4 + e) (5 + e) (by omega)
  simp only [σB, σD, σP_cons, σP_nil, hgt_cons, hgt_nil] at h1 ⊢
  rw [show 0 + 2 + (2 - 1) + 2 + e = 5 + e by omega, show 0 + 4 + e = 4 + e by omega]
  have : 1 ≤ run (0 + 2) 2 := run_pos _ _ (by decide)
  omega

theorem sig_lc0_4 (n g e : Nat) (P U : List Blk) :
    σD 4 ((n + 1, g) :: P) e U < σB 1 ((n + 4, g) :: P) e U := by
  have key : σD 4 ((n + 1, g) :: P) e U + 2 ^ (hgt P + g + n) * 14 = σB 1 ((n + 4, g) :: P) e U := by
    sig_tac
  have := Nat.one_le_two_pow (n := hgt P + g + n); omega

theorem sig_lc0_3 (g e : Nat) (P U : List Blk) : σD (3 + g) P e U < σB 1 ((3, g) :: P) e U := by
  have key : σD (3 + g) P e U + 2 ^ (hgt P + g) * 7 = σB 1 ((3, g) :: P) e U := by sig_tac
  have := Nat.one_le_two_pow (n := hgt P + g); omega

theorem sig_lc0_2 (g e : Nat) (P U : List Blk) :
    σD 3 ((1, g + 2) :: P) e U < σB 1 ((2, g + 3) :: P) e U := by
  have key : σD 3 ((1, g + 2) :: P) e U + 2 ^ (hgt P + g) * 20 = σB 1 ((2, g + 3) :: P) e U := by
    sig_tac
  have := Nat.one_le_two_pow (n := hgt P + g); omega

theorem sig_lc0_2m (n g e : Nat) (P U : List Blk) :
    σD 3 ((n + 2, g) :: P) e U < σB 1 ((2, 2) :: (n + 1, g) :: P) e U := by
  have key : σD 3 ((n + 2, g) :: P) e U + 2 ^ (hgt P + g + n) * 10 =
      σB 1 ((2, 2) :: (n + 1, g) :: P) e U := by
    sig_tac
  have := Nat.one_le_two_pow (n := hgt P + g + n); omega

theorem sig_lc1s_6 (g e : Nat) (P U : List Blk) :
    σD 4 ((2, g + 2) :: P) e U < σB 1 ((1, g + 6) :: P) e U := by
  have key : σD 4 ((2, g + 2) :: P) e U + 2 ^ (hgt P + g) * 52 = σB 1 ((1, g + 6) :: P) e U := by
    sig_tac
  have := Nat.one_le_two_pow (n := hgt P + g); omega

theorem sig_lc1s_5m (n g e : Nat) (P U : List Blk) :
    σD 4 ((n + 3, g) :: P) e U < σB 1 ((1, 5) :: (n + 1, g) :: P) e U := by
  have key : σD 4 ((n + 3, g) :: P) e U + 2 ^ (hgt P + g + n) * 26 =
      σB 1 ((1, 5) :: (n + 1, g) :: P) e U := by
    sig_tac
  have := Nat.one_le_two_pow (n := hgt P + g + n); omega

theorem sig_lc1s_5s (e : Nat) (U : List Blk) : σD 4 [] e U < σB 1 [(1, 5)] e U := by
  have h1 := σU_mono U (4 + e) (6 + e) (by omega)
  simp only [σB, σD, σP_cons, σP_nil, hgt_cons, hgt_nil] at h1 ⊢
  rw [show 0 + 5 + (1 - 1) + 1 + e = 6 + e by omega, show 0 + 4 + e = 4 + e by omega]
  have : 1 ≤ run (0 + 5) 1 := run_pos _ _ (by decide)
  omega

theorem sig_lc1s_4a (n g e : Nat) (P U : List Blk) :
    σD 4 ((1, 2) :: (n + 1, g) :: P) e U < σB 1 ((1, 4) :: (n + 2, g) :: P) e U := by
  have key : σD 4 ((1, 2) :: (n + 1, g) :: P) e U + 2 ^ (hgt P + g + n) * 30 =
      σB 1 ((1, 4) :: (n + 2, g) :: P) e U := by
    sig_tac
  have := Nat.one_le_two_pow (n := hgt P + g + n); omega

theorem sig_lc1s_4b (g e : Nat) (P U : List Blk) :
    σD 4 ((1, g + 1) :: P) e U < σB 1 ((1, 4) :: (1, g) :: P) e U := by
  have key : σD 4 ((1, g + 1) :: P) e U + 2 ^ (hgt P + g) * 15 = σB 1 ((1, 4) :: (1, g) :: P) e U := by
    sig_tac
  have := Nat.one_le_two_pow (n := hgt P + g); omega

theorem sig_cross (τ n h : Nat) (Pm U : List Blk) (hτ : 3 ≤ τ) (hn : 1 ≤ n) (hh : 2 ≤ h) :
    σD 4 ((n, τ - 1) :: Pm) (h - 2) U < σD τ Pm 1 ((n, h) :: U) := by
  obtain ⟨τ, rfl⟩ : ∃ τ', τ = τ' + 3 := ⟨τ - 3, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h', h = h' + 2 := ⟨h - 2, by omega⟩
  simp only [σD, σP_cons, σU_cons, hgt_cons]
  rw [show τ + 3 - 1 = τ + 2 by omega, show h + 2 - 2 = h by omega,
    show hgt Pm + (τ + 3) + 1 = hgt Pm + (τ + 2) + 2 by omega,
    run_shift (hgt Pm + (τ + 2)) 2 (n + 1),
    show hgt Pm + (τ + 2) + 2 + (n + 1 - 1) + (h + 2) = hgt Pm + (τ + 2) + (n + 1 - 1) + 4 + h
      by omega]
  have := run_pos (hgt Pm + (τ + 2)) (n + 1) (by omega)
  omega

theorem sig_r1_nil (τ : Nat) (Pm : List Blk) : σB (τ + 1) Pm 0 [] ≤ σD τ Pm 0 [] := by
  simp [σB, σD]

theorem sig_r1_big (τ n h : Nat) (Pm U : List Blk) :
    σB (τ + 1) Pm 0 ((n + 1, h) :: U) ≤ σD τ Pm 0 ((n + 2, h) :: U) := by
  have key : σB (τ + 1) Pm 0 ((n + 1, h) :: U) + 2 ^ (hgt Pm + τ) = σD τ Pm 0 ((n + 2, h) :: U) := by
    simp only [σB, σD, σU_cons, run, Nat.add_zero]
    rw [show hgt Pm + (τ + 1) + (n + 1 - 1) + h = hgt Pm + τ + (n + 2 - 1) + h by omega,
      show hgt Pm + (τ + 1) = hgt Pm + τ + 1 by omega]
    omega
  rw [← key]; exact Nat.le_add_right _ _

theorem sig_r1_one (τ h : Nat) (Pm U : List Blk) (hh : 1 ≤ h) :
    σB (τ + 1) Pm (h - 1) U ≤ σD τ Pm 0 ((1, h) :: U) := by
  simp only [σB, σD, σU_cons]
  rw [show hgt Pm + (τ + 1) + (h - 1) = hgt Pm + τ + 0 + (1 - 1) + h by omega]
  omega

/-! ## Bookkeeping along a cycle

`OkB` at a left-sweep state, `OkD` at a right-sweep state and `OkS` at the next cycle start say
the measure is in budget: `(Φ, σ)` at most `(K, M)` along the left sweep, strictly below once the
turn is taken. `Q` switches the bookkeeping off (`Q = True` is used from arbitrary starting
configurations, where every cycle start is already known to reach `N`). -/

def OkB (Q : Prop) (K : Int) (M : Nat) (d : Nat) (P : List Blk) (e : Nat) (U : List Blk) : Prop :=
  Q ∨ (J d e ∧ Φ d P e U ≤ K ∧ σB d P e U ≤ M)

def OkD (Q : Prop) (K : Int) (M : Nat) (τ : Nat) (P : List Blk) (e : Nat) (U : List Blk) : Prop :=
  Q ∨ (JD τ e ∧ (Ψ τ P e U < K ∨ (Ψ τ P e U ≤ K ∧ σD τ P e U < M)))

def OkS (Q : Prop) (K : Int) (M : Nat) (d : Nat) (P : List Blk) (e : Nat) (U : List Blk) : Prop :=
  Q ∨ Φ d P e U < K ∨ (Φ d P e U ≤ K ∧ σB d P e U < M)

section ok
variable {Q : Prop} {K : Int} {M : Nat}

theorem okB_unit {d d' e e' : Nat} {P P' U U' : List Blk} (h : OkB Q K M d P e U)
    (hf : J d e → Φ d' P' e' U' ≤ Φ d P e U ∧ σB d' P' e' U' < σB d P e U ∧ J d' e') :
    OkB Q K M d' P' e' U' := by
  rcases h with h | ⟨hJ, hΦ, hσ⟩
  · exact Or.inl h
  · obtain ⟨h1, h2, h3⟩ := hf hJ
    exact Or.inr ⟨h3, by omega, by omega⟩

theorem okB_turn {d τ e e' : Nat} {P P' U U' : List Blk} (h : OkB Q K M d P e U)
    (hf : J d e → Ψ τ P' e' U' ≤ Φ d P e U ∧ σD τ P' e' U' < σB d P e U ∧ JD τ e') :
    OkD Q K M τ P' e' U' := by
  rcases h with h | ⟨hJ, hΦ, hσ⟩
  · exact Or.inl h
  · obtain ⟨h1, h2, h3⟩ := hf hJ
    exact Or.inr ⟨h3, Or.inr ⟨by omega, by omega⟩⟩

theorem okB_sea {d τ e e' : Nat} {P P' U U' : List Blk} (h : OkB Q K M d P e U)
    (hf : J d e → Ψ τ P' e' U' + 1 ≤ Φ d P e U ∧ JD τ e') : OkD Q K M τ P' e' U' := by
  rcases h with h | ⟨hJ, hΦ, -⟩
  · exact Or.inl h
  · obtain ⟨h1, h2⟩ := hf hJ
    exact Or.inr ⟨h2, Or.inl (by omega)⟩

theorem okB_jump {d d' e e' : Nat} {P P' U U' : List Blk} (h : OkB Q K M d P e U)
    (hf : J d e → Φ d' P' e' U' < Φ d P e U) : OkS Q K M d' P' e' U' := by
  rcases h with h | ⟨hJ, hΦ, -⟩
  · exact Or.inl h
  · have := hf hJ
    exact Or.inr (Or.inl (by omega))

theorem okD_cross {τ τ' e e' : Nat} {P P' U U' : List Blk} (h : OkD Q K M τ P e U)
    (hf : JD τ e → Ψ τ' P' e' U' ≤ Ψ τ P e U ∧ σD τ' P' e' U' < σD τ P e U ∧ JD τ' e') :
    OkD Q K M τ' P' e' U' := by
  rcases h with h | ⟨hJ, h | ⟨hΨ, hσ⟩⟩
  · exact Or.inl h
  · obtain ⟨h1, -, h3⟩ := hf hJ
    exact Or.inr ⟨h3, Or.inl (by omega)⟩
  · obtain ⟨h1, h2, h3⟩ := hf hJ
    exact Or.inr ⟨h3, Or.inr ⟨by omega, by omega⟩⟩

theorem okD_r1 {τ d' e e' : Nat} {P P' U U' : List Blk} (h : OkD Q K M τ P e U)
    (hf : JD τ e → Φ d' P' e' U' ≤ Ψ τ P e U ∧ σB d' P' e' U' ≤ σD τ P e U) :
    OkS Q K M d' P' e' U' := by
  rcases h with h | ⟨hJ, h | ⟨hΨ, hσ⟩⟩
  · exact Or.inl h
  · obtain ⟨h1, -⟩ := hf hJ
    exact Or.inr (Or.inl (by omega))
  · obtain ⟨h1, h2⟩ := hf hJ
    exact Or.inr (Or.inr ⟨by omega, by omega⟩)

theorem okB_pass {d e : Nat} {P U : List Blk} (k : Nat) (h : OkB Q K M (d + 2 * k) P e U) :
    OkB Q K M d P (e + 2 * k) U := by
  have hΦ : Φ (d + 2 * k) P e U = Φ d P (e + 2 * k) U := by
    unfold Φ; rw [show d + 2 * k + e = d + (e + 2 * k) by omega]
  have hσ : σB (d + 2 * k) P e U = σB d P (e + 2 * k) U := by
    unfold σB; rw [show hgt P + (d + 2 * k) + e = hgt P + d + (e + 2 * k) by omega]
  rcases h with h | ⟨hJ, h1, h2⟩
  · exact Or.inl h
  · unfold J at hJ
    exact Or.inr ⟨by unfold J; omega, hΦ ▸ h1, hσ ▸ h2⟩

theorem okD_pass {τ e : Nat} {P U : List Blk} (k : Nat) (h : OkD Q K M τ P (e + 2 * k) U) :
    OkD Q K M (τ + 2 * k) P e U := by
  have hΨ : Ψ τ P (e + 2 * k) U = Ψ (τ + 2 * k) P e U := by
    unfold Ψ; rw [show τ + (e + 2 * k) - 2 = τ + 2 * k + e - 2 by omega]
  have hσ : σD τ P (e + 2 * k) U = σD (τ + 2 * k) P e U := by
    unfold σD; rw [show hgt P + τ + (e + 2 * k) = hgt P + (τ + 2 * k) + e by omega]
  rcases h with h | ⟨hJ, h⟩
  · exact Or.inl h
  · unfold JD at hJ
    refine Or.inr ⟨by unfold JD; omega, ?_⟩
    rw [← hΨ, ← hσ]; exact h

end ok

theorem J_of_three {d e : Nat} (hd : 3 ≤ d) : J d e := by unfold J; omega
theorem JD_of_four {τ e : Nat} (hτ : 4 ≤ τ) : JD τ e := by unfold JD; omega

/-! ## Leaving the cycles: an empty interior is in `N` -/

theorem p_alt0 : ∀ m, p (alt 0 m) = true
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    rw [alt0_two]
    show (decide ((0 : Sym) = 0) && ((decide ((1 : Sym) = 0) && allZero (alt 0 m)) ||
      (decide ((1 : Sym) = 1) && p (alt 0 m)))) = true
    rw [p_alt0 m]; rfl

theorem q_alt1 : ∀ m, q (alt 1 m) = true
  | 0 => rfl
  | m + 1 => by
    rw [alt1_succ]
    show (allZero ((1 : Sym) :: alt 0 m) || (decide ((1 : Sym) = 1) && p (alt 0 m))) = true
    rw [p_alt0 m]; cases allZero ((1 : Sym) :: alt 0 m) <;> rfl

theorem exit_N (d e : Nat) : Bst d [] e [] := by
  unfold Bst Bv
  apply g_N
  show ((decide ((0 : Sym) = 1) && decide (hd0 (alt 1 (d - 1) ++ enc []) = 1) &&
      p (alt 1 (d - 1) ++ enc []).tail && p (alt 1 e ++ enc [])) ||
    (decide ((0 : Sym) = 0) && q (alt 1 (d - 1) ++ enc []) && q (alt 1 e ++ enc []))) = true
  rw [show enc [] = [] from rfl, List.append_nil, List.append_nil, q_alt1, q_alt1]
  cases (decide ((0 : Sym) = 1) && decide (hd0 (alt 1 (d - 1)) = 1) && p (alt 1 (d - 1)).tail &&
    p (alt 1 e)) <;> rfl

/-- The last singleton taken by LB1 with nothing else in the interior: one more cycle reaches `N`. -/
theorem term_lb1 (j h : Nat) (hh : h % 2 = 1) : Bst (1 + 2 * j) [] 0 [(1, h)] := by
  apply bst_passes [] _ (d := 1) (by omega) j 0
  apply sim_sea
  apply dst_passes [] _ j 4 0 (by omega)
  apply sim_r1_one (4 + 2 * j) h [] [] (by omega) (by simp only [ty_nil]; omega) (by omega)
  exact exit_N _ _

/-! ## The right sweep: crossings until R1 starts the next cycle -/

theorem rsw (Q : Prop) (K : Int) (M : Nat)
    (HS : ∀ d P e U, wfB d P e U → 3 ≤ d → OkS Q K M d P e U → Bst d P e U) :
    ∀ (m : Nat) (U : List Blk), U.length < m →
      ∀ τ P e, wfD τ P e U → OkD Q K M τ P e U → Dst τ P e U := by
  intro m
  induction m with
  | zero => intro U hlen; exact absurd hlen (Nat.not_lt_zero _)
  | succ m ih =>
    intro U hlen τ P e hwf hok
    obtain ⟨hτ, htyP, he, hgP, hgU⟩ := hwf
    obtain ⟨e₀, k, rfl, he₀⟩ : ∃ e₀ k, e = e₀ + 2 * k ∧ e₀ < 2 := ⟨e % 2, e / 2, by omega, by omega⟩
    apply dst_passes P U k τ e₀ (by omega)
    have hok' := okD_pass k hok
    have hτ' : 3 ≤ τ + 2 * k := by omega
    have htyP' : (τ + 2 * k) % 2 = ty P % 2 := by omega
    generalize τ + 2 * k = t at hok' hτ' htyP' ⊢
    rcases (by omega : e₀ = 0 ∨ e₀ = 1) with rfl | rfl
    · rcases U with _ | ⟨⟨n, h⟩, U⟩
      · exact sim_r1_nil t P (by omega) (HS _ P 0 [] ⟨by omega, by omega, rfl, hgP, trivial⟩
          (by omega) (okD_r1 hok' (fun _ => ⟨phi_r1_nil t P, sig_r1_nil t P⟩)))
      · obtain ⟨hn, hh, hgU⟩ := hgU
        simp only [ty_cons] at he
        have hU : (ty U + h + 1) % 2 = 0 := by omega
        rcases n with _ | _ | n
        · exact (by omega : False).elim
        · exact sim_r1_one t h P U (by omega) hU (by omega)
            (HS _ P (h - 1) U ⟨by omega, by omega, by omega, hgP, hgU⟩ (by omega)
              (okD_r1 hok' (fun _ => ⟨phi_r1_one t h P U hτ' hh hU, sig_r1_one t h P U (by omega)⟩)))
        · exact sim_r1_big t n h P U (by omega) hU
            (HS _ P 0 ((n + 1, h) :: U) ⟨by omega, by omega, by simp only [ty_cons]; omega, hgP,
              ⟨by omega, hh, hgU⟩⟩ (by omega)
              (okD_r1 hok' (fun _ => ⟨phi_r1_big t n h P U hU, sig_r1_big t n h P U⟩)))
    · rcases U with _ | ⟨⟨n, h⟩, U⟩
      · simp only [ty_nil] at he; exact (by omega : False).elim
      · obtain ⟨hn, hh, hgU⟩ := hgU
        simp only [ty_cons] at he
        have hU : (ty U + h + 1) % 2 = 1 := by omega
        exact sim_cross t n h P U (by omega) hn hh htyP' hU
          (ih U (by simp only [List.length_cons] at hlen; omega) 4 ((n, t - 1) :: P) (h - 2)
            ⟨by omega, by simp only [ty_cons]; omega, by omega, ⟨hn, by omega, hgP⟩, hgU⟩
            (okD_cross hok' (fun hJ => ⟨psi_cross t n h P U hτ' hn hh htyP' hU hJ,
              sig_cross t n h P U hτ' hn hh, JD_of_four (Nat.le_refl _)⟩)))

/-! ## The left sweep: units until a turn -/

/-- A contradiction among the hypotheses, for a goal that is not arithmetic. -/
macro "contra" : tactic => `(tactic| exact (by omega : False).elim)

theorem lsw2 (Q : Prop) (K : Int) (M : Nat)
    (HD : ∀ τ P e U, wfD τ P e U → OkD Q K M τ P e U → Dst τ P e U)
    (P : List Blk) (e : Nat) (U : List Blk)
    (IH : ∀ P', P'.length < P.length → ∀ d e U, wfB d P' e U → OkB Q K M d P' e U → Bst d P' e U)
    (hwf : wfB 2 P e U) (hok : OkB Q K M 2 P e U) : Bst 2 P e U := by
  obtain ⟨-, hty, he, hgP, hgU⟩ := hwf
  rcases P with _ | ⟨⟨n, g⟩, P⟩
  · simp only [ty_nil] at hty; contra
  obtain ⟨hn, hg, hgP⟩ := hgP
  simp only [ty_cons] at hty
  rcases n with _ | _ | _ | _ | n
  · contra
  · -- LB1
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
    by_cases hterm : P = [] ∧ U = []
    · obtain ⟨rfl, rfl⟩ := hterm
      simp only [ty_nil] at hty he
      apply sim_lb1 (g + 2) e [] [] (by omega) (by simp only [ty_nil]; omega) (by simp only [ty_nil]; omega)
      have := term_lb1 (g / 2) (e + 3) (by omega)
      rwa [show 1 + 2 * (g / 2) = g + 2 - 1 by omega] at this
    · have hne : P ≠ [] ∨ U ≠ [] := by
        cases P with
        | nil =>
          cases U with
          | nil => exact (hterm ⟨rfl, rfl⟩).elim
          | cons _ _ => exact Or.inr (List.cons_ne_nil _ _)
        | cons _ _ => exact Or.inl (List.cons_ne_nil _ _)
      exact sim_lb1 (g + 2) e P U (by omega) (by omega) he
        (IH P (by simp only [List.length_cons]; omega) (g + 2 - 1) 0 ((1, e + 3) :: U)
          ⟨by omega, by omega, by simp only [ty_cons]; omega, hgP, ⟨Nat.le_refl _, by omega, hgU⟩⟩
          (okB_unit hok (fun hJ => ⟨phi_lb1 (g + 2) e P U (by omega) he hJ hne, sig_lb1 g e P U,
            Or.inl rfl⟩)))
  · -- a block of two walls
    rcases g with _ | _ | _ | g
    · contra
    · contra
    · rcases P with _ | ⟨⟨n', g'⟩, P⟩
      · exact sim_lb0_2s e U (HD 4 [] e U ⟨by omega, rfl, he, trivial, hgU⟩
          (okB_turn hok (fun hJ => ⟨psi_lb0_2s e U he hJ, sig_lb0_2s e U, JD_of_four (Nat.le_refl _)⟩)))
      · obtain ⟨hn', hg', hgP⟩ := hgP
        obtain ⟨n', rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
        simp only [ty_cons] at hty
        exact sim_lb0_2m n' g' e P U (by omega)
          (HD 4 ((n' + 2, g') :: P) e U ⟨by omega, by simp only [ty_cons]; omega, he,
            ⟨by omega, hg', hgP⟩, hgU⟩
            (okB_turn hok (fun hJ => ⟨psi_lb0_2m n' g' e P U (by omega) he hJ, sig_lb0_2m n' g' e P U,
              JD_of_four (Nat.le_refl _)⟩)))
    · exact sim_lb0_2 g e P U (by omega)
        (HD 4 ((1, g + 2) :: P) e U ⟨by omega, by simp only [ty_cons]; omega, he,
          ⟨Nat.le_refl _, by omega, hgP⟩, hgU⟩
          (okB_turn hok (fun hJ => ⟨psi_lb0_2 g e P U (by omega) he hJ, sig_lb0_2 g e P U,
            JD_of_four (Nat.le_refl _)⟩)))
  · exact sim_lb0_3 g e P U (by omega)
      (HD (4 + g) P e U ⟨by omega, by omega, he, hgP, hgU⟩
        (okB_turn hok (fun hJ => ⟨psi_lb0_3 g e P U (by omega) he hJ hg, sig_lb0_3 g e P U,
          JD_of_four (by omega)⟩)))
  · exact sim_lb0_4 n g e P U (by omega)
      (HD 5 ((n + 1, g) :: P) e U ⟨by omega, by simp only [ty_cons]; omega, he, ⟨by omega, hg, hgP⟩, hgU⟩
        (okB_turn hok (fun hJ => ⟨psi_lb0_4 n g e P U (by omega) he hJ, sig_lb0_4 n g e P U,
          JD_of_four (by omega)⟩)))

theorem lsw1 (Q : Prop) (K : Int) (M : Nat)
    (HS : ∀ d P e U, wfB d P e U → 3 ≤ d → OkS Q K M d P e U → Bst d P e U)
    (HD : ∀ τ P e U, wfD τ P e U → OkD Q K M τ P e U → Dst τ P e U)
    (P : List Blk) (e : Nat) (U : List Blk)
    (IH : ∀ P', P'.length < P.length → ∀ d e U, wfB d P' e U → OkB Q K M d P' e U → Bst d P' e U)
    (hwf : wfB 1 P e U) (hok : OkB Q K M 1 P e U) : Bst 1 P e U := by
  obtain ⟨-, hty, he, hgP, hgU⟩ := hwf
  rcases P with _ | ⟨⟨n, g⟩, P⟩
  · rcases U with _ | ⟨c, U⟩
    · exact exit_N 1 e
    · exact sim_sea e (c :: U) (HD 4 [] e (c :: U) ⟨by omega, rfl, he, trivial, hgU⟩
        (okB_sea hok (fun hJ => ⟨psi_sea e (c :: U) he hJ (List.cons_ne_nil _ _),
          JD_of_four (Nat.le_refl _)⟩)))
  obtain ⟨hn, hg, hgP⟩ := hgP
  simp only [ty_cons] at hty
  rcases n with _ | _ | _ | _ | n
  · contra
  · -- a singleton
    rcases g with _ | _ | _ | _ | _ | _ | g
    · contra
    · contra
    · -- halt
      rcases P with _ | ⟨⟨n', g'⟩, P⟩
      · simp only [ty_nil] at hty; contra
      · obtain ⟨hn', hg', -⟩ := hgP
        simp only [ty_cons] at hty
        exact sim_halt n' g' e P U (by omega) hn' (by omega)
    · -- LC1
      rcases P with _ | ⟨⟨n', g'⟩, P⟩
      · apply sim_lc1s e U he
        apply sim_sea
        apply sim_r1_one 4 2 [] ((1, e + 2) :: U) (by omega) (by simp only [ty_cons]; omega) (by omega)
        exact HS 5 [] 1 ((1, e + 2) :: U)
          ⟨by omega, rfl, by simp only [ty_cons]; omega, trivial, ⟨Nat.le_refl _, by omega, hgU⟩⟩
          (by omega) (okB_jump hok (fun hJ => phi_lc1s e U he hJ))
      · obtain ⟨hn', hg', hgP⟩ := hgP
        simp only [ty_cons] at hty
        rcases n' with _ | _ | n'
        · contra
        · exact sim_lc1 g' e P U hg' (by omega) he
            (IH P (by simp only [List.length_cons]; omega) g' 0 ((1, 2) :: (1, e + 2) :: U)
              ⟨by omega, by omega, by simp only [ty_cons]; omega, hgP,
                ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by omega, hgU⟩⟩
              (okB_unit hok (fun hJ => ⟨phi_lc1 g' e P U (by omega) he hJ, sig_lc1 g' e P U,
                Or.inl rfl⟩)))
        · exact sim_lc1b n' g' e P U (by omega) he
            (IH ((n' + 1, g') :: P) (by simp only [List.length_cons]; omega) 1 0
              ((1, 2) :: (1, e + 2) :: U)
              ⟨Nat.le_refl _, by simp only [ty_cons]; omega, by simp only [ty_cons]; omega,
                ⟨by omega, hg', hgP⟩, ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by omega, hgU⟩⟩
              (okB_unit hok (fun hJ => ⟨phi_lc1b n' g' e P U (by omega) he hJ,
                sig_lc1b n' g' e P U, Or.inl rfl⟩)))
    · -- (1, 4)
      rcases P with _ | ⟨⟨n', g'⟩, P⟩
      · simp only [ty_nil] at hty; contra
      · obtain ⟨hn', hg', hgP⟩ := hgP
        simp only [ty_cons] at hty
        rcases n' with _ | _ | n'
        · contra
        · exact sim_lc1s_4b g' e P U (by omega)
            (HD 4 ((1, g' + 1) :: P) e U ⟨by omega, by simp only [ty_cons]; omega, he,
              ⟨Nat.le_refl _, by omega, hgP⟩, hgU⟩
              (okB_turn hok (fun hJ => ⟨psi_lc1s_4b g' e P U (by omega) he hJ,
                sig_lc1s_4b g' e P U, JD_of_four (Nat.le_refl _)⟩)))
        · exact sim_lc1s_4a n' g' e P U (by omega)
            (HD 4 ((1, 2) :: (n' + 1, g') :: P) e U ⟨by omega, by simp only [ty_cons]; omega, he,
              ⟨Nat.le_refl _, Nat.le_refl _, by omega, hg', hgP⟩, hgU⟩
              (okB_turn hok (fun hJ => ⟨psi_lc1s_4a n' g' e P U (by omega) he hJ,
                sig_lc1s_4a n' g' e P U, JD_of_four (Nat.le_refl _)⟩)))
    · -- (1, 5)
      rcases P with _ | ⟨⟨n', g'⟩, P⟩
      · exact sim_lc1s_5s e U (HD 4 [] e U ⟨by omega, rfl, he, trivial, hgU⟩
          (okB_turn hok (fun hJ => ⟨psi_lc1s_5s e U he hJ, sig_lc1s_5s e U,
            JD_of_four (Nat.le_refl _)⟩)))
      · obtain ⟨hn', hg', hgP⟩ := hgP
        simp only [ty_cons] at hty
        obtain ⟨n', rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
        exact sim_lc1s_5m n' g' e P U (by omega)
          (HD 4 ((n' + 3, g') :: P) e U ⟨by omega, by simp only [ty_cons]; omega, he,
            ⟨by omega, hg', hgP⟩, hgU⟩
            (okB_turn hok (fun hJ => ⟨psi_lc1s_5m n' g' e P U (by omega) he hJ,
              sig_lc1s_5m n' g' e P U, JD_of_four (Nat.le_refl _)⟩)))
    · -- (1, g + 6)
      exact sim_lc1s_6 g e P U (by omega)
        (HD 4 ((2, g + 2) :: P) e U ⟨by omega, by simp only [ty_cons]; omega, he,
          ⟨by omega, by omega, hgP⟩, hgU⟩
          (okB_turn hok (fun hJ => ⟨psi_lc1s_6 g e P U (by omega) he hJ, sig_lc1s_6 g e P U,
            JD_of_four (Nat.le_refl _)⟩)))
  · -- a block of two walls
    rcases g with _ | _ | _ | g
    · contra
    · contra
    · rcases P with _ | ⟨⟨n', g'⟩, P⟩
      · simp only [ty_nil] at hty; contra
      · obtain ⟨hn', hg', hgP⟩ := hgP
        simp only [ty_cons] at hty
        obtain ⟨n', rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
        exact sim_lc0_2m n' g' e P U (by omega)
          (HD 3 ((n' + 2, g') :: P) e U ⟨by omega, by simp only [ty_cons]; omega, he,
            ⟨by omega, hg', hgP⟩, hgU⟩
            (okB_turn hok (fun hJ => ⟨psi_lc0_2m n' g' e P U (by omega) he hJ,
              sig_lc0_2m n' g' e P U, by unfold J at hJ; unfold JD; omega⟩)))
    · exact sim_lc0_2 g e P U (by omega)
        (HD 3 ((1, g + 2) :: P) e U ⟨by omega, by simp only [ty_cons]; omega, he,
          ⟨Nat.le_refl _, by omega, hgP⟩, hgU⟩
          (okB_turn hok (fun hJ => ⟨psi_lc0_2 g e P U (by omega) he hJ, sig_lc0_2 g e P U,
            by unfold J at hJ; unfold JD; omega⟩)))
  · exact sim_lc0_3 g e P U (by omega)
      (HD (3 + g) P e U ⟨by omega, by omega, he, hgP, hgU⟩
        (okB_turn hok (fun hJ => ⟨psi_lc0_3 g e P U (by omega) he hJ hg, sig_lc0_3 g e P U,
          JD_of_four (by omega)⟩)))
  · exact sim_lc0_4 n g e P U (by omega)
      (HD 4 ((n + 1, g) :: P) e U ⟨by omega, by simp only [ty_cons]; omega, he, ⟨by omega, hg, hgP⟩, hgU⟩
        (okB_turn hok (fun hJ => ⟨psi_lc0_4 n g e P U (by omega) he hJ, sig_lc0_4 n g e P U,
          JD_of_four (Nat.le_refl _)⟩)))

theorem lsw (Q : Prop) (K : Int) (M : Nat)
    (HS : ∀ d P e U, wfB d P e U → 3 ≤ d → OkS Q K M d P e U → Bst d P e U) :
    ∀ (m : Nat) (P : List Blk), P.length < m →
      ∀ d e U, wfB d P e U → OkB Q K M d P e U → Bst d P e U := by
  have HD : ∀ τ P e U, wfD τ P e U → OkD Q K M τ P e U → Dst τ P e U :=
    fun τ P e U hw ho => rsw Q K M HS (U.length + 1) U (Nat.lt_succ_self _) τ P e hw ho
  intro m
  induction m with
  | zero => intro P hlen; exact absurd hlen (Nat.not_lt_zero _)
  | succ m ih =>
    intro P hlen d e U hwf hok
    have IH : ∀ P', P'.length < P.length →
        ∀ d e U, wfB d P' e U → OkB Q K M d P' e U → Bst d P' e U :=
      fun P' h => ih P' (by omega)
    have hd := hwf.1
    obtain ⟨d₀, k, rfl, hd₀⟩ : ∃ d₀ k, d = d₀ + 2 * k ∧ (d₀ = 1 ∨ d₀ = 2) :=
      ⟨2 - d % 2, (d - (2 - d % 2)) / 2, by omega, by omega⟩
    apply bst_passes P U (by omega) k e
    have hok' := okB_pass k hok
    have hwf' : wfB d₀ P (e + 2 * k) U :=
      ⟨by omega, by have := hwf.2.1; omega, by have := hwf.2.2.1; omega, hwf.2.2.2.1, hwf.2.2.2.2⟩
    rcases hd₀ with rfl | rfl
    · exact lsw1 Q K M HS HD P _ U IH hwf' hok'
    · exact lsw2 Q K M HD P _ U IH hwf' hok'

/-! ## Every cycle start reaches `N`

By induction on `(Φ, σ)` in lexicographic order: a cycle from a start in budget `(K, M)` reaches
`N`, halts, or reaches the next start strictly below `(K, M)`. -/

theorem cyc_step (K : Int) (M : Nat)
    (HS : ∀ d P e U, wfB d P e U → 3 ≤ d → OkS False K M d P e U → Bst d P e U)
    (d : Nat) (P : List Blk) (e : Nat) (U : List Blk) (hwf : wfB d P e U) (hd : 3 ≤ d)
    (hΦ : Φ d P e U ≤ K) (hσ : σB d P e U ≤ M) : Bst d P e U :=
  lsw False K M HS (P.length + 1) P (Nat.lt_succ_self _) d e U hwf
    (Or.inr ⟨J_of_three hd, hΦ, hσ⟩)

theorem cyc_main : ∀ (k m d : Nat) (P : List Blk) (e : Nat) (U : List Blk), wfB d P e U → 3 ≤ d →
    Φ d P e U ≤ (k : Int) → σB d P e U ≤ m → Bst d P e U := by
  intro k
  induction k with
  | zero =>
    intro m
    induction m with
    | zero =>
      exact cyc_step 0 0 (fun d P e U hwf _ hS => by
        rcases hS with h | h | ⟨-, h⟩
        · exact h.elim
        · have := Φ_nonneg d P e U hwf.2.2.2.1; exact (by omega : False).elim
        · exact (by omega : False).elim)
    | succ m ihm =>
      exact cyc_step 0 (m + 1) (fun d P e U hwf hd hS => by
        rcases hS with h | h | ⟨h1, h2⟩
        · exact h.elim
        · have := Φ_nonneg d P e U hwf.2.2.2.1; exact (by omega : False).elim
        · exact ihm d P e U hwf hd h1 (by omega))
  | succ k ihk =>
    intro m
    induction m with
    | zero =>
      exact cyc_step (k + 1 : Nat) 0 (fun d P e U hwf hd hS => by
        rcases hS with h | h | ⟨-, h⟩
        · exact h.elim
        · exact ihk (σB d P e U) d P e U hwf hd (by omega) (Nat.le_refl _)
        · exact (by omega : False).elim)
    | succ m ihm =>
      exact cyc_step (k + 1 : Nat) (m + 1) (fun d P e U hwf hd hS => by
        rcases hS with h | h | ⟨h1, h2⟩
        · exact h.elim
        · exact ihk (σB d P e U) d P e U hwf hd (by omega) (Nat.le_refl _)
        · exact ihm d P e U hwf hd h1 (by omega))

theorem cyc_all (d : Nat) (P : List Blk) (e : Nat) (U : List Blk) (hwf : wfB d P e U)
    (hd : 3 ≤ d) : Bst d P e U := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Φ_nonneg d P e U hwf.2.2.2.1)
  exact cyc_main k (σB d P e U) d P e U hwf hd (by omega) (Nat.le_refl _)

/-! ## From any configuration -/

/-- Every half-tape is alternating cells, then blocks, up to blanks at the far end. -/
theorem decode : ∀ (l : List Sym) (c : Nat),
    ∃ k P, SameCells (alt (c + 1) k ++ enc P) l ∧ good P ∧ (c + k) % 2 = ty P % 2
  | [], c => by
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc
    · exact ⟨0, [], SameCells.refl _, trivial, by simp only [ty_nil]; omega⟩
    · refine ⟨1, [], ?_, trivial, by simp only [ty_nil]; omega⟩
      show SameCells [sym (c + 1)] []
      rw [sym_eq (show (c + 1) % 2 = 0 % 2 by omega), sym_zero]
      exact SameCells.blank_cons (SameCells.refl [])
  | a :: l, c => by
    have ha : a = sym (c + 1) ∨ a = sym c := by
      rcases sym_cases a with rfl | rfl <;> rcases Nat.mod_two_eq_zero_or_one c with hc | hc
      · right; rw [sym_eq (show c % 2 = 0 % 2 by omega), sym_zero]
      · left; rw [sym_eq (show (c + 1) % 2 = 0 % 2 by omega), sym_zero]
      · left; rw [sym_eq (show (c + 1) % 2 = 1 % 2 by omega), sym_one]
      · right; rw [sym_eq (show c % 2 = 1 % 2 by omega), sym_one]
    rcases ha with rfl | rfl
    · obtain ⟨k, P, h1, h2, h3⟩ := decode l (c + 1)
      refine ⟨k + 1, P, ?_, h2, by omega⟩
      rw [alt_succ, List.cons_append]
      exact SameCells.cons _ h1
    · obtain ⟨k, P, h1, h2, h3⟩ := decode l c
      rcases k with _ | k
      · rcases P with _ | ⟨⟨n, g⟩, P⟩
        · simp only [ty_nil] at h3
          refine ⟨0, [], ?_, trivial, by simp only [ty_nil]; omega⟩
          rw [sym_eq (show c % 2 = 0 % 2 by omega), sym_zero]
          exact (SameCells.blank_cons h1.symm).symm
        · obtain ⟨hn, hg, hgP⟩ := h2
          simp only [ty_cons] at h3
          refine ⟨0, (n + 1, g) :: P, ?_, ⟨by omega, hg, hgP⟩, by simp only [ty_cons]; omega⟩
          have e1 : enc ((n + 1, g) :: P) = sym c :: enc ((n, g) :: P) := by
            rw [enc_blk (n + 1) g P c (by omega), enc_blk n g P c (by omega)]
            obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
            rfl
          show SameCells ([] ++ enc ((n + 1, g) :: P)) (sym c :: l)
          rw [List.nil_append, e1]
          exact SameCells.cons _ h1
      · refine ⟨0, (1, k + 2) :: P, ?_, ⟨Nat.le_refl _, by omega, h2⟩,
          by simp only [ty_cons]; omega⟩
        show SameCells ([] ++ enc ((1, k + 2) :: P)) (sym c :: l)
        rw [List.nil_append, enc_blk 1 (k + 2) P c (by omega)]
        exact SameCells.cons _ h1

/-- `B` on a 0, anywhere. -/
theorem B0_any (l r : List Sym) : Bv l r := by
  obtain ⟨k, P, h1, h2, h3⟩ := decode l 0
  obtain ⟨e, U, h4, h5, h6⟩ := decode r 0
  have h : Bst (k + 1) P e U :=
    lsw True 0 0 (fun d P e U hwf hd _ => cyc_all d P e U hwf hd) (P.length + 1) P
      (Nat.lt_succ_self _) (k + 1) e U ⟨by omega, by omega, by omega, h2, h5⟩ (Or.inl trivial)
  exact G_same h ⟨rfl, h1, h4⟩

theorem D_any : ∀ (m : Nat) (L w : List Sym), w.length < m → Dr L w
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, L, w, hw => by
    rcases w with _ | ⟨a, w⟩
    · exact hs (step_D0 L []) (B0_any (1 :: L) [])
    · simp only [List.length_cons] at hw
      rcases sym_cases a with rfl | rfl
      · apply hs (step_D0 L w)
        rcases w with _ | ⟨b, w⟩
        · exact B0_any _ _
        · rcases sym_cases b with rfl | rfl
          · exact B0_any _ _
          · exact hs (step_B1 _ _) (D_any m (0 :: 1 :: L) w (by simp only [List.length_cons] at hw; omega))
      · apply hs (step_D1 L w)
        rcases L with _ | ⟨b, L⟩
        · exact hs (step_A0 [] (1 :: w)) (B0_any _ _)
        · rcases sym_cases b with rfl | rfl
          · apply hs (step_A0 L (1 :: w))
            rcases L with _ | ⟨c, L⟩
            · exact B0_any _ _
            · rcases sym_cases c with rfl | rfl
              · exact B0_any _ _
              · apply hs (step_B1 L (0 :: 1 :: w))
                apply hs (step_D0 (0 :: L) (1 :: w))
                apply hs (step_B1 (1 :: 0 :: L) w)
                exact D_any m (0 :: 1 :: 0 :: L) w (by omega)
          · exact g_A1 _ _

theorem B_any (l : List Sym) (a : Sym) (r : List Sym) : G 1 ⟨l, a, r⟩ := by
  rcases sym_cases a with rfl | rfl
  · exact B0_any l r
  · exact hs (step_B1 l r) (D_any _ (0 :: l) r (Nat.lt_succ_self _))

theorem all_reach (q : Fin 4) (t : Tape 2) : G q t := by
  obtain ⟨l, a, r⟩ := t
  rcases fin4_cases q with rfl | rfl | rfl | rfl <;> rcases sym_cases a with rfl | rfl
  · exact hs (step_A0 l r) (B_any _ _ _)
  · exact g_A1 l r
  · exact B0_any l r
  · exact hs (step_B1 l r) (D_any _ (0 :: l) r (Nat.lt_succ_self _))
  · exact hs (step_C0 l r) (D_any _ l.tail (hd0 l :: 1 :: r) (Nat.lt_succ_self _))
  · exact hs (step_C1 l r) (B_any _ _ _)
  · exact D_any _ l (0 :: r) (Nat.lt_succ_self _)
  · exact D_any _ l (1 :: r) (Nat.lt_succ_self _)

theorem reaches_all : ∀ c : Config 4 2, Rank.Reaches machine (stopAt N) c
  | .halted _ => ⟨0, rfl⟩
  | .running q t => all_reach q t

/-- Run `machine` until it halts or enters `N`. -/
def decider : Fin 4 → Tape 2 → Bool :=
  decideByStop machine N reaches_all

/-- `0LB---_0LC0RD_1LD1LB_1RB1LA` halts from a configuration exactly when `decider` says so. -/
theorem decided_table : MachineDecidedBy machine decider :=
  machineDecidedBy_of_stop nonhalt reaches_all

/-- The hole's code, 825,667,178. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 825667178) decider := by
  rw [← code_eq, TM.ofCode_code]; exact decided_table

end Decidability.M4N2.Zigzags.T13

#print axioms Decidability.M4N2.Zigzags.T13.decided
