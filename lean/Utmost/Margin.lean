import Utmost.Fenced

/-!
# Machines whose margins hold finitely many words

Work in progress: see `decidability/targets/4x2-structure.md`, section 10.
-/

namespace Utmost

namespace Margin

open PConf

variable {m n : Nat} [NeZero n]

/-! ## Lists read with blanks beyond their end -/

theorem headD_eq_getD {α : Type} (l : List α) (d : α) : l.headD d = l.getD 0 d := by
  cases l <;> rfl

theorem getD_tail {α : Type} (l : List α) (d : α) (i : Nat) :
    l.tail.getD i d = l.getD (i + 1) d := by
  cases l with
  | nil => rw [List.tail_nil, List.getD_nil, List.getD_nil]
  | cons a l => rw [List.tail_cons, List.getD_cons_succ]

theorem getD_take {α : Type} (d : α) :
    ∀ (l : List α) (k i : Nat), i < k → (l.take k).getD i d = l.getD i d
  | [], k, i, _ => by rw [List.take_nil]
  | _ :: _, 0, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _ + 1, 0, _ => rfl
  | a :: l, k + 1, i + 1, h => by
    rw [List.take_succ_cons, List.getD_cons_succ, List.getD_cons_succ]
    exact getD_take d l k i (by omega)

/-- Equal up to blanks at the end. -/
def eqPad : List (Fin n) → List (Fin n) → Bool
  | [], ys => ys.all fun y => decide (y = blank n)
  | x :: xs, [] => decide (x = blank n) && eqPad xs []
  | x :: xs, y :: ys => decide (x = y) && eqPad xs ys

theorem getD_of_all_blank : ∀ (ys : List (Fin n)) (i : Nat),
    (ys.all fun y => decide (y = blank n)) = true → ys.getD i (blank n) = blank n
  | [], _, _ => List.getD_nil
  | y :: ys, 0, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    exact of_decide_eq_true h.1
  | y :: ys, i + 1, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.getD_cons_succ]
    exact getD_of_all_blank ys i h.2

/-- Lists equal up to blanks at the end hold the same symbol at every place. -/
theorem getD_of_eqPad : ∀ (xs ys : List (Fin n)), eqPad xs ys = true →
    ∀ i, xs.getD i (blank n) = ys.getD i (blank n)
  | [], ys, h, i => by
    rw [List.getD_nil]
    exact (getD_of_all_blank ys i h).symm
  | x :: xs, [], h, i => by
    have h' : (decide (x = blank n) && eqPad xs []) = true := h
    rw [Bool.and_eq_true] at h'
    cases i with
    | zero =>
      rw [List.getD_cons_zero, List.getD_nil]
      exact of_decide_eq_true h'.1
    | succ i =>
      rw [List.getD_cons_succ, List.getD_nil]
      have := getD_of_eqPad xs [] h'.2 i
      rw [List.getD_nil] at this
      exact this
  | x :: xs, y :: ys, h, i => by
    have h' : (decide (x = y) && eqPad xs ys) = true := h
    rw [Bool.and_eq_true] at h'
    cases i with
    | zero =>
      rw [List.getD_cons_zero, List.getD_cons_zero]
      exact of_decide_eq_true h'.1
    | succ i =>
      rw [List.getD_cons_succ, List.getD_cons_succ]
      exact getD_of_eqPad xs ys h'.2 i

/-! ## A visit, followed on a zipper

The cells from some cell `P` outward are kept as a zipper: `left` holds the
cells between `P` and the head, nearest first. A move left with `left` empty
is the step back onto the cell before `P`. -/

/-- How a stretch of a visit ends. -/
inductive Out (m n : Nat) where
  /-- On a halting instruction. -/
  | halt
  /-- By the step back, into state `r`, leaving the word `w`. -/
  | back (r : Fin m) (w : List (Fin n))
  /-- Still out there, in state `q` on the zipper `t`. -/
  | more (q : Fin m) (t : Tape n)

/-- One step of a visit. -/
def vstep (M : TM m n) (q : Fin m) (t : Tape n) : Out m n :=
  match M.trans q t.head with
  | .halt => .halt
  | .step w d q' =>
    match d with
    | .R => .more q' ⟨w :: t.left, t.right.headD (blank n), t.right.tail⟩
    | .L =>
      match t.left with
      | [] => .back q' (w :: t.right)
      | l :: ls => .more q' ⟨ls, l, w :: t.right⟩

/-- Up to `k` steps of a visit. -/
def vrun (M : TM m n) : Nat → Fin m → Tape n → Out m n
  | 0, q, t => .more q t
  | k + 1, q, t =>
    match vstep M q t with
    | .more q' t' => vrun M k q' t'
    | .halt => .halt
    | .back r w => .back r w

theorem vstep_halt {M : TM m n} {q : Fin m} {t : Tape n} (h : M.trans q t.head = .halt) :
    vstep M q t = .halt := by
  simp only [vstep, h]

theorem vstep_R {M : TM m n} {q q' : Fin m} {t : Tape n} {w : Fin n}
    (h : M.trans q t.head = .step w .R q') :
    vstep M q t = .more q' ⟨w :: t.left, t.right.headD (blank n), t.right.tail⟩ := by
  simp only [vstep, h]

theorem vstep_L_nil {M : TM m n} {q q' : Fin m} {t : Tape n} {w : Fin n}
    (h : M.trans q t.head = .step w .L q') (hl : t.left = []) :
    vstep M q t = .back q' (w :: t.right) := by
  simp only [vstep, h, hl]

theorem vstep_L_cons {M : TM m n} {q q' : Fin m} {t : Tape n} {w l : Fin n} {ls : List (Fin n)}
    (h : M.trans q t.head = .step w .L q') (hl : t.left = l :: ls) :
    vstep M q t = .more q' ⟨ls, l, w :: t.right⟩ := by
  simp only [vstep, h, hl]

/-- The configuration `c` is in state `q` with its head `t.left.length` cells
    beyond `P`, and holds the zipper `t` on the cells from `P` outward. -/
structure Rep (P : Int) (c : PConf m n) (q : Fin m) (t : Tape n) : Prop where
  q : c.q = q
  p : c.p = P + t.left.length
  head : c.f c.p = t.head
  left : ∀ i : Nat, i < t.left.length → c.f (c.p - 1 - i) = t.left.getD i (blank n)
  right : ∀ i : Nat, c.f (c.p + 1 + i) = t.right.getD i (blank n)

/-- What one step of the zipper says of the run. -/
theorem rep_step {M : TM m n} {P : Int} {c : PConf m n} {q : Fin m} {t : Tape n}
    (h : Rep P c q t) :
    match vstep M q t with
    | .halt => halting M c
    | .more q' t' => ¬ halting M c ∧ Rep P (next M c) q' t'
    | .back r w => ¬ halting M c ∧ (next M c).q = r ∧ (next M c).p = P - 1 ∧
        ∀ i : Nat, (next M c).f (P + i) = w.getD i (blank n) := by
  cases hM : M.trans q t.head with
  | halt =>
    rw [vstep_halt hM]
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
    have hp := h.p
    cases d with
    | R =>
      have hd : Dir.R.delta = 1 := rfl
      rw [vstep_R hM]
      refine ⟨hnh, next_q_of_step hM', ?_, ?_, ?_, ?_⟩
      · show (next M c).p = P + ((w :: t.left).length : Nat)
        rw [List.length_cons]
        omega
      · show (next M c).f (next M c).p = t.right.headD (blank n)
        rw [hpn, hd, next_f_of_ne M c (by omega), headD_eq_getD]
        have h0 := h.right 0
        have e : c.p + 1 + ((0 : Nat) : Int) = c.p + 1 := by omega
        rw [e] at h0
        exact h0
      · intro i hi
        show (next M c).f ((next M c).p - 1 - i) = (w :: t.left).getD i (blank n)
        cases i with
        | zero =>
          have e : (next M c).p - 1 - ((0 : Nat) : Int) = c.p := by omega
          rw [e, hself, List.getD_cons_zero]
        | succ i =>
          have e : (next M c).p - 1 - ((i + 1 : Nat) : Int) = c.p - 1 - (i : Int) := by omega
          rw [e, next_f_of_ne M c (by omega), List.getD_cons_succ]
          exact h.left i (by rw [List.length_cons] at hi; omega)
      · intro i
        show (next M c).f ((next M c).p + 1 + i) = t.right.tail.getD i (blank n)
        have e : (next M c).p + 1 + (i : Int) = c.p + 1 + ((i + 1 : Nat) : Int) := by omega
        rw [e, next_f_of_ne M c (by omega), getD_tail]
        exact h.right (i + 1)
    | L =>
      have hd : Dir.L.delta = -1 := rfl
      have hright : ∀ i : Nat, (next M c).f (c.p + i) = (w :: t.right).getD i (blank n) := by
        intro i
        cases i with
        | zero =>
          have e : c.p + ((0 : Nat) : Int) = c.p := by omega
          rw [e, hself, List.getD_cons_zero]
        | succ i =>
          have e : c.p + ((i + 1 : Nat) : Int) = c.p + 1 + (i : Int) := by omega
          rw [e, next_f_of_ne M c (by omega), List.getD_cons_succ]
          exact h.right i
      cases hl : t.left with
      | nil =>
        rw [vstep_L_nil hM hl]
        rw [hl] at hp
        have hP : c.p = P := by rw [hp]; show P + ((0 : Nat) : Int) = P; omega
        refine ⟨hnh, next_q_of_step hM', by omega, ?_⟩
        intro i
        rw [← hP]
        exact hright i
      | cons l ls =>
        rw [vstep_L_cons hM hl]
        have hleft := h.left
        rw [hl] at hp hleft
        rw [List.length_cons] at hp hleft
        refine ⟨hnh, next_q_of_step hM', ?_, ?_, ?_, ?_⟩
        · show (next M c).p = P + (ls.length : Nat)
          omega
        · show (next M c).f (next M c).p = l
          have e : (next M c).p = c.p - 1 - ((0 : Nat) : Int) := by omega
          rw [e, next_f_of_ne M c (by omega), hleft 0 (by omega), List.getD_cons_zero]
        · intro i hi
          show (next M c).f ((next M c).p - 1 - i) = ls.getD i (blank n)
          have hi' : i < ls.length := hi
          have e : (next M c).p - 1 - (i : Int) = c.p - 1 - ((i + 1 : Nat) : Int) := by omega
          rw [e, next_f_of_ne M c (by omega), hleft (i + 1) (by omega), List.getD_cons_succ]
        · intro i
          show (next M c).f ((next M c).p + 1 + i) = (w :: t.right).getD i (blank n)
          have e : (next M c).p + 1 + (i : Int) = c.p + (i : Int) := by omega
          rw [e]
          exact hright i

theorem rep_halt {M : TM m n} {P : Int} {c : PConf m n} {q : Fin m} {t : Tape n}
    (h : Rep P c q t) (hv : vstep M q t = .halt) : halting M c := by
  have hs := rep_step (M := M) h
  rw [hv] at hs
  exact hs

theorem rep_more {M : TM m n} {P : Int} {c : PConf m n} {q q' : Fin m} {t t' : Tape n}
    (h : Rep P c q t) (hv : vstep M q t = .more q' t') :
    ¬ halting M c ∧ Rep P (next M c) q' t' := by
  have hs := rep_step (M := M) h
  rw [hv] at hs
  exact hs

theorem rep_back {M : TM m n} {P : Int} {c : PConf m n} {q r : Fin m} {t : Tape n}
    {w : List (Fin n)} (h : Rep P c q t) (hv : vstep M q t = .back r w) :
    ¬ halting M c ∧ (next M c).q = r ∧ (next M c).p = P - 1 ∧
      ∀ i : Nat, (next M c).f (P + i) = w.getD i (blank n) := by
  have hs := rep_step (M := M) h
  rw [hv] at hs
  exact hs

theorem vrun_succ_more {M : TM m n} {k : Nat} {q q' : Fin m} {t t' : Tape n}
    (h : vstep M q t = .more q' t') : vrun M (k + 1) q t = vrun M k q' t' := by
  simp only [vrun, h]

theorem vrun_succ_halt {M : TM m n} {k : Nat} {q : Fin m} {t : Tape n}
    (h : vstep M q t = .halt) : vrun M (k + 1) q t = .halt := by
  simp only [vrun, h]

theorem vrun_succ_back {M : TM m n} {k : Nat} {q r : Fin m} {t : Tape n} {w : List (Fin n)}
    (h : vstep M q t = .back r w) : vrun M (k + 1) q t = .back r w := by
  simp only [vrun, h]

/-- A stretch that is still out there: the run has not halted and is where
    the zipper is. -/
theorem run_more {M : TM m n} {P : Int} :
    ∀ (k : Nat) (c : PConf m n) (q : Fin m) (t : Tape n), Rep P c q t →
      ∀ (q' : Fin m) (t' : Tape n), vrun M k q t = .more q' t' →
        (∀ i, i < k → ¬ halting M (iter M i c)) ∧ Rep P (iter M k c) q' t'
  | 0, c, q, t, h, q', t', hr => by
    have e : Out.more q t = Out.more q' t' := hr
    injection e with e1 e2
    subst e1
    subst e2
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), h⟩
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
      obtain ⟨h1, h2⟩ := run_more k (next M c) q1 t1 hs.2 q' t' hr
      refine ⟨?_, by rw [iter_succ']; exact h2⟩
      intro i hi
      cases i with
      | zero => exact hs.1
      | succ i =>
        rw [iter_succ']
        exact h1 i (by omega)

/-- A stretch that ends on a halting instruction: the run halts within it. -/
theorem run_halt {M : TM m n} {P : Int} :
    ∀ (k : Nat) (c : PConf m n) (q : Fin m) (t : Tape n), Rep P c q t →
      vrun M k q t = .halt → ∃ j, j < k ∧ halting M (iter M j c)
  | 0, _, _, _, _, hr => nomatch hr
  | k + 1, c, q, t, h, hr => by
    cases hv : vstep M q t with
    | halt => exact ⟨0, Nat.succ_pos k, rep_halt h hv⟩
    | back r w =>
      rw [vrun_succ_back hv] at hr
      exact nomatch hr
    | more q1 t1 =>
      have hs := rep_more h hv
      rw [vrun_succ_more hv] at hr
      obtain ⟨j, hj, hh⟩ := run_halt k (next M c) q1 t1 hs.2 hr
      exact ⟨j + 1, by omega, by rw [iter_succ']; exact hh⟩

/-- A stretch that ends with the step back: the run takes that step within
    it, without halting before; it is then on the cell before `P` in state
    `r`, the cells from `P` outward hold `w`, and the cells before `P` are as
    they were. -/
theorem run_back {M : TM m n} {P : Int} :
    ∀ (k : Nat) (c : PConf m n) (q : Fin m) (t : Tape n), Rep P c q t →
      ∀ (r : Fin m) (w : List (Fin n)), vrun M k q t = .back r w →
        ∃ j, j < k ∧ (∀ i, i ≤ j → ¬ halting M (iter M i c)) ∧ (iter M (j + 1) c).q = r ∧
          (iter M (j + 1) c).p = P - 1 ∧
          (∀ i : Nat, (iter M (j + 1) c).f (P + i) = w.getD i (blank n)) ∧
          ∀ x, x < P → (iter M (j + 1) c).f x = c.f x
  | 0, _, _, _, _, _, _, hr => nomatch hr
  | k + 1, c, q, t, h, r, w, hr => by
    have hp := h.p
    cases hv : vstep M q t with
    | halt =>
      rw [vrun_succ_halt hv] at hr
      exact nomatch hr
    | back r1 w1 =>
      rw [vrun_succ_back hv] at hr
      injection hr with e1 e2
      subst e1
      subst e2
      obtain ⟨h1, h2, h3, h4⟩ := rep_back h hv
      refine ⟨0, Nat.succ_pos k, ?_, h2, h3, h4, fun x hx => next_f_of_ne M c (by omega)⟩
      intro i hi
      have e : i = 0 := by omega
      rw [e]
      exact h1
    | more q1 t1 =>
      have hs := rep_more h hv
      rw [vrun_succ_more hv] at hr
      obtain ⟨j, hj, h1, h2, h3, h4, h5⟩ := run_back k (next M c) q1 t1 hs.2 r w hr
      refine ⟨j + 1, by omega, ?_, by rw [iter_succ']; exact h2, by rw [iter_succ']; exact h3,
        fun i => by rw [iter_succ']; exact h4 i, fun x hx => by
          rw [iter_succ', h5 x hx]
          exact next_f_of_ne M c (by omega)⟩
      intro i hi
      cases i with
      | zero => exact hs.1
      | succ i =>
        rw [iter_succ']
        exact h1 i (by omega)

/-! ## Visits that never end

A stretch of a visit that brings the zipper back to what it was, or to the
same thing further out, is repeated for ever. -/

/-- `t'` is `t` further out: the same symbol under the head, the same cells
    beyond it, and behind it the cells of `t` first. -/
def extB (t t' : Tape n) : Bool :=
  decide (t'.head = t.head) && decide (t'.left.take t.left.length = t.left) &&
    eqPad t'.right t.right

/-- A configuration that holds a zipper holds every zipper that one is
    further out than, from a later cell. -/
theorem rep_ext {P : Int} {c : PConf m n} {q : Fin m} {t t' : Tape n} (h : Rep P c q t')
    (he : extB t t' = true) :
    Rep (P + ((t'.left.length - t.left.length : Nat) : Int)) c q t := by
  unfold extB at he
  rw [Bool.and_eq_true, Bool.and_eq_true] at he
  obtain ⟨⟨e1, e2⟩, e3⟩ := he
  have hhead : t'.head = t.head := of_decide_eq_true e1
  have htake : t'.left.take t.left.length = t.left := of_decide_eq_true e2
  have hlen : t.left.length ≤ t'.left.length := by
    have := congrArg List.length htake
    rw [List.length_take] at this
    omega
  have hp := h.p
  refine ⟨h.q, by omega, h.head.trans hhead, ?_, ?_⟩
  · intro i hi
    rw [h.left i (by omega), ← getD_take (blank n) t'.left t.left.length i hi, htake]
  · intro i
    rw [h.right i]
    exact getD_of_eqPad _ _ e3 i

/-- A configuration that holds a zipper holds its part from any later cell. -/
theorem rep_trunc {P : Int} {c : PConf m n} {q : Fin m} {t : Tape n} (h : Rep P c q t)
    (k : Nat) :
    Rep (P + ((t.left.length - (t.left.take k).length : Nat) : Int)) c q
      ⟨t.left.take k, t.head, t.right⟩ := by
  have hlen : (t.left.take k).length = min k t.left.length := List.length_take
  have hp := h.p
  refine ⟨h.q, ?_, h.head, ?_, h.right⟩
  · show c.p = P + ((t.left.length - (t.left.take k).length : Nat) : Int) +
      ((t.left.take k).length : Nat)
    omega
  · intro i hi
    have hi' : i < (t.left.take k).length := hi
    show c.f (c.p - 1 - i) = (t.left.take k).getD i (blank n)
    rw [getD_take (blank n) t.left k i (by omega)]
    exact h.left i (by omega)

/-- A stretch of at least one step from a zipper to the same zipper further
    out: the run never halts. -/
theorem never_of_loop {M : TM m n} {q : Fin m} {t t' : Tape n} {b : Nat} (hb : 0 < b)
    (hr : vrun M b q t = .more q t') (he : extB t t' = true) :
    ∀ (j : Nat) (P : Int) (c : PConf m n), Rep P c q t → ¬ halting M (iter M j c) := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro P c h
    obtain ⟨h1, h2⟩ := run_more b c q t h q t' hr
    by_cases hj : j < b
    · exact h1 j hj
    · have e : j = (j - b) + b := by omega
      rw [e, iter_add]
      exact ih (j - b) (by omega) _ _ (rep_ext h2 he)

/-- The certificate that a visit never ends: after `a` steps, the `k` cells
    behind the head, the head and the cells beyond are, `b` steps later, the
    same or the same further out, and the head has not gone behind those `k`
    cells in between. -/
def loopB (M : TM m n) (a b k : Nat) (q : Fin m) (t : Tape n) : Bool :=
  match vrun M a q t with
  | .more q1 t1 =>
    match vrun M b q1 ⟨t1.left.take k, t1.head, t1.right⟩ with
    | .more q2 t2 =>
      decide (0 < b) && decide (q2 = q1) && extB ⟨t1.left.take k, t1.head, t1.right⟩ t2
    | .halt => false
    | .back _ _ => false
  | .halt => false
  | .back _ _ => false

/-- With the certificate, the run never halts. -/
theorem never_of_loopB {M : TM m n} {a b k : Nat} {q : Fin m} {t : Tape n} {P : Int}
    {c : PConf m n} (h : Rep P c q t) (hl : loopB M a b k q t = true) (j : Nat) :
    ¬ halting M (iter M j c) := by
  cases ha : vrun M a q t with
  | halt => simp only [loopB, ha] at hl; exact Bool.noConfusion hl
  | back r w => simp only [loopB, ha] at hl; exact Bool.noConfusion hl
  | more q1 t1 =>
    obtain ⟨h1, h2⟩ := run_more a c q t h q1 t1 ha
    cases hb : vrun M b q1 ⟨t1.left.take k, t1.head, t1.right⟩ with
    | halt => simp only [loopB, ha, hb] at hl; exact Bool.noConfusion hl
    | back r w => simp only [loopB, ha, hb] at hl; exact Bool.noConfusion hl
    | more q2 t2 =>
      have hl' : (decide (0 < b) && decide (q2 = q1) &&
          extB ⟨t1.left.take k, t1.head, t1.right⟩ t2) = true := by
        simp only [loopB, ha, hb] at hl
        exact hl
      rw [Bool.and_eq_true, Bool.and_eq_true] at hl'
      obtain ⟨⟨e1, e2⟩, e3⟩ := hl'
      have hq : q2 = q1 := of_decide_eq_true e2
      rw [hq] at hb
      by_cases hj : j < a
      · exact h1 j hj
      · have e : j = (j - a) + a := by omega
        rw [e, iter_add]
        exact never_of_loop (of_decide_eq_true e1) hb e3 (j - a) _ _ (rep_trunc h2 k)

end Margin

end Utmost
