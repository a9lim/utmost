import Utmost.Crossing

/-!
# The window test

A test on a machine that bounds how often a halting run crosses any one
boundary, and with it, by `Utmost/Crossing.lean`, a decider. It is stated for
any number of states and symbols.

**The window.** Fix a boundary and look at `a` cells to its left and `b + 1`
to its right. A `Node` is what the machine can see of the window with the head
inside it: the state, the symbol under the head, and the cells of the window
on each side of the head. From a node the machine takes one step. Either the
head stays in the window, which gives the next node (`stepL`, `stepR`), or it
leaves. A head that has left on the left can only come back by a move to the
right, onto the first cell of the window, in a state some instruction moving
right leads to, and the window is as it was left: those nodes are `entryL`,
one per such state, and `entryR` is the same on the right.

**Labels.** `check` takes a number for every node, its *label*, and tests one
condition at each node. A node labelled `0` must step, inside the window, to
a node labelled `0`; so a run that reaches it stays in the window for ever
and never halts (`live`). Any other node has a label at most `B`, and every
node it can lead to, in the window or by coming back, is labelled `0` or has
a label no larger, and smaller by one if the step crossed the boundary from
right to left. So the label, plus the crossings made so far, never grows along
a halting run (`inv_step`), and there are at most `B` crossings from right to
left (`bounded`). Nothing is assumed of the labels beyond the check.

**Where the labels come from.** `autoLab` computes them: it follows a node
inside the window until the head halts, loops or leaves, and reads what
happens after it leaves from a table for the nodes at which the head comes
back, which `relax` fills by repeated passes. No statement is proved about
these functions and none is needed. They decide which machines pass, and the
check decides whether passing means anything. Labels exist exactly when no
cycle of nodes, through steps in the window and returns to it, makes a
crossing; the search finds them unless one would have to exceed `labCap`.

**The family.** `Window.family a b` is the test for the window or for its
mirror image, with the decider of `Crossing.decide`. `a = b = 0` is the
one-cell test (`Window.cell`, case C3 of
`decidability/targets/2x3-structure.md`) and `a = b + 1 = K` the window of
radius `K` (`Window.radius K`, case C7).
-/

namespace Utmost

namespace Window

open PConf Crossing

variable {m n : Nat}

/-! ## Small tools -/

/-- `a` reduced into `Fin k`. -/
def fin (k : Nat) [NeZero k] (a : Nat) : Fin k :=
  ⟨a % k, Nat.mod_lt a (Nat.pos_of_ne_zero (NeZero.ne k))⟩

theorem fin_val {k : Nat} [NeZero k] (i : Fin k) : fin k i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- A test holds for every number below `k`. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p k && allBelow k p

theorem allBelow_iff {p : Nat → Bool} : ∀ {k : Nat}, allBelow k p = true ↔ ∀ i, i < k → p i = true
  | 0 => ⟨fun _ i hi => absurd hi (Nat.not_lt_zero i), fun _ => rfl⟩
  | k + 1 => by
    show (p k && allBelow k p) = true ↔ _
    rw [Bool.and_eq_true, allBelow_iff (k := k)]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
      · exact h2 i h
      · rw [h]; exact h1
    · intro h
      exact ⟨h k (Nat.lt_succ_self k), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- A test holds for every element of `Fin k`. -/
def allFin : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p ⟨k, Nat.lt_succ_self k⟩ && allFin k (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem allFin_iff : ∀ {k : Nat} {p : Fin k → Bool}, allFin k p = true ↔ ∀ i, p i = true
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | k + 1, p => by
    show (p ⟨k, Nat.lt_succ_self k⟩ &&
      allFin k (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) = true ↔ _
    rw [Bool.and_eq_true, allFin_iff (k := k)]
    constructor
    · rintro ⟨h1, h2⟩ i
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with h | h
      · exact h2 ⟨i.val, h⟩
      · have e : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h
        rw [e]; exact h1
    · intro h
      exact ⟨h _, fun i => h _⟩

theorem add_mul_div' {v e k : Nat} (h : v < k) : (v + k * e) / k = e := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]

theorem add_mul_mod' {v e k : Nat} (h : v < k) : (v + k * e) % k = v := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

/-! ## Nodes -/

/-- The head inside a window: the state, `i` cells of the window left of the
    head, the symbol under it, and `j` cells of the window right of it. The
    cells on each side are the digits of a number in base `n`, the cell next
    to the head the lowest. -/
structure Node (m n : Nat) where
  q : Fin m
  i : Nat
  l : Nat
  s : Fin n
  j : Nat
  r : Nat

theorem Node.ext' {u v : Node m n} (hq : u.q = v.q) (hi : u.i = v.i) (hl : u.l = v.l)
    (hs : u.s = v.s) (hj : u.j = v.j) (hr : u.r = v.r) : u = v := by
  obtain ⟨q, i, l, s, j, r⟩ := u
  obtain ⟨q', i', l', s', j', r'⟩ := v
  simp only at hq hi hl hs hj hr
  subst hq hi hl hs hj hr
  rfl

/-- The `k` cells left of `p`, the nearest first, as a number in base `n`. -/
def encL (f : Int → Fin n) (p : Int) : Nat → Nat
  | 0 => 0
  | k + 1 => (f (p - 1)).val + n * encL f (p - 1) k

/-- The `k` cells right of `p`, the nearest first, as a number in base `n`. -/
def encR (f : Int → Fin n) (p : Int) : Nat → Nat
  | 0 => 0
  | k + 1 => (f (p + 1)).val + n * encR f (p + 1) k

theorem encL_congr {f g : Int → Fin n} :
    ∀ (k : Nat) (p : Int), (∀ x, p - (k : Nat) ≤ x → x < p → f x = g x) → encL f p k = encL g p k
  | 0, _, _ => rfl
  | k + 1, p, h => by
    show (f (p - 1)).val + n * encL f (p - 1) k = (g (p - 1)).val + n * encL g (p - 1) k
    rw [h (p - 1) (by omega) (by omega),
      encL_congr k (p - 1) (fun x h1 h2 => h x (by omega) (by omega))]

theorem encR_congr {f g : Int → Fin n} :
    ∀ (k : Nat) (p : Int), (∀ x, p < x → x ≤ p + (k : Nat) → f x = g x) → encR f p k = encR g p k
  | 0, _, _ => rfl
  | k + 1, p, h => by
    show (f (p + 1)).val + n * encR f (p + 1) k = (g (p + 1)).val + n * encR g (p + 1) k
    rw [h (p + 1) (by omega) (by omega),
      encR_congr k (p + 1) (fun x h1 h2 => h x (by omega) (by omega))]

private theorem enc_lt_aux {v e k : Nat} (hv : v < n) (he : e < n ^ k) : v + n * e < n ^ (k + 1) := by
  have h1 : n * (e + 1) ≤ n * n ^ k := Nat.mul_le_mul_left n he
  have h2 : n * (e + 1) = n * e + n := Nat.mul_succ _ _
  rw [Nat.pow_succ']
  omega

theorem encL_lt (f : Int → Fin n) : ∀ (k : Nat) (p : Int), encL f p k < n ^ k
  | 0, _ => Nat.one_pos
  | k + 1, p => enc_lt_aux (f (p - 1)).isLt (encL_lt f k (p - 1))

theorem encR_lt (f : Int → Fin n) : ∀ (k : Nat) (p : Int), encR f p k < n ^ k
  | 0, _ => Nat.one_pos
  | k + 1, p => enc_lt_aux (f (p + 1)).isLt (encR_lt f k (p + 1))

/-- The node of a tape `f` with the head on cell `p` in state `q`, in the
    window that has `i` cells left of `p` and `j` right of it. -/
def nodeAt (f : Int → Fin n) (q : Fin m) (p : Int) (i j : Nat) : Node m n :=
  ⟨q, i, encL f p i, f p, j, encR f p j⟩

theorem nodeAt_congr {f g : Int → Fin n} (q : Fin m) (p : Int) (i j : Nat)
    (h : ∀ x, p - (i : Nat) ≤ x → x ≤ p + (j : Nat) → f x = g x) :
    nodeAt f q p i j = nodeAt g q p i j := by
  refine Node.ext' rfl rfl ?_ ?_ rfl ?_
  · exact encL_congr i p fun x h1 h2 => h x h1 (by omega)
  · exact h p (by omega) (by omega)
  · exact encR_congr j p fun x h1 h2 => h x (by omega) h2

section Steps

variable [NeZero n]

/-- The node after writing `w` and stepping left inside the window. -/
def stepL (w : Fin n) (q' : Fin m) (u : Node m n) : Node m n :=
  ⟨q', u.i - 1, u.l / n, fin n u.l, u.j + 1, w.val + n * u.r⟩

/-- The node after writing `w` and stepping right inside the window. -/
def stepR (w : Fin n) (q' : Fin m) (u : Node m n) : Node m n :=
  ⟨q', u.i + 1, w.val + n * u.l, fin n u.r, u.j - 1, u.r / n⟩

/-- The node in which a head that left on the left, writing `w` on the first
    cell of the window, comes back in state `r'`. -/
def entryL (r' : Fin m) (w : Fin n) (u : Node m n) : Node m n :=
  ⟨r', 0, 0, w, u.j, u.r⟩

/-- The same on the right. -/
def entryR (r' : Fin m) (w : Fin n) (u : Node m n) : Node m n :=
  ⟨r', u.i, u.l, w, 0, 0⟩

theorem nodeAt_stepL {M : TM m n} {c : PConf m n} {w : Fin n} {q' : Fin m}
    (hM : M.trans c.q (c.f c.p) = .step w .L q') (i j : Nat) :
    nodeAt (next M c).f (next M c).q (next M c).p i (j + 1) =
      stepL w q' (nodeAt c.f c.q c.p (i + 1) j) := by
  have hp : (next M c).p = c.p - 1 := next_p_of_step hM
  rw [hp, next_q_of_step hM]
  refine Node.ext' rfl rfl ?_ ?_ rfl ?_
  · show encL (next M c).f (c.p - 1) i = ((c.f (c.p - 1)).val + n * encL c.f (c.p - 1) i) / n
    rw [add_mul_div' (c.f (c.p - 1)).isLt]
    exact encL_congr i (c.p - 1) fun x _ hx => next_f_of_ne M c (by omega)
  · show (next M c).f (c.p - 1) = fin n ((c.f (c.p - 1)).val + n * encL c.f (c.p - 1) i)
    rw [next_f_of_ne M c (by omega)]
    exact Fin.ext (add_mul_mod' (c.f (c.p - 1)).isLt).symm
  · show ((next M c).f (c.p - 1 + 1)).val + n * encR (next M c).f (c.p - 1 + 1) j =
      w.val + n * encR c.f c.p j
    rw [show c.p - 1 + 1 = c.p by omega, next_f_self_of_step hM,
      encR_congr j c.p fun x hx _ => next_f_of_ne M c (by omega)]

theorem nodeAt_stepR {M : TM m n} {c : PConf m n} {w : Fin n} {q' : Fin m}
    (hM : M.trans c.q (c.f c.p) = .step w .R q') (i j : Nat) :
    nodeAt (next M c).f (next M c).q (next M c).p (i + 1) j =
      stepR w q' (nodeAt c.f c.q c.p i (j + 1)) := by
  have hp : (next M c).p = c.p + 1 := next_p_of_step hM
  rw [hp, next_q_of_step hM]
  refine Node.ext' rfl rfl ?_ ?_ rfl ?_
  · show ((next M c).f (c.p + 1 - 1)).val + n * encL (next M c).f (c.p + 1 - 1) i =
      w.val + n * encL c.f c.p i
    rw [show c.p + 1 - 1 = c.p by omega, next_f_self_of_step hM,
      encL_congr i c.p fun x _ hx => next_f_of_ne M c (by omega)]
  · show (next M c).f (c.p + 1) = fin n ((c.f (c.p + 1)).val + n * encR c.f (c.p + 1) j)
    rw [next_f_of_ne M c (by omega)]
    exact Fin.ext (add_mul_mod' (c.f (c.p + 1)).isLt).symm
  · show encR (next M c).f (c.p + 1) j = ((c.f (c.p + 1)).val + n * encR c.f (c.p + 1) j) / n
    rw [add_mul_div' (c.f (c.p + 1)).isLt]
    exact encR_congr j (c.p + 1) fun x hx _ => next_f_of_ne M c (by omega)

omit [NeZero n] in
theorem nodeAt_entryL {M : TM m n} {c : PConf m n} {w : Fin n} {d : Dir} {q' : Fin m}
    (hM : M.trans c.q (c.f c.p) = .step w d q') (r' : Fin m) (j : Nat) :
    nodeAt (next M c).f r' c.p 0 j = entryL r' w (nodeAt c.f c.q c.p 0 j) := by
  refine Node.ext' rfl rfl rfl ?_ rfl ?_
  · exact next_f_self_of_step hM
  · exact encR_congr j c.p fun x hx _ => next_f_of_ne M c (by omega)

omit [NeZero n] in
theorem nodeAt_entryR {M : TM m n} {c : PConf m n} {w : Fin n} {d : Dir} {q' : Fin m}
    (hM : M.trans c.q (c.f c.p) = .step w d q') (r' : Fin m) (i : Nat) :
    nodeAt (next M c).f r' c.p i 0 = entryR r' w (nodeAt c.f c.q c.p i 0) := by
  refine Node.ext' rfl rfl ?_ ?_ rfl rfl
  · exact encL_congr i c.p fun x _ hx => next_f_of_ne M c (by omega)
  · exact next_f_self_of_step hM

/-! ## The check -/

/-- A label `lv` reached by a step that makes `x` crossings from a node
    labelled `k`: `0`, or at most `k` less the crossings. -/
def okV : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | lv + 1, x, k => Nat.ble (lv + 1 + x) k

theorem okV_iff {lv x k : Nat} : okV lv x k = true ↔ lv = 0 ∨ lv + x ≤ k := by
  cases lv with
  | zero => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  | succ lv =>
    show Nat.ble (lv + 1 + x) k = true ↔ _
    rw [Nat.ble_eq]
    exact ⟨Or.inr, fun h => h.resolve_left (Nat.succ_ne_zero lv)⟩

/-- The condition on the labels at one node. `a` is the number of window
    cells left of the boundary, so the head is just right of the boundary
    when `u.i = a`. `tgL` and `tgR` list the states that moves to the left
    and to the right lead to. -/
def checkNode (M : TM m n) (a : Nat) (tgL tgR : List (Fin m)) (lab : Node m n → Nat) (B : Nat)
    (u : Node m n) : Bool :=
  match lab u with
  | 0 =>
    match M.trans u.q u.s with
    | .halt => false
    | .step w .L q' => if u.i = 0 then false else Nat.beq (lab (stepL w q' u)) 0
    | .step w .R q' => if u.j = 0 then false else Nat.beq (lab (stepR w q' u)) 0
  | k + 1 =>
    Nat.ble (k + 1) B &&
    match M.trans u.q u.s with
    | .halt => true
    | .step w .L q' =>
      if u.i = 0 then
        tgR.all fun r' => okV (lab (entryL r' w u)) (if u.i = a then 1 else 0) (k + 1)
      else okV (lab (stepL w q' u)) (if u.i = a then 1 else 0) (k + 1)
    | .step w .R q' =>
      if u.j = 0 then tgL.all fun r' => okV (lab (entryR r' w u)) 0 (k + 1)
      else okV (lab (stepR w q' u)) 0 (k + 1)

/-- The condition at every node of the window with `a` cells left of the
    boundary and `b + 1` right of it. -/
def check (M : TM m n) (a b : Nat) (tgL tgR : List (Fin m)) (lab : Node m n → Nat) (B : Nat) :
    Bool :=
  allBelow (a + b + 1) fun i =>
    allBelow (n ^ i) fun l =>
      allBelow (n ^ (a + b - i)) fun r =>
        allBelow n fun s =>
          allFin m fun q => checkNode M a tgL tgR lab B ⟨q, i, l, fin n s, a + b - i, r⟩

variable {M : TM m n} {a b : Nat} {tgL tgR : List (Fin m)} {lab : Node m n → Nat} {B : Nat}

theorem check_node (h : check M a b tgL tgR lab B = true) (f : Int → Fin n) (q : Fin m)
    (p : Int) {i j : Nat} (hij : i + j = a + b) :
    checkNode M a tgL tgR lab B (nodeAt f q p i j) = true := by
  have hj : j = a + b - i := by omega
  subst hj
  have h1 := allBelow_iff.1 h i (by omega)
  have h2 := allBelow_iff.1 h1 (encL f p i) (encL_lt f i p)
  have h3 := allBelow_iff.1 h2 (encR f p (a + b - i)) (encR_lt f _ p)
  have h4 := allBelow_iff.1 h3 (f p).val (f p).isLt
  have h5 := allFin_iff.1 h4 q
  rw [fin_val] at h5
  exact h5

theorem checkNode_le {u : Node m n} (h : checkNode M a tgL tgR lab B u = true) : lab u ≤ B := by
  unfold checkNode at h
  cases hk : lab u with
  | zero => exact Nat.zero_le B
  | succ k =>
    simp only [hk, Bool.and_eq_true, Nat.ble_eq] at h
    exact h.1

theorem checkNode_zero {u : Node m n} (h : checkNode M a tgL tgR lab B u = true)
    (h0 : lab u = 0) :
    (∃ w q', M.trans u.q u.s = .step w .L q' ∧ u.i ≠ 0 ∧ lab (stepL w q' u) = 0) ∨
    (∃ w q', M.trans u.q u.s = .step w .R q' ∧ u.j ≠ 0 ∧ lab (stepR w q' u) = 0) := by
  unfold checkNode at h
  simp only [h0] at h
  cases hM : M.trans u.q u.s with
  | halt => simp only [hM] at h; exact absurd h Bool.false_ne_true
  | step w d q' =>
    cases d with
    | L =>
      simp only [hM] at h
      by_cases hi : u.i = 0
      · rw [if_pos hi] at h; exact absurd h Bool.false_ne_true
      · rw [if_neg hi] at h
        exact Or.inl ⟨w, q', rfl, hi, Nat.eq_of_beq_eq_true h⟩
    | R =>
      simp only [hM] at h
      by_cases hj : u.j = 0
      · rw [if_pos hj] at h; exact absurd h Bool.false_ne_true
      · rw [if_neg hj] at h
        exact Or.inr ⟨w, q', rfl, hj, Nat.eq_of_beq_eq_true h⟩

theorem checkNode_L {u : Node m n} (h : checkNode M a tgL tgR lab B u = true)
    (h0 : lab u ≠ 0) {w : Fin n} {q' : Fin m} (hM : M.trans u.q u.s = .step w .L q') :
    (u.i = 0 → ∀ r', r' ∈ tgR → lab (entryL r' w u) = 0 ∨
      lab (entryL r' w u) + (if u.i = a then 1 else 0) ≤ lab u) ∧
    (u.i ≠ 0 → lab (stepL w q' u) = 0 ∨
      lab (stepL w q' u) + (if u.i = a then 1 else 0) ≤ lab u) := by
  unfold checkNode at h
  cases hk : lab u with
  | zero => exact absurd hk h0
  | succ k =>
    simp only [hk, hM, Bool.and_eq_true] at h
    constructor
    · intro hi r' hr'
      have h2 := h.2
      rw [if_pos hi, List.all_eq_true] at h2
      exact okV_iff.1 (h2 r' hr')
    · intro hi
      have h2 := h.2
      rw [if_neg hi] at h2
      exact okV_iff.1 h2

theorem checkNode_R {u : Node m n} (h : checkNode M a tgL tgR lab B u = true)
    (h0 : lab u ≠ 0) {w : Fin n} {q' : Fin m} (hM : M.trans u.q u.s = .step w .R q') :
    (u.j = 0 → ∀ r', r' ∈ tgL → lab (entryR r' w u) = 0 ∨ lab (entryR r' w u) + 0 ≤ lab u) ∧
    (u.j ≠ 0 → lab (stepR w q' u) = 0 ∨ lab (stepR w q' u) + 0 ≤ lab u) := by
  unfold checkNode at h
  cases hk : lab u with
  | zero => exact absurd hk h0
  | succ k =>
    simp only [hk, hM, Bool.and_eq_true] at h
    constructor
    · intro hj r' hr'
      have h2 := h.2
      rw [if_pos hj, List.all_eq_true] at h2
      exact okV_iff.1 (h2 r' hr')
    · intro hj
      have h2 := h.2
      rw [if_neg hj] at h2
      exact okV_iff.1 h2

end Steps

/-! ## What the check gives -/

section Sound

variable [NeZero n] {M : TM m n} {a b : Nat} {tgL tgR : List (Fin m)} {lab : Node m n → Nat}
  {B : Nat}

/-- A node labelled `0` is not on a halting instruction, and the next node is
    in the window and labelled `0`. The window at `β` is the cells from
    `β - a + 1` to `β + 1 + b`. -/
theorem zero_step (hcheck : check M a b tgL tgR lab B = true) (β : Int) (c : PConf m n)
    {i j : Nat} (hp : c.p = β - a + 1 + i) (hp' : c.p + j = β + 1 + b)
    (h0 : lab (nodeAt c.f c.q c.p i j) = 0) :
    ¬ halting M c ∧ ∃ i' j' : Nat, (next M c).p = β - a + 1 + i' ∧
      (next M c).p + j' = β + 1 + b ∧
      lab (nodeAt (next M c).f (next M c).q (next M c).p i' j') = 0 := by
  have hu := check_node hcheck c.f c.q c.p (show i + j = a + b by omega)
  rcases checkNode_zero hu h0 with ⟨w, q', hM, hi, hv⟩ | ⟨w, q', hM, hj, hv⟩
  · have hM' : M.trans c.q (c.f c.p) = .step w .L q' := hM
    have hi' : i ≠ 0 := hi
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hpn : (next M c).p = c.p - 1 := next_p_of_step hM'
    refine ⟨fun hh => ?_, i', j + 1, by omega, by omega, ?_⟩
    · have hh' : M.trans c.q (c.f c.p) = .halt := hh
      rw [hM'] at hh'
      exact nomatch hh'
    · rw [nodeAt_stepL hM' i' j]
      exact hv
  · have hM' : M.trans c.q (c.f c.p) = .step w .R q' := hM
    have hj' : j ≠ 0 := hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hpn : (next M c).p = c.p + 1 := next_p_of_step hM'
    refine ⟨fun hh => ?_, i + 1, j', by omega, by omega, ?_⟩
    · have hh' : M.trans c.q (c.f c.p) = .halt := hh
      rw [hM'] at hh'
      exact nomatch hh'
    · rw [nodeAt_stepR hM' i j']
      exact hv

/-- In a halting run no node is labelled `0`. -/
theorem live (hcheck : check M a b tgL tgR lab B = true) {c : PConf m n} {T : Nat}
    (hT : HaltsAt M c T) (β : Int) :
    ∀ (k t : Nat), t + k = T → ∀ i j : Nat, (iter M t c).p = β - a + 1 + i →
      (iter M t c).p + j = β + 1 + b →
      lab (nodeAt (iter M t c).f (iter M t c).q (iter M t c).p i j) ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro t ht i j hp hp' h0
    rw [Nat.add_zero] at ht
    subst ht
    exact (zero_step hcheck β _ hp hp' h0).1 hT.halt
  | succ k ih =>
    intro t ht i j hp hp' h0
    obtain ⟨_, i', j', h1, h2, h3⟩ := zero_step hcheck β _ hp hp' h0
    exact ih (t + 1) (by omega) i' j' h1 h2 h3

/-- What holds of a halting run, seen through the window at `β`, when it has
    made `L` crossings of `β` from right to left: with the head in the window,
    `L` and the label of the node together are at most `B`; with the head
    outside, the same for every node it can come back in. -/
def Inv (a b : Nat) (tgL tgR : List (Fin m)) (lab : Node m n → Nat) (B : Nat) (β : Int)
    (c : PConf m n) (L : Nat) : Prop :=
  L ≤ B ∧
  (∀ i j : Nat, c.p = β - a + 1 + i → c.p + j = β + 1 + b →
    L + lab (nodeAt c.f c.q c.p i j) ≤ B) ∧
  (c.p < β - a + 1 → ∀ r', r' ∈ tgR →
    lab (nodeAt c.f r' (β - a + 1) 0 (a + b)) = 0 ∨
      L + lab (nodeAt c.f r' (β - a + 1) 0 (a + b)) ≤ B) ∧
  (β + 1 + b < c.p → ∀ r', r' ∈ tgL →
    lab (nodeAt c.f r' (β + 1 + b) (a + b) 0) = 0 ∨
      L + lab (nodeAt c.f r' (β + 1 + b) (a + b) 0) ≤ B)

theorem inv_init (hcheck : check M a b tgL tgR lab B = true) (β : Int) (c : PConf m n) :
    Inv a b tgL tgR lab B β c 0 := by
  refine ⟨Nat.zero_le B, ?_, ?_, ?_⟩
  · intro i j hp hp'
    rw [Nat.zero_add]
    exact checkNode_le (check_node hcheck c.f c.q c.p (by omega))
  · intro _ r' _
    rw [Nat.zero_add]
    exact Or.inr (checkNode_le (check_node hcheck c.f r' _ (by omega)))
  · intro _ r' _
    rw [Nat.zero_add]
    exact Or.inr (checkNode_le (check_node hcheck c.f r' _ (by omega)))

/-- One step of a halting run keeps the invariant, with the crossing counted
    if the step makes one. -/
theorem inv_step (hcheck : check M a b tgL tgR lab B = true)
    (hL : ∀ q s w p, M.trans q s = .step w .L p → p ∈ tgL)
    (hR : ∀ q s w p, M.trans q s = .step w .R p → p ∈ tgR)
    (β : Int) (c : PConf m n) (L : Nat) (hnh : ¬ halting M c)
    (hlive : ∀ i j : Nat, c.p = β - a + 1 + i → c.p + j = β + 1 + b →
      lab (nodeAt c.f c.q c.p i j) ≠ 0)
    (hlive' : ∀ i j : Nat, (next M c).p = β - a + 1 + i → (next M c).p + j = β + 1 + b →
      lab (nodeAt (next M c).f (next M c).q (next M c).p i j) ≠ 0)
    (h : Inv a b tgL tgR lab B β c L) :
    Inv a b tgL tgR lab B β (next M c)
      (L + if β < c.p ∧ ¬ β < (next M c).p then 1 else 0) := by
  obtain ⟨hB, hin, houtL, houtR⟩ := h
  cases hM : M.trans c.q (c.f c.p) with
  | halt => exact absurd hM hnh
  | step w d q' =>
    have hq' : (next M c).q = q' := next_q_of_step hM
    have hfn : ∀ x, x ≠ c.p → (next M c).f x = c.f x := fun x hx => next_f_of_ne M c hx
    have hpn := next_p M c
    by_cases hleft : c.p < β - a + 1
    · -- The head is left of the window.
      have hx : ¬ (β < c.p ∧ ¬ β < (next M c).p) := by omega
      rw [if_neg hx, Nat.add_zero]
      clear hx
      have hcong : ∀ r' : Fin m, nodeAt (next M c).f r' (β - a + 1) 0 (a + b) =
          nodeAt c.f r' (β - a + 1) 0 (a + b) :=
        fun r' => nodeAt_congr r' _ 0 (a + b) fun x h1 _ => hfn x (by omega)
      refine ⟨hB, ?_, ?_, ?_⟩
      · intro i j hp hp'
        have hi : i = 0 := by omega
        have hj : j = a + b := by omega
        subst hi hj
        have hd : d = .R := by
          cases d with
          | R => rfl
          | L =>
            have hpl : (next M c).p = c.p - 1 := next_p_of_step hM
            omega
        subst hd
        have hmem := hR _ _ _ _ hM
        have e : nodeAt (next M c).f (next M c).q (next M c).p 0 (a + b) =
            nodeAt c.f q' (β - a + 1) 0 (a + b) := by
          rw [hq', show (next M c).p = β - a + 1 by omega]
          exact hcong q'
        have hl := hlive' 0 (a + b) hp hp'
        rw [e] at hl ⊢
        exact (houtL hleft q' hmem).resolve_left hl
      · intro _ r' hr'
        rw [hcong r']
        exact houtL hleft r' hr'
      · intro hgt
        omega
    · by_cases hright : β + 1 + b < c.p
      · -- The head is right of the window.
        have hx : ¬ (β < c.p ∧ ¬ β < (next M c).p) := by omega
        rw [if_neg hx, Nat.add_zero]
        clear hx
        have hcong : ∀ r' : Fin m, nodeAt (next M c).f r' (β + 1 + b) (a + b) 0 =
            nodeAt c.f r' (β + 1 + b) (a + b) 0 :=
          fun r' => nodeAt_congr r' _ (a + b) 0 fun x _ h2 => hfn x (by omega)
        refine ⟨hB, ?_, ?_, ?_⟩
        · intro i j hp hp'
          have hj : j = 0 := by omega
          have hi : i = a + b := by omega
          subst hi hj
          have hd : d = .L := by
            cases d with
            | L => rfl
            | R =>
              have hpl : (next M c).p = c.p + 1 := next_p_of_step hM
              omega
          subst hd
          have hmem := hL _ _ _ _ hM
          have e : nodeAt (next M c).f (next M c).q (next M c).p (a + b) 0 =
              nodeAt c.f q' (β + 1 + b) (a + b) 0 := by
            rw [hq', show (next M c).p = β + 1 + b by omega]
            exact hcong q'
          have hl := hlive' (a + b) 0 hp hp'
          rw [e] at hl ⊢
          exact (houtR hright q' hmem).resolve_left hl
        · intro hlt
          omega
        · intro _ r' hr'
          rw [hcong r']
          exact houtR hright r' hr'
      · -- The head is in the window.
        obtain ⟨i, hi⟩ : ∃ i : Nat, c.p = β - a + 1 + i :=
          ⟨(c.p - (β - a + 1)).toNat, by omega⟩
        obtain ⟨j, hj⟩ : ∃ j : Nat, c.p + j = β + 1 + b := ⟨(β + 1 + b - c.p).toNat, by omega⟩
        have hu := check_node hcheck c.f c.q c.p (show i + j = a + b by omega)
        have hl := hlive i j hi hj
        have hpot := hin i j hi hj
        cases d with
        | L =>
          have hpl : (next M c).p = c.p - 1 := next_p_of_step hM
          have hck := checkNode_L hu hl hM
          have hexit : i = 0 → ∀ r', r' ∈ tgR → lab (entryL r' w (nodeAt c.f c.q c.p i j)) = 0 ∨
              lab (entryL r' w (nodeAt c.f c.q c.p i j)) + (if i = a then 1 else 0) ≤
                lab (nodeAt c.f c.q c.p i j) := hck.1
          have hinner : i ≠ 0 → lab (stepL w q' (nodeAt c.f c.q c.p i j)) = 0 ∨
              lab (stepL w q' (nodeAt c.f c.q c.p i j)) + (if i = a then 1 else 0) ≤
                lab (nodeAt c.f c.q c.p i j) := hck.2
          have hx : (if β < c.p ∧ ¬ β < (next M c).p then 1 else 0) =
              (if i = a then 1 else 0) := by
            by_cases hia : i = a
            · rw [if_pos hia, if_pos ⟨by omega, by omega⟩]
            · rw [if_neg hia, if_neg (by omega)]
          rw [hx]
          clear hx
          have hx1 : (if i = a then 1 else 0) ≤ 1 := by
            by_cases hia : i = a
            · rw [if_pos hia]; exact Nat.le_refl 1
            · rw [if_neg hia]; exact Nat.zero_le 1
          by_cases hi0 : i = 0
          · -- It leaves on the left.
            have hex := hexit hi0
            clear hexit hinner hck
            refine ⟨by omega, ?_, ?_, ?_⟩
            · intro i2 j2 hp2 _
              omega
            · intro _ r' hr'
              have e : nodeAt (next M c).f r' (β - a + 1) 0 (a + b) =
                  entryL r' w (nodeAt c.f c.q c.p i j) := by
                rw [show β - a + 1 = c.p by omega, show a + b = j by omega, hi0]
                exact nodeAt_entryL hM r' j
              rw [e]
              rcases hex r' hr' with h0 | h1
              · exact Or.inl h0
              · exact Or.inr (by omega)
            · intro hgt
              omega
          · -- It stays in the window.
            obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            have e := nodeAt_stepL hM i' j
            have hl' := hlive' i' (j + 1) (by omega) (by omega)
            rw [e] at hl'
            have hv := (hinner hi0).resolve_left hl'
            clear hexit hinner hck
            refine ⟨by omega, ?_, ?_, ?_⟩
            · intro i2 j2 hp2 hp2'
              have h1 : i2 = i' := by omega
              have h2 : j2 = j + 1 := by omega
              subst h1 h2
              rw [e]
              omega
            · intro hlt
              omega
            · intro hgt
              omega
        | R =>
          have hpl : (next M c).p = c.p + 1 := next_p_of_step hM
          have hck := checkNode_R hu hl hM
          have hexit : j = 0 → ∀ r', r' ∈ tgL → lab (entryR r' w (nodeAt c.f c.q c.p i j)) = 0 ∨
              lab (entryR r' w (nodeAt c.f c.q c.p i j)) + 0 ≤
                lab (nodeAt c.f c.q c.p i j) := hck.1
          have hinner : j ≠ 0 → lab (stepR w q' (nodeAt c.f c.q c.p i j)) = 0 ∨
              lab (stepR w q' (nodeAt c.f c.q c.p i j)) + 0 ≤
                lab (nodeAt c.f c.q c.p i j) := hck.2
          have hx : ¬ (β < c.p ∧ ¬ β < (next M c).p) := by omega
          rw [if_neg hx, Nat.add_zero]
          clear hx
          by_cases hj0 : j = 0
          · -- It leaves on the right.
            have hex := hexit hj0
            clear hexit hinner hck
            refine ⟨hB, ?_, ?_, ?_⟩
            · intro i2 j2 _ hp2'
              omega
            · intro hlt
              omega
            · intro _ r' hr'
              have e : nodeAt (next M c).f r' (β + 1 + b) (a + b) 0 =
                  entryR r' w (nodeAt c.f c.q c.p i j) := by
                rw [show β + 1 + b = c.p by omega, show a + b = i by omega, hj0]
                exact nodeAt_entryR hM r' i
              rw [e]
              rcases hex r' hr' with h0 | h1
              · exact Or.inl h0
              · exact Or.inr (by omega)
          · -- It stays in the window.
            obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
            have e := nodeAt_stepR hM i j'
            have hl' := hlive' (i + 1) j' (by omega) (by omega)
            rw [e] at hl'
            have hv := (hinner hj0).resolve_left hl'
            clear hexit hinner hck
            refine ⟨hB, ?_, ?_, ?_⟩
            · intro i2 j2 hp2 hp2'
              have h1 : i2 = i + 1 := by omega
              have h2 : j2 = j' := by omega
              subst h1 h2
              rw [e]
              omega
            · intro hlt
              omega
            · intro hgt
              omega

/-- The invariant holds all along a halting run. -/
theorem inv_all (hcheck : check M a b tgL tgR lab B = true)
    (hL : ∀ q s w p, M.trans q s = .step w .L p → p ∈ tgL)
    (hR : ∀ q s w p, M.trans q s = .step w .R p → p ∈ tgR)
    {c : PConf m n} {T : Nat} (hT : HaltsAt M c T) (β : Int) :
    ∀ t, t ≤ T → Inv a b tgL tgR lab B β (iter M t c) (lcross M c β t)
  | 0, _ => inv_init hcheck β c
  | t + 1, ht =>
    inv_step hcheck hL hR β (iter M t c) (lcross M c β t) (hT.before t (by omega))
      (fun i j h1 h2 => live hcheck hT β (T - t) t (by omega) i j h1 h2)
      (fun i j h1 h2 => live hcheck hT β (T - (t + 1)) (t + 1) (by omega) i j h1 h2)
      (inv_all hcheck hL hR hT β t (by omega))

/-- A machine with labels that pass the check crosses every boundary at most
    `2 · B + 1` times before it halts. -/
theorem bounded (hcheck : check M a b tgL tgR lab B = true)
    (hL : ∀ q s w p, M.trans q s = .step w .L p → p ∈ tgL)
    (hR : ∀ q s w p, M.trans q s = .step w .R p → p ∈ tgR) :
    Crossing.Bounded M (2 * B + 1) :=
  bounded_of_lcross M B fun _ T hT β => (inv_all hcheck hL hR hT β T (Nat.le_refl T)).1

end Sound

/-! ## Computing the labels

Nothing below this heading is used by a proof except through `check`. -/

/-- The states that instructions moving in direction `d` lead to. -/
def tgt (M : TM m n) (d : Dir) : List (Fin m) :=
  (List.finRange m).filter fun p =>
    (List.finRange m).any fun q => (List.finRange n).any fun s =>
      match M.trans q s with
      | .halt => false
      | .step _ d' p' => decide (d' = d) && decide (p' = p)

theorem mem_tgt {M : TM m n} {q : Fin m} {s w : Fin n} {d : Dir} {p : Fin m}
    (h : M.trans q s = .step w d p) : p ∈ tgt M d := by
  refine List.mem_filter.2 ⟨List.mem_finRange p, ?_⟩
  refine List.any_eq_true.2 ⟨q, List.mem_finRange q, ?_⟩
  refine List.any_eq_true.2 ⟨s, List.mem_finRange s, ?_⟩
  simp only [h, decide_true, Bool.and_self]

/-- What becomes of a node followed inside the window: the machine halts, or
    never leaves the window, or leaves it on one side. `x` counts the
    crossings of the boundary from right to left on the way, and `e` is the
    window as it is left, the cell the head was on as the lowest digit. -/
inductive Out where
  | halt (x : Nat)
  | loop
  | exitL (x e : Nat)
  | exitR (x e : Nat)

/-- Whether two nodes of one window are the same. -/
def sameNode (u v : Node m n) : Bool :=
  Nat.beq u.i v.i && Nat.beq u.l v.l && Nat.beq u.r v.r && Nat.beq u.s.val v.s.val &&
    Nat.beq u.q.val v.q.val

section Labels

variable [NeZero n]

/-- Follow `u` inside the window for at most `fuel` steps. A node seen before
    means a loop; `sv` is the node compared against, replaced at steps
    `1, 2, 4, 8, …` (Brent's cycle detection, with `lam` the steps since the
    last replacement and `pow` the steps until the next). -/
def follow (M : TM m n) (a : Nat) : Nat → Node m n → Nat → Node m n → Nat → Nat → Out
  | 0, _, _, _, _, _ => .loop
  | fuel + 1, u, x, sv, lam, pow =>
    match M.trans u.q u.s with
    | .halt => .halt x
    | .step w .L q' =>
      if u.i = 0 then .exitL (if u.i = a then x + 1 else x) (w.val + n * u.r)
      else if sameNode (stepL w q' u) sv then .loop
      else if lam + 1 = pow then
        follow M a fuel (stepL w q' u) (if u.i = a then x + 1 else x) (stepL w q' u) 0 (2 * pow)
      else follow M a fuel (stepL w q' u) (if u.i = a then x + 1 else x) sv (lam + 1) pow
    | .step w .R q' =>
      if u.j = 0 then .exitR x (w.val + n * u.l)
      else if sameNode (stepR w q' u) sv then .loop
      else if lam + 1 = pow then follow M a fuel (stepR w q' u) x (stepR w q' u) 0 (2 * pow)
      else follow M a fuel (stepR w q' u) x sv (lam + 1) pow

/-- Entry `idx` of a table packed into one number, `wb` bits an entry. -/
def tabGet (wb tab idx : Nat) : Nat :=
  (tab >>> (idx * wb)) &&& (2 ^ wb - 1)

/-- The label a node needs on account of where the head can come back: the
    largest label among the nodes of re-entry, and at least `1`. `side` is `0`
    for the left and `1` for the right. -/
def exitLab (wb tab side : Nat) (tg : List (Fin m)) (e : Nat) : Nat :=
  tg.foldl (fun acc r' => Nat.max acc (tabGet wb tab ((e * m + r'.val) * 2 + side))) 1

/-- The label of a node from what becomes of it. -/
def labOut (wb tab : Nat) (tgL tgR : List (Fin m)) : Out → Nat
  | .halt x => x + 1
  | .loop => 0
  | .exitL x e => x + exitLab wb tab 0 tgR e
  | .exitR x e => x + exitLab wb tab 1 tgL e

/-- The nodes of re-entry with what becomes of each, and its place in the
    table. -/
def entries (M : TM m n) (a b : Nat) (tgL tgR : List (Fin m)) (fuel : Nat) : List (Nat × Out) :=
  (List.range (n ^ (a + b + 1))).flatMap fun e =>
    (tgR.map fun r' =>
      ((e * m + r'.val) * 2,
        follow M a fuel ⟨r', 0, 0, fin n e, a + b, e / n⟩ 0 ⟨r', 0, 0, fin n e, a + b, e / n⟩ 0 1)) ++
    (tgL.map fun r' =>
      ((e * m + r'.val) * 2 + 1,
        follow M a fuel ⟨r', a + b, e / n, fin n e, 0, 0⟩ 0 ⟨r', a + b, e / n, fin n e, 0, 0⟩ 0 1))

/-- One pass over the table: every entry is set to the label its node needs
    given the table so far. `none` if a label passes `B`. -/
def sweep (wb B : Nat) (tgL tgR : List (Fin m)) (es : List (Nat × Out)) (tab : Nat) :
    Option Nat :=
  es.foldl (fun acc eo =>
    match acc with
    | none => none
    | some t =>
      match labOut wb t tgL tgR eo.2, tabGet wb t eo.1 with
      | v, old =>
        if B < v then none
        else if v = old then some t
        else some (t - (old <<< (eo.1 * wb)) + (v <<< (eo.1 * wb)))) (some tab)

/-- Passes until the table no longer changes, at most `k` of them. -/
def relax (wb B : Nat) (tgL tgR : List (Fin m)) (es : List (Nat × Out)) : Nat → Nat → Option Nat
  | 0, _ => none
  | k + 1, tab =>
    match sweep wb B tgL tgR es tab with
    | none => none
    | some tab' => if tab' = tab then some tab else relax wb B tgL tgR es k tab'

/-- The label of any node, from the table. -/
def autoLab (M : TM m n) (a : Nat) (tgL tgR : List (Fin m)) (wb tab fuel : Nat) (u : Node m n) :
    Nat :=
  labOut wb tab tgL tgR (follow M a fuel u 0 u 0 1)

end Labels

/-! ## The test and the family -/

/-- The bound on labels: one more than the number of nodes with the head just
    right of the boundary. -/
def labBound (m n a b : Nat) : Nat :=
  m * n ^ (a + b + 1) + 1

/-- How far the search for labels goes before it gives up. Labels that pass
    the check may be as large as `labBound`, but in a window of more than two
    cells that is far more than any machine was seen to need, and a machine
    with no labels is only found out by climbing to the limit. -/
def labCap (m n a b : Nat) : Nat :=
  Nat.min (labBound m n a b) (8 * (a + b + 1) + 8)

variable [NeZero n]

/-- The window test for crossings from right to left, with `a` cells left of
    the boundary and `b + 1` right of it. -/
def winTest (M : TM m n) (a b : Nat) : Bool :=
  match relax (Nat.log2 (labBound m n a b) + 1) (labCap m n a b) (tgt M .L) (tgt M .R)
      (entries M a b (tgt M .L) (tgt M .R) (4 * (m * (a + b + 1) * n ^ (a + b + 1)) + 8))
      (4 * labCap m n a b + 16) 0 with
  | none => false
  | some tab =>
    check M a b (tgt M .L) (tgt M .R)
      (autoLab M a (tgt M .L) (tgt M .R) (Nat.log2 (labBound m n a b) + 1) tab
        (4 * (m * (a + b + 1) * n ^ (a + b + 1)) + 8))
      (labBound m n a b)

/-- A machine that passes the window test crosses every boundary a bounded
    number of times before it halts. -/
theorem bounded_of_winTest (M : TM m n) (a b : Nat) (h : winTest M a b = true) :
    Crossing.Bounded M (2 * labBound m n a b + 1) := by
  unfold winTest at h
  split at h
  · exact absurd h Bool.false_ne_true
  · exact bounded h (fun _ _ _ _ hM => mem_tgt hM) (fun _ _ _ _ hM => mem_tgt hM)

/-- The decider for a machine that passes the window test or whose mirror
    image does. -/
def decide (a b : Nat) (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  if winTest M a b then Crossing.decide (2 * labBound m n a b + 1) M q t
  else Crossing.decide (2 * labBound m n a b + 1) M.reflect q t.reflect

/-- Halting is decidable for every machine that passes the window test or
    whose mirror image does. -/
theorem machineDecidedBy (a b : Nat) (M : TM m n)
    (h : (winTest M a b || winTest M.reflect a b) = true) :
    MachineDecidedBy M (decide a b M) := by
  intro q t
  unfold decide
  cases hW : winTest M a b with
  | true => exact Crossing.machineDecidedBy M _ (bounded_of_winTest M a b hW) q t
  | false =>
    rw [hW, Bool.false_or] at h
    have hd := Crossing.machineDecidedBy M.reflect _ (bounded_of_winTest M.reflect a b h) q
      t.reflect
    exact hd.trans (haltsFrom_reflect M q t)

/-- The machines that pass the window test with `a` cells left of the boundary
    and `b + 1` right of it, or whose mirror image does. -/
def family (a b : Nat) : Family m n where
  test M := winTest M a b || winTest M.reflect a b
  decide := decide a b
  sound := machineDecidedBy a b

/-- The one-cell test: the window is the one cell right of the boundary. -/
def cell : Family m n :=
  family 0 0

/-- The window of `K` cells on each side of the boundary, for `K ≥ 1`. -/
def radius (K : Nat) : Family m n :=
  family K (K - 1)

end Window

end Utmost
