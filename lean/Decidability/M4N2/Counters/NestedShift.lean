/-!
# The nested counter's shift rule

`1LA0LB_1LC0RD_1LA---_0RB1RD` (`Nested.lean`) goes from one visit in `D` to the right frontier
to the next by a rule on the tape's word. In run-length form the word is a list
`r₀ :: g₀ :: r₁ :: g₁ :: … :: r_k`: runs of `1`s (`rᵢ ≥ 1` cells) alternating with gaps of
`0`s (`gᵢ + 1` cells). The rule (`step`) takes the rightmost run of two or more:

- a gap of one cell (`g = 0`) right of it halts; no such run is the closed set;
- otherwise the run loses two cells, a gap of three cells (value `2`) and the rest follow, and a
  run of one is appended: `… r g … ↦ … (r - 2) 2 g … 1`;
- if the run had exactly two cells it vanishes: its two neighbouring gaps merge with it into one
  gap, `… g r=2 g' … ↦ … (g + 3) g' … 1`, which turns every later gap into a run and every later
  run into a gap. At the left end (`lv`, a *left vanish*) the merged gap is blank.

`step` reads the list from the right by recursion on its tail. `terminates` says the rule has no
infinite chain on run-length lists (odd length, runs at least one cell). The notes are
`decidability/targets/4x2-nested-counter.md` §6.
-/

namespace Decidability.M4N2.Counters.NestedShift

/-- What one application of the rule does. `lv` marks a left vanish. -/
inductive Out where
  | halt
  | closed
  | next (e : List Nat) (lv : Bool)
  deriving Repr, DecidableEq

/-- The rule on run-length lists. -/
def step : List Nat → Out
  | [] => .closed
  | [r] => if 3 ≤ r then .next [r - 2, 2, 1] false else if r = 2 then .next [1] true else .closed
  | r :: g :: e =>
    match step e with
    | .halt => .halt
    | .next e' false => .next (r :: g :: e') false
    | .next e' true => .next (r :: (g + 3) :: e') false
    | .closed =>
      if g = 0 then .halt
      else if 3 ≤ r then .next ((r - 2) :: 2 :: (g :: e ++ [1])) false
      else if r = 2 then .next (g :: e ++ [1]) true
      else .closed

/-- Run-length lists: odd length, every run at least one cell. -/
inductive Valid : List Nat → Prop
  | one (r : Nat) : 1 ≤ r → Valid [r]
  | cons (r g : Nat) (e : List Nat) : 1 ≤ r → Valid e → Valid (r :: g :: e)

/-- `e'` follows `e` under the rule. -/
def Succ (e' e : List Nat) : Prop := ∃ lv, step e = .next e' lv

/-! ## Runs of the rule -/

/-- `Star e e' m`: `e` reaches `e'` in zero or more steps, `m` of them left vanishes. -/
inductive Star : List Nat → List Nat → Nat → Prop
  | refl (e : List Nat) : Star e e 0
  | stepF {e e₁ e₂ : List Nat} {m : Nat} : step e = .next e₁ false → Star e₁ e₂ m → Star e e₂ m
  | stepT {e e₁ e₂ : List Nat} {m : Nat} : step e = .next e₁ true → Star e₁ e₂ m →
      Star e e₂ (m + 1)

theorem Star.trans {a b c : List Nat} {m n : Nat} (h₁ : Star a b m) (h₂ : Star b c n) :
    Star a c (m + n) := by
  induction h₁ with
  | refl => simpa using h₂
  | stepF h _ ih => exact .stepF h (ih h₂)
  | stepT h _ ih =>
    have := Star.stepT h (ih h₂)
    rwa [Nat.add_right_comm] at this

/-- Suffix isolation: a tail runs as it would alone, each of its left vanishes adding 3 to the
gap in front of it. -/
theorem Star.cons {e e' : List Nat} {m : Nat} (h : Star e e' m) (r g : Nat) :
    Star (r :: g :: e) (r :: (g + 3 * m) :: e') 0 := by
  induction h generalizing g with
  | refl => simpa using Star.refl (r :: g :: _)
  | stepF h _ ih => exact .stepF (by simp [step, h]) (ih g)
  | @stepT _ _ _ k h _ ih =>
    have := ih (g + 3)
    rw [show g + 3 + 3 * k = g + 3 * (k + 1) by omega] at this
    exact .stepF (by simp [step, h]) this

theorem acc_of_star {e e' : List Nat} {m : Nat} (h : Star e e' m) (ha : Acc Succ e') :
    Acc Succ e := by
  induction h with
  | refl => exact ha
  | stepF h _ ih | stepT h _ ih =>
    refine ⟨_, fun y ⟨lv, hy⟩ => ?_⟩
    rw [h] at hy
    cases hy
    exact ih ha

theorem acc_of_stop {e : List Nat} (h : step e = .closed ∨ step e = .halt) : Acc Succ e :=
  ⟨_, fun y ⟨lv, hy⟩ => by rcases h with h | h <;> rw [h] at hy <;> cases hy⟩

/-- Runs to a stop are unique (the rule is a function). -/
theorem Star.det {e a b : List Nat} {m n : Nat} (h₁ : Star e a m) (h₂ : Star e b n)
    (ha : step a = .closed) (hb : step b = .closed) : a = b ∧ m = n := by
  induction h₁ generalizing n with
  | refl =>
    cases h₂ with
    | refl => exact ⟨rfl, rfl⟩
    | stepF h _ => rw [ha] at h; cases h
    | stepT h _ => rw [ha] at h; cases h
  | stepF h _ ih =>
    cases h₂ with
    | refl => rw [hb] at h; cases h
    | stepF h' t => rw [h] at h'; cases h'; exact ih t ha
    | stepT h' _ => rw [h] at h'; cases h'
  | stepT h _ ih =>
    cases h₂ with
    | refl => rw [hb] at h; cases h
    | stepF h' _ => rw [h] at h'; cases h'
    | stepT h' t => rw [h] at h'; cases h'; have := ih t ha; exact ⟨this.1, by omega⟩

/-! ## Gap-two lists and closed lists -/

/-- Positive entries. -/
def Pos (l : List Nat) : Prop := ∀ x ∈ l, 1 ≤ x

theorem pos_nil : Pos [] := by simp [Pos]

theorem pos_cons {x : Nat} {l : List Nat} : Pos (x :: l) ↔ 1 ≤ x ∧ Pos l := by
  simp [Pos]

/-- Runs `D`, every gap two cells, and a final gap of two cells and run of one. -/
def st : List Nat → List Nat
  | [] => [1]
  | a :: D => a :: 1 :: st D

/-- The closed list with gaps `D`: every run one cell. -/
def cl : List Nat → List Nat
  | [] => [1]
  | d :: D => 1 :: d :: cl D

theorem step_cl : ∀ {D : List Nat}, Pos D → step (cl D) = .closed
  | [], _ => rfl
  | d :: D, h => by
    rw [pos_cons] at h
    simp [cl, step, step_cl h.2]
    omega

theorem cl_append_one : ∀ D : List Nat, cl D ++ [1] = 1 :: st D
  | [] => rfl
  | d :: D => by simp [cl, st, cl_append_one D]

theorem cl_inj : ∀ {D D' : List Nat}, cl D = cl D' → D = D'
  | [], [], _ => rfl
  | [], _ :: D', h => by cases D' <;> simp [cl] at h
  | _ :: D, [], h => by cases D <;> simp [cl] at h
  | d :: D, d' :: D', h => by
    simp only [cl, List.cons.injEq, true_and] at h
    rw [h.1, cl_inj h.2]

/-- `F(D) = (m, D')`: `st D` runs to the closed list with gaps `D'` after `m` left vanishes. -/
def Ev (D : List Nat) (m : Nat) (D' : List Nat) : Prop := Pos D' ∧ Star (st D) (cl D') m

/-- `G(r, g, D) = (m, D')`: the run from `r :: g :: cl D`. -/
def EvG (r g : Nat) (D : List Nat) (m : Nat) (D' : List Nat) : Prop :=
  Pos D' ∧ Star (r :: g :: cl D) (cl D') m

theorem ev_nil : Ev [] 0 [] := ⟨pos_nil, .refl _⟩

theorem ev_cons {a : Nat} {D D' D'' : List Nat} {m n : Nat} (h₁ : Ev D m D')
    (h₂ : EvG a (1 + 3 * m) D' n D'') : Ev (a :: D) n D'' :=
  ⟨h₂.1, by simpa [st] using (h₁.2.cons a 1).trans h₂.2⟩

theorem evg_one {g : Nat} {D : List Nat} (h : Pos (g :: D)) : EvG 1 g D 0 (g :: D) :=
  ⟨h, .refl _⟩

theorem step_two {g : Nat} {D : List Nat} (h : Pos (g :: D)) :
    step (2 :: g :: cl D) = .next (st (g :: D)) true := by
  rw [pos_cons] at h
  simp [step, step_cl h.2, st, ← cl_append_one]
  omega

theorem step_big {r g : Nat} {D : List Nat} (hr : 3 ≤ r) (h : Pos (g :: D)) :
    step (r :: g :: cl D) = .next ((r - 2) :: 2 :: st (g :: D)) false := by
  rw [pos_cons] at h
  simp [step, step_cl h.2, st, ← cl_append_one, hr]
  omega

theorem evg_two {g : Nat} {D D' : List Nat} {m : Nat} (hp : Pos (g :: D)) (h : Ev (g :: D) m D') :
    EvG 2 g D (m + 1) D' :=
  ⟨h.1, .stepT (step_two hp) h.2⟩

theorem evg_big {r g : Nat} {D D' D'' : List Nat} {m n : Nat} (hr : 3 ≤ r) (hp : Pos (g :: D))
    (h₁ : Ev (g :: D) m D') (h₂ : EvG (r - 2) (2 + 3 * m) D' n D'') : EvG r g D n D'' :=
  ⟨h₂.1, .stepF (step_big hr hp) (by simpa using (h₁.2.cons (r - 2) 2).trans h₂.2)⟩

theorem ev_det {D D₁ D₂ : List Nat} {m₁ m₂ : Nat} (h₁ : Ev D m₁ D₁) (h₂ : Ev D m₂ D₂) :
    m₁ = m₂ ∧ D₁ = D₂ := by
  have := h₁.2.det h₂.2 (step_cl h₁.1) (step_cl h₂.1)
  exact ⟨this.2, cl_inj this.1⟩

/-! ## Trailing `1`s and `5`s -/

/-- Every entry is `1` or `5`. -/
def Junk (l : List Nat) : Prop := ∀ x ∈ l, x = 1 ∨ x = 5

/-- Drop the trailing entries in `{1, 5}`. -/
def trim : List Nat → List Nat
  | [] => []
  | x :: l => if trim l = [] ∧ (x = 1 ∨ x = 5) then [] else x :: trim l

theorem trim_cons (x : Nat) (l : List Nat) :
    trim (x :: l) = if trim l = [] ∧ (x = 1 ∨ x = 5) then [] else x :: trim l := rfl

theorem trim_idem : ∀ l : List Nat, trim (trim l) = trim l
  | [] => rfl
  | x :: l => by
    rw [trim_cons]
    split
    · rfl
    · next h => rw [trim_cons, trim_idem l, if_neg h]

theorem trim_cons_trim (x : Nat) (l : List Nat) : trim (x :: trim l) = trim (x :: l) := by
  rw [trim_cons, trim_cons, trim_idem]

theorem trim_eq_nil : ∀ {l : List Nat}, trim l = [] ↔ Junk l
  | [] => by simp [trim, Junk]
  | x :: l => by
    rw [trim_cons]
    have ih := @trim_eq_nil l
    split
    · next h => simp only [true_iff]; intro y hy; simp at hy; rcases hy with rfl | hy
                · exact h.2
                · exact ih.1 h.1 y hy
    · next h => simp only [reduceCtorEq, false_iff]
                intro hj; apply h
                exact ⟨ih.2 (fun y hy => hj y (by simp [hy])), hj x (by simp)⟩

theorem mem_of_mem_trim : ∀ {l : List Nat} {x : Nat}, x ∈ trim l → x ∈ l
  | [], _, h => by simp [trim] at h
  | y :: l, x, h => by
    rw [trim_cons] at h
    split at h
    · simp at h
    · simp at h; rcases h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (mem_of_mem_trim h)

theorem trim_eq_cons {X P : List Nat} {a : Nat} (h : trim X = a :: P) :
    ∃ Y, X = a :: Y ∧ trim Y = P := by
  cases X with
  | nil => simp [trim] at h
  | cons x Y =>
    rw [trim_cons] at h
    split at h
    · cases h
    · simp at h; exact ⟨Y, by rw [h.1], h.2⟩

/-- The lists the reduced recursion works on: positive, no trailing `1` or `5`. -/
def InL (l : List Nat) : Prop := Pos l ∧ trim l = l

theorem inL_nil : InL [] := ⟨pos_nil, rfl⟩

theorem inL_trim {l : List Nat} (h : Pos l) : InL (trim l) :=
  ⟨fun x hx => h x (mem_of_mem_trim hx), trim_idem l⟩

theorem inL_tail {a : Nat} {P : List Nat} (h : InL (a :: P)) : InL P := by
  refine ⟨(pos_cons.1 h.1).2, ?_⟩
  have h2 := h.2
  rw [trim_cons] at h2
  split at h2
  · cases h2
  · simp at h2; exact h2

/-- In an `InL` list a head `1` or `5` is followed by more. -/
theorem inL_junk_head {a : Nat} {P : List Nat} (h : InL (a :: P)) (ha : a = 1 ∨ a = 5) :
    P ≠ [] := by
  intro hP
  subst hP
  have h2 := h.2
  simp [trim, ha] at h2

/-- Number of `5`s. -/
def c5 : List Nat → Nat
  | [] => 0
  | x :: l => (if x = 5 then 1 else 0) + c5 l

/-- Lemma 3: a list of `1`s and `5`s closes with no left vanish, keeping its `5`s. -/
theorem ev_junk : ∀ n T, c5 T ≤ n → Junk T → ∃ T', Junk T' ∧ c5 T' = c5 T ∧ Ev T 0 T' := by
  intro n
  induction n with
  | zero =>
    intro T
    induction T with
    | nil => exact fun _ _ => ⟨[], by simp [Junk], rfl, ev_nil⟩
    | cons x U ih =>
      intro hc hj
      have hx : x = 1 := by
        rcases hj x (by simp) with h | h
        · exact h
        · subst h; simp [c5] at hc
      subst hx
      have hcU : c5 U ≤ 0 := by simpa [c5] using hc
      obtain ⟨U', hj', hc', hev⟩ := ih hcU (fun y hy => hj y (by simp [hy]))
      have hp : Pos (1 :: U') := pos_cons.2 ⟨Nat.le_refl _, fun y hy => by
        rcases hj' y hy with rfl | rfl <;> omega⟩
      refine ⟨1 :: U', ?_, by simp [c5, hc'], ev_cons hev (by simpa using evg_one hp)⟩
      intro y hy; simp at hy; rcases hy with rfl | hy
      · simp
      · exact hj' y hy
  | succ n ihn =>
    intro T
    induction T with
    | nil => exact fun _ _ => ⟨[], by simp [Junk], rfl, ev_nil⟩
    | cons x U ih =>
      intro hc hj
      have hjU : Junk U := fun y hy => hj y (by simp [hy])
      have junk_pos : ∀ {V : List Nat}, Junk V → Pos V := fun hV y hy => by
        rcases hV y hy with rfl | rfl <;> omega
      have junk_cons : ∀ {V : List Nat} {y : Nat}, (y = 1 ∨ y = 5) → Junk V → Junk (y :: V) :=
        fun hy hV z hz => by simp at hz; rcases hz with rfl | hz; exact hy; exact hV z hz
      rcases hj x (by simp) with hx | hx
      · subst hx
        have hcU : c5 U ≤ n + 1 := by simpa [c5] using hc
        obtain ⟨U', hj', hc', hev⟩ := ih hcU hjU
        have hp : Pos (1 :: U') := junk_pos (junk_cons (Or.inl rfl) hj')
        exact ⟨1 :: U', junk_cons (Or.inl rfl) hj', by simp [c5, hc'],
          ev_cons hev (by simpa using evg_one hp)⟩
      · subst hx
        have hcU : c5 U ≤ n := by simp [c5] at hc; omega
        obtain ⟨U₀, hj₀, hc₀, h₀⟩ := ihn U hcU hjU
        obtain ⟨U₁, hj₁, hc₁, h₁⟩ := ihn (1 :: U₀) (by simp [c5]; omega)
          (junk_cons (Or.inl rfl) hj₀)
        obtain ⟨U₂, hj₂, hc₂, h₂⟩ := ihn U₁ (by simp [c5] at hc₁; omega) hj₁
        obtain ⟨U₃, hj₃, hc₃, h₃⟩ := ihn (1 :: U₂) (by simp [c5] at hc₁ ⊢; omega)
          (junk_cons (Or.inl rfl) hj₂)
        have p1U₀ := junk_pos (junk_cons (Or.inl rfl) hj₀)
        have p1U₂ := junk_pos (junk_cons (Or.inl rfl) hj₂)
        have p5U₃ := junk_pos (junk_cons (Or.inr rfl) hj₃)
        have p2U₁ : Pos (2 :: U₁) := pos_cons.2 ⟨by omega, junk_pos hj₁⟩
        -- F(2 :: U₁) = (1, U₃)
        have e2 : Ev (2 :: U₁) 1 U₃ := ev_cons h₂ (by simpa using evg_two p1U₂ h₃)
        -- G(3, 2, U₁) = (0, 5 :: U₃)
        have g3 : EvG 3 2 U₁ 0 (5 :: U₃) := evg_big (by omega) p2U₁ e2 (by simpa using evg_one p5U₃)
        -- G(5, 1, U₀) = (0, 5 :: U₃)
        have g5 : EvG 5 1 U₀ 0 (5 :: U₃) := evg_big (by omega) p1U₀ h₁ (by simpa using g3)
        refine ⟨5 :: U₃, junk_cons (Or.inr rfl) hj₃, ?_, ev_cons h₀ (by simpa using g5)⟩
        simp [c5] at hc₁ hc₃ ⊢; omega

/-! ## The reduced recursion, on lists with the `{1, 5}` tail trimmed -/

/-- `Fbar(Q) = (m, Q')`: every positive list that trims to `Q` runs, with `m` left vanishes, to a
closed list whose gaps trim to `Q'`. -/
def EvB (Q : List Nat) (m : Nat) (Q' : List Nat) : Prop :=
  ∀ X, Pos X → trim X = Q → ∃ X', trim X' = Q' ∧ Ev X m X'

/-- `Gbar(r, R) = (n, Q')`, where `R = trim (g :: D)` is the next list `G(r, g, D)` calls. -/
def EvGB (r : Nat) (R : List Nat) (n : Nat) (Q' : List Nat) : Prop :=
  ∀ g D, Pos (g :: D) → trim (g :: D) = R → ∃ X', trim X' = Q' ∧ EvG r g D n X'

theorem evb_nil : EvB [] 0 [] := by
  intro X _ hX
  obtain ⟨T', hj, _, hev⟩ := ev_junk _ X (Nat.le_refl _) (trim_eq_nil.1 hX)
  exact ⟨T', trim_eq_nil.2 hj, hev⟩

theorem evb_cons {a : Nat} {P P' Q' : List Nat} {m n : Nat} (h₁ : EvB P m P')
    (h₂ : EvGB a (trim ((1 + 3 * m) :: P')) n Q') : EvB (a :: P) n Q' := by
  intro X hX htX
  obtain ⟨Y, rfl, hY⟩ := trim_eq_cons htX
  obtain ⟨Y', hY', hev⟩ := h₁ Y (pos_cons.1 hX).2 hY
  obtain ⟨X', hX', hg⟩ := h₂ (1 + 3 * m) Y' (pos_cons.2 ⟨by omega, hev.1⟩)
    (by rw [← trim_cons_trim, hY'])
  exact ⟨X', hX', ev_cons hev hg⟩

theorem evgb_one (R : List Nat) : EvGB 1 R 0 R :=
  fun g D hp ht => ⟨g :: D, ht, evg_one hp⟩

theorem evgb_two {R Q' : List Nat} {m : Nat} (h : EvB R m Q') : EvGB 2 R (m + 1) Q' := by
  intro g D hp ht
  obtain ⟨X', hX', hev⟩ := h (g :: D) hp ht
  exact ⟨X', hX', evg_two hp hev⟩

theorem evgb_big {r : Nat} {R D' Q' : List Nat} {m n : Nat} (hr : 3 ≤ r) (h₁ : EvB R m D')
    (h₂ : EvGB (r - 2) (trim ((2 + 3 * m) :: D')) n Q') : EvGB r R n Q' := by
  intro g D hp ht
  obtain ⟨X₁, hX₁, hev⟩ := h₁ (g :: D) hp ht
  obtain ⟨X', hX', hg⟩ := h₂ (2 + 3 * m) X₁ (pos_cons.2 ⟨by omega, hev.1⟩)
    (by rw [← trim_cons_trim, hX₁])
  exact ⟨X', hX', evg_big hr hp hev hg⟩

theorem evb_det {Q Q₁ Q₂ : List Nat} {m₁ m₂ : Nat} (hQ : InL Q) (h₁ : EvB Q m₁ Q₁)
    (h₂ : EvB Q m₂ Q₂) : m₁ = m₂ ∧ Q₁ = Q₂ := by
  obtain ⟨X₁, hX₁, e₁⟩ := h₁ Q hQ.1 hQ.2
  obtain ⟨X₂, hX₂, e₂⟩ := h₂ Q hQ.1 hQ.2
  obtain ⟨hm, rfl⟩ := ev_det e₁ e₂
  exact ⟨hm, hX₁ ▸ hX₂⟩

/-! ## The measure `ν(Q) = (s(Q), Q[0])`

In shifted units `sg Q = s(Q) + 2 = 3 |Q| + cls Q`, where `cls` reads the first entry outside
`{1, 5}`: `0` for `2 mod 4`, `1` for `0 mod 4`, `2` for odd, and `cls [] = 1` (so `sg [] = 1`). -/

/-- The class of an entry outside `{1, 5}`. -/
def cH (x : Nat) : Nat := if x % 2 = 1 then 2 else if x % 4 = 0 then 1 else 0

def cls : List Nat → Nat
  | [] => 1
  | x :: l => if x = 1 ∨ x = 5 then cls l else cH x

/-- `s(Q) + 2`. -/
def sg (l : List Nat) : Nat := 3 * l.length + cls l

/-- The head, `0` for the empty list. -/
def hd : List Nat → Nat
  | [] => 0
  | x :: _ => x

theorem cls_le : ∀ l : List Nat, cls l ≤ 2
  | [] => by simp [cls]
  | x :: l => by
    simp only [cls, cH]
    split
    · exact cls_le l
    · split
      · exact Nat.le_refl _
      · split <;> omega

theorem sg_cons (x : Nat) (l : List Nat) :
    sg (x :: l) = if x = 1 ∨ x = 5 then sg l + 3 else 3 * l.length + 3 + cH x := by
  unfold sg
  simp only [cls, List.length_cons]
  split <;> omega

theorem sg_cons_facts (x : Nat) (l : List Nat) :
    ((x = 1 ∨ x = 5) → sg (x :: l) = sg l + 3) ∧
    (x % 2 = 1 → x ≠ 1 → x ≠ 5 → sg (x :: l) = 3 * l.length + 5) ∧
    (x % 4 = 0 → sg (x :: l) = 3 * l.length + 4) ∧
    (x % 4 = 2 → sg (x :: l) = 3 * l.length + 3) := by
  rw [sg_cons]
  unfold cH
  refine ⟨fun h => by rw [if_pos h], fun h1 h2 h3 => ?_, fun h => ?_, fun h => ?_⟩
  · rw [if_neg (by omega), if_pos h1]
  · rw [if_neg (by omega), if_neg (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- What `sg` and `hd` say about an `InL` list, in a form `omega` reads. -/
theorem prof {X : List Nat} (hX : InL X) :
    3 * X.length ≤ sg X ∧ sg X ≤ 3 * X.length + 2 ∧ (X.length = 0 → sg X = 1) ∧
    (0 < X.length → 1 ≤ hd X) ∧
    (0 < X.length → hd X % 4 = 2 → sg X = 3 * X.length) ∧
    (0 < X.length → hd X % 4 = 0 → sg X = 3 * X.length + 1) ∧
    (0 < X.length → hd X % 2 = 1 → hd X ≠ 1 → hd X ≠ 5 → sg X = 3 * X.length + 2) ∧
    (0 < X.length → (hd X = 1 ∨ hd X = 5) → 2 ≤ X.length ∧ sg X = sg X.tail + 3) := by
  have hc := cls_le X
  refine ⟨by unfold sg; omega, by unfold sg; omega, ?_, ?_⟩
  · intro h; rw [List.length_eq_zero_iff.1 h]; rfl
  cases X with
  | nil => simp
  | cons x l =>
    have hx := (pos_cons.1 hX.1).1
    have f := sg_cons_facts x l
    simp only [hd, List.length_cons, List.tail_cons]
    refine ⟨fun _ => hx, fun _ h => by have := f.2.2.2 h; omega,
      fun _ h => by have := f.2.2.1 h; omega, fun _ h1 h2 h3 => by have := f.2.1 h1 h2 h3; omega,
      fun _ h => ⟨?_, f.1 h⟩⟩
    have := List.length_pos_iff.2 (inL_junk_head hX h)
    omega

/-- The list after a call: `trim (g :: D)` for `D` in `InL`. -/
theorem nxf (g : Nat) (D : List Nat) (hg : 1 ≤ g) (hD : InL D) :
    InL (trim (g :: D)) ∧
    ((g = 1 ∨ g = 5) → D.length = 0 → trim (g :: D) = []) ∧
    (¬((g = 1 ∨ g = 5) ∧ D.length = 0) → trim (g :: D) = g :: D) := by
  have ht : trim (g :: D) = if D = [] ∧ (g = 1 ∨ g = 5) then [] else g :: D := by
    rw [trim_cons, hD.2]
  refine ⟨inL_trim (pos_cons.2 ⟨hg, hD.1⟩), fun h1 h2 => ?_, fun h => ?_⟩
  · rw [ht, if_pos ⟨List.length_eq_zero_iff.1 h2, h1⟩]
  · rw [ht, if_neg (fun h' => h ⟨h'.2, by simp [h'.1]⟩)]

/-- The five shapes of an `InL` list, by its head. -/
theorem cases_L {X : List Nat} (hX : InL X) :
    (X.length = 0 ∧ sg X = 1) ∨
    (0 < X.length ∧ (hd X = 1 ∨ hd X = 5) ∧ 2 ≤ X.length ∧ sg X = sg X.tail + 3 ∧
      3 * X.length ≤ sg X ∧ sg X ≤ 3 * X.length + 2) ∨
    (0 < X.length ∧ hd X % 4 = 2 ∧ sg X = 3 * X.length) ∨
    (0 < X.length ∧ hd X % 4 = 0 ∧ sg X = 3 * X.length + 1) ∨
    (0 < X.length ∧ hd X % 2 = 1 ∧ hd X ≠ 1 ∧ hd X ≠ 5 ∧ sg X = 3 * X.length + 2) := by
  have f := prof hX
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := f
  by_cases h0 : X.length = 0
  · exact Or.inl ⟨h0, f3 h0⟩
  have hp : 0 < X.length := by omega
  by_cases hj : hd X = 1 ∨ hd X = 5
  · exact Or.inr (Or.inl ⟨hp, hj, (f8 hp hj).1, (f8 hp hj).2, f1, f2⟩)
  by_cases h2 : hd X % 4 = 2
  · exact Or.inr (Or.inr (Or.inl ⟨hp, h2, f5 hp h2⟩))
  by_cases h4 : hd X % 4 = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, h4, f6 hp h4⟩)))
  have ho : hd X % 2 = 1 := by omega
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, ho, by omega, by omega, f7 hp ho (by omega) (by omega)⟩)))

/-- Bounds every `InL` list meets. -/
theorem bnd {X : List Nat} (hX : InL X) :
    3 * X.length ≤ sg X ∧ sg X ≤ 3 * X.length + 2 ∧ (X.length = 0 → sg X = 1) :=
  ⟨(prof hX).1, (prof hX).2.1, (prof hX).2.2.1⟩

/-- `trim (g :: D)`: empty, or `g :: D`. -/
theorem nx_gen (g : Nat) (D : List Nat) (hg : 1 ≤ g) (hD : InL D) :
    ((g = 1 ∨ g = 5) ∧ D.length = 0 ∧ (trim (g :: D)).length = 0 ∧ sg (trim (g :: D)) = 1) ∨
    (¬((g = 1 ∨ g = 5) ∧ D.length = 0) ∧ (trim (g :: D)).length = D.length + 1 ∧
      hd (trim (g :: D)) = g ∧ sg (trim (g :: D)).tail = sg D ∧ sg (trim (g :: D)) = sg (g :: D)) := by
  obtain ⟨_, hnil, hcons⟩ := nxf g D hg hD
  by_cases hj : (g = 1 ∨ g = 5) ∧ D.length = 0
  · exact Or.inl ⟨hj.1, hj.2, by rw [hnil hj.1 hj.2]; rfl, by rw [hnil hj.1 hj.2]; rfl⟩
  · exact Or.inr ⟨hj, by rw [hcons hj]; rfl, by rw [hcons hj]; rfl, by rw [hcons hj]; rfl,
      by rw [hcons hj]⟩

/-- The list after a call returning `m`, inside `Gbar`: `trim ((2 + 3m) :: D)`. -/
theorem nx2 (m : Nat) (D : List Nat) (hD : InL D) :
    (m = 1 ∧ D.length = 0 ∧ (trim ((2 + 3 * m) :: D)).length = 0 ∧
      sg (trim ((2 + 3 * m) :: D)) = 1) ∨
    ((trim ((2 + 3 * m) :: D)).length = D.length + 1 ∧ hd (trim ((2 + 3 * m) :: D)) = 2 + 3 * m ∧
      sg (trim ((2 + 3 * m) :: D)).tail = sg D ∧
      ((m = 1 ∧ 0 < D.length ∧ sg (trim ((2 + 3 * m) :: D)) = sg D + 3) ∨
       (m % 4 = 0 ∧ sg (trim ((2 + 3 * m) :: D)) = 3 * D.length + 3) ∨
       (m % 4 = 2 ∧ sg (trim ((2 + 3 * m) :: D)) = 3 * D.length + 4) ∨
       (m % 2 = 1 ∧ 3 ≤ m ∧ sg (trim ((2 + 3 * m) :: D)) = 3 * D.length + 5))) := by
  have f := sg_cons_facts (2 + 3 * m) D
  rcases nx_gen (2 + 3 * m) D (by omega) hD with h | ⟨h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨by omega, h.2.1, h.2.2.1, h.2.2.2⟩
  · refine Or.inr ⟨h2, h3, h4, ?_⟩
    rw [h5]
    by_cases hm : m = 1
    · subst hm; exact Or.inl ⟨rfl, by omega, f.1 (by omega)⟩
    by_cases h0 : m % 4 = 0
    · exact Or.inr (Or.inl ⟨h0, f.2.2.2 (by omega)⟩)
    by_cases h2' : m % 4 = 2
    · exact Or.inr (Or.inr (Or.inl ⟨h2', f.2.2.1 (by omega)⟩))
    have ho : m % 2 = 1 := by omega
    exact Or.inr (Or.inr (Or.inr ⟨ho, by omega, f.2.1 (by omega) (by omega) (by omega)⟩))

/-- The first list `Gbar` calls: `trim ((1 + 3m) :: D)`. -/
theorem nx1 (m : Nat) (D : List Nat) (hD : InL D) :
    (m = 0 ∧ D.length = 0 ∧ (trim ((1 + 3 * m) :: D)).length = 0 ∧
      sg (trim ((1 + 3 * m) :: D)) = 1) ∨
    ((trim ((1 + 3 * m) :: D)).length = D.length + 1 ∧ hd (trim ((1 + 3 * m) :: D)) = 1 + 3 * m ∧
      sg (trim ((1 + 3 * m) :: D)).tail = sg D ∧
      ((m = 0 ∧ 0 < D.length ∧ sg (trim ((1 + 3 * m) :: D)) = sg D + 3) ∨
       (m % 4 = 1 ∧ sg (trim ((1 + 3 * m) :: D)) = 3 * D.length + 4) ∨
       (m % 4 = 3 ∧ sg (trim ((1 + 3 * m) :: D)) = 3 * D.length + 3) ∨
       (m % 2 = 0 ∧ 2 ≤ m ∧ sg (trim ((1 + 3 * m) :: D)) = 3 * D.length + 5))) := by
  have f := sg_cons_facts (1 + 3 * m) D
  rcases nx_gen (1 + 3 * m) D (by omega) hD with h | ⟨h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨by omega, h.2.1, h.2.2.1, h.2.2.2⟩
  · refine Or.inr ⟨h2, h3, h4, ?_⟩
    rw [h5]
    by_cases hm : m = 0
    · subst hm; exact Or.inl ⟨rfl, by omega, f.1 (by omega)⟩
    by_cases h1' : m % 4 = 1
    · exact Or.inr (Or.inl ⟨h1', f.2.2.1 (by omega)⟩)
    by_cases h3' : m % 4 = 3
    · exact Or.inr (Or.inr (Or.inl ⟨h3', f.2.2.2 (by omega)⟩))
    have he : m % 2 = 0 := by omega
    exact Or.inr (Or.inr (Or.inr ⟨he, by omega, f.2.1 (by omega) (by omega) (by omega)⟩))

/-- The output bounds `IH(Q)` of the proof (shifted units). -/
structure Post (R : List Nat) (m : Nat) (D : List Nat) : Prop where
  nil : R.length = 0 → m = 0 ∧ D.length = 0
  odd : 0 < R.length → hd R % 2 = 1 → m = 0 ∧ sg D + 2 ≤ sg R
  even : 0 < R.length → hd R % 2 = 0 → 1 ≤ m ∧ sg D + 2 ≤ 3 * R.length ∧
    (3 ≤ m ∨ (hd R % 4 = 2 ∧ 2 ≤ m) → sg D + 5 ≤ 3 * R.length)

/-- `Fbar(Q)` terminates, with the output bounds. -/
def IH (Q : List Nat) : Prop := ∃ m Q', EvB Q m Q' ∧ InL Q' ∧ Post Q m Q'

/-- The invariant at even iterations of `Gbar` (`𝓔_k`). -/
def EI (k : Nat) (R : List Nat) : Prop :=
  sg R ≤ 3 * k ∧ (0 < R.length → hd R % 2 = 0 → sg R + 2 ≤ 3 * k)

/-- The invariant at odd iterations of `Gbar` (`𝓞_k`); the `2 ≤ k` keeps `k = 1` uniform. -/
def OI (k : Nat) (R : List Nat) : Prop :=
  (2 ≤ k ∧ sg R + 2 ≤ 3 * k) ∨ (sg R = 3 * k ∧ hd R = 2 ∧ sg R.tail + 2 ≤ 3 * k)

/-- The calls allowed inside `Gbar` for most heads. -/
def Cl (k : Nat) (R : List Nat) : Prop := sg R < 3 * k ∨ (sg R = 3 * k ∧ hd R ≤ 5)

theorem ei_cl {k : Nat} {R : List Nat} (hk : 1 ≤ k) (hR : InL R) (h : EI k R) : Cl k R := by
  have := prof hR
  unfold EI at h; unfold Cl
  omega

theorem oi_cl {k : Nat} {R : List Nat} (h : OI k R) : Cl k R := by
  unfold OI at h; unfold Cl
  omega

/-! ## The arithmetic of one call -/

theorem sg_nil : sg [] = 1 := rfl

/-- Claim, even to odd. -/
theorem stepE {k m : Nat} {R D : List Nat} (hR : InL R) (hE : EI k R) (hD : InL D)
    (hP : Post R m D) : OI k (trim ((2 + 3 * m) :: D)) := by
  have fD := bnd hD
  have p1 := hP.nil; have p2 := hP.odd; have p3 := hP.even
  unfold EI at hE; unfold OI
  rcases cases_L hR with h | h | h | h | h <;>
  rcases nx2 m D hD with g | ⟨g1, g2, g3, g | g | g | g⟩ <;> omega

/-- Claim, base: the first list `Gbar` calls. -/
theorem base {a m₀ : Nat} {P P₀ : List Nat} (hQ : InL (a :: P)) (hP₀ : InL P₀)
    (hP : Post P m₀ P₀) :
    EI (P.length + 1) (trim ((1 + 3 * m₀) :: P₀)) ∧
    (sg (trim ((1 + 3 * m₀) :: P₀)) = 3 * (P.length + 1) → hd (trim ((1 + 3 * m₀) :: P₀)) = 1) := by
  have fD := bnd hP₀
  have p1 := hP.nil; have p2 := hP.odd; have p3 := hP.even
  unfold EI
  rcases cases_L (inL_tail hQ) with h | h | h | h | h <;>
  rcases nx1 m₀ P₀ hP₀ with g | ⟨g1, g2, g3, g | g | g | g⟩ <;> omega

/-- The case `a = 1` of the proof: for a head in `{1, 5}` the first list called is two below. -/
theorem r0_bound {a m₀ : Nat} {P P₀ : List Nat} (hQ : InL (a :: P)) (ha : a = 1 ∨ a = 5)
    (hP₀ : InL P₀) (hP : Post P m₀ P₀) : sg (trim ((1 + 3 * m₀) :: P₀)) + 2 ≤ sg (a :: P) := by
  have hs := (sg_cons_facts a P).1 ha
  have fD := bnd hP₀
  have p1 := hP.nil; have p2 := hP.odd; have p3 := hP.even
  rcases cases_L (inL_tail hQ) with h | h | h | h | h <;>
  rcases nx1 m₀ P₀ hP₀ with g | ⟨g1, g2, g3, g | g | g | g⟩ <;> omega

/-- Case 3 of the proof: calls on lists of `s ≤ 3k - 4` stay there. -/
theorem next_small {k m : Nat} {R D : List Nat} (hk : 2 ≤ k) (hR : InL R) (hs : sg R + 2 ≤ 3 * k)
    (hD : InL D) (hP : Post R m D) : sg (trim ((2 + 3 * m) :: D)) + 2 ≤ 3 * k := by
  have fD := bnd hD
  have p1 := hP.nil; have p2 := hP.odd; have p3 := hP.even
  rcases cases_L hR with h | h | h | h | h <;>
  rcases nx2 m D hD with g | ⟨g1, g2, g3, g | g | g | g⟩ <;> omega

/-- The 2-head sub-lemma, unrolling `Fbar(2 :: T) = (1, D)` (with its sharper form for Case 2). -/
theorem two_one {k : Nat} {T D : List Nat} (hR : InL (2 :: T)) (hk : T.length + 1 = k)
    (hT : sg T + 2 ≤ 3 * k) (hev : EvB (2 :: T) 1 D)
    (hsub : ∀ X, InL X → sg X + 1 ≤ 3 * k → IH X) :
    (D.length = 0 ∨ sg D + 3 ≤ 3 * k) ∧ (sg T + 3 ≤ 3 * k → D.length = 0 ∨ sg D + 4 ≤ 3 * k) := by
  have hTL := inL_tail hR
  obtain ⟨ma, Da, hea, hDa, hPa⟩ := hsub T hTL (by have := bnd hTL; omega)
  have fDa := bnd hDa
  have pa1 := hPa.nil; have pa2 := hPa.odd; have pa3 := hPa.even
  have hLa : InL (trim ((1 + 3 * ma) :: Da)) := (nxf _ _ (by omega) hDa).1
  have cT := cases_L hTL
  have cRa := nx1 ma Da hDa
  have hRa : sg (trim ((1 + 3 * ma) :: Da)) + 1 ≤ 3 * k := by
    rcases cT with h | h | h | h | h <;> rcases cRa with g | ⟨g1, g2, g3, g | g | g | g⟩ <;> omega
  obtain ⟨mb, Db, heb, hDb, hPb⟩ := hsub _ hLa hRa
  obtain ⟨hm, rfl⟩ := evb_det hR hev (evb_cons hea (evgb_two heb))
  have fD := bnd hDb
  have p1 := hPb.nil; have p2 := hPb.odd; have p3 := hPb.even
  rcases cT with h | h | h | h | h <;> rcases cRa with g | ⟨g1, g2, g3, g | g | g | g⟩ <;> omega

/-- Claim, odd to even. -/
theorem stepO {k m : Nat} {R D : List Nat} (hk : 1 ≤ k) (hR : InL R) (hO : OI k R)
    (hev : EvB R m D) (hD : InL D) (hP : Post R m D)
    (hsub : ∀ X, InL X → sg X + 1 ≤ 3 * k → IH X) : EI k (trim ((2 + 3 * m) :: D)) := by
  have fD := bnd hD
  have p1 := hP.nil; have p2 := hP.odd; have p3 := hP.even
  have h21 : m = 1 → sg R = 3 * k → hd R = 2 → sg R.tail + 2 ≤ 3 * k →
      D.length = 0 ∨ sg D + 3 ≤ 3 * k := by
    intro hm hs hh ht
    cases R with
    | nil => simp [hd] at hh
    | cons x T =>
      simp only [hd] at hh
      subst hh hm
      simp only [List.tail_cons] at ht
      have := bnd hR
      simp only [List.length_cons] at this
      exact (two_one hR (by omega) ht hev hsub).1
  unfold OI at hO; unfold EI
  rcases cases_L hR with h | h | h | h | h <;>
  rcases nx2 m D hD with g | ⟨g1, g2, g3, g | g | g | g⟩ <;> omega

end Decidability.M4N2.Counters.NestedShift
