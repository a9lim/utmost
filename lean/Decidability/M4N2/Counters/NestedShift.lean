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

end Decidability.M4N2.Counters.NestedShift
