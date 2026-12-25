import Utmost.Typed

/-!
# Machines one of whose margins passes requests on in boundedly many ways

PLACEHOLDER HEADER
-/

namespace Utmost

namespace Carry

open Margin Typed PConf

variable {m n : Nat}

/-! ## The system: the cells given, a side on the left, a way out on the right

A state of the system is the machine's state, a zipper of cells, and a state
of the margin on the left. A step is an instruction on the zipper. A move left
off its first cell is a visit to the left margin, answered by the side. A move
right off its last cell is the *exit*: the system stops there, with the state
the head leaves in, and can be taken up again in whatever state the head
comes back in (`resume`). -/

/-- A state of the system. At an exit `q` is the state the head left in. -/
structure XState (m n : Nat) where
  q : Fin m
  t : Tape n
  a : Nat
  deriving DecidableEq

/-- What a step of the system gives. -/
inductive XRes (m n : Nat) where
  | halted
  | never
  | next (σ : XState m n)
  /-- The head has left the last cell to the right. -/
  | exit (σ : XState m n)

/-- One step of the system. -/
def xstep (M : TM m n) (ansL : Nat → Fin m → Ans m) (σ : XState m n) : XRes m n :=
  match M.trans σ.q σ.t.head with
  | .halt => .halted
  | .step w d q' =>
    match d with
    | .R =>
      match σ.t.right with
      | x :: xs => .next ⟨q', ⟨w :: σ.t.left, x, xs⟩, σ.a⟩
      | [] => .exit ⟨q', ⟨σ.t.left, w, []⟩, σ.a⟩
    | .L =>
      match σ.t.left with
      | x :: xs => .next ⟨q', ⟨xs, x, w :: σ.t.right⟩, σ.a⟩
      | [] =>
        match ansL σ.a q' with
        | .halts => .halted
        | .never => .never
        | .returns r a' => .next ⟨r, ⟨[], w, σ.t.right⟩, a'⟩

/-- Up to `k` steps of the system. -/
def xrun (M : TM m n) (ansL : Nat → Fin m → Ans m) : Nat → XState m n → XRes m n
  | 0, σ => .next σ
  | k + 1, σ =>
    match xstep M ansL σ with
    | .next σ' => xrun M ansL k σ'
    | .halted => .halted
    | .never => .never
    | .exit σ1 => .exit σ1

section Steps

variable {M : TM m n} {ansL : Nat → Fin m → Ans m} {σ : XState m n}

theorem xstep_halt (h : M.trans σ.q σ.t.head = .halt) : xstep M ansL σ = .halted := by
  simp only [xstep, h]

theorem xstep_R_cons {w x : Fin n} {xs : List (Fin n)} {q' : Fin m}
    (h : M.trans σ.q σ.t.head = .step w .R q') (hr : σ.t.right = x :: xs) :
    xstep M ansL σ = .next ⟨q', ⟨w :: σ.t.left, x, xs⟩, σ.a⟩ := by
  simp only [xstep, h, hr]

theorem xstep_R_nil {w : Fin n} {q' : Fin m}
    (h : M.trans σ.q σ.t.head = .step w .R q') (hr : σ.t.right = []) :
    xstep M ansL σ = .exit ⟨q', ⟨σ.t.left, w, []⟩, σ.a⟩ := by
  simp only [xstep, h, hr]

theorem xstep_L_cons {w x : Fin n} {xs : List (Fin n)} {q' : Fin m}
    (h : M.trans σ.q σ.t.head = .step w .L q') (hl : σ.t.left = x :: xs) :
    xstep M ansL σ = .next ⟨q', ⟨xs, x, w :: σ.t.right⟩, σ.a⟩ := by
  simp only [xstep, h, hl]

theorem xstep_L_nil {w : Fin n} {q' : Fin m}
    (h : M.trans σ.q σ.t.head = .step w .L q') (hl : σ.t.left = []) :
    xstep M ansL σ =
      match ansL σ.a q' with
      | .halts => .halted
      | .never => .never
      | .returns r a' => .next ⟨r, ⟨[], w, σ.t.right⟩, a'⟩ := by
  simp only [xstep, h, hl]

theorem xrun_succ_next {k : Nat} {σ' : XState m n} (h : xstep M ansL σ = .next σ') :
    xrun M ansL (k + 1) σ = xrun M ansL k σ' := by
  simp only [xrun, h]

theorem xrun_succ_halted {k : Nat} (h : xstep M ansL σ = .halted) :
    xrun M ansL (k + 1) σ = .halted := by
  simp only [xrun, h]

theorem xrun_succ_never {k : Nat} (h : xstep M ansL σ = .never) :
    xrun M ansL (k + 1) σ = .never := by
  simp only [xrun, h]

theorem xrun_succ_exit {k : Nat} {σ1 : XState m n} (h : xstep M ansL σ = .exit σ1) :
    xrun M ansL (k + 1) σ = .exit σ1 := by
  simp only [xrun, h]

end Steps

theorem xrun_add (M : TM m n) (ansL : Nat → Fin m → Ans m) :
    ∀ (a b : Nat) (σ : XState m n),
      xrun M ansL (a + b) σ =
        match xrun M ansL a σ with
        | .next σ' => xrun M ansL b σ'
        | .halted => .halted
        | .never => .never
        | .exit σ1 => .exit σ1
  | 0, b, σ => by
    rw [Nat.zero_add]
    rfl
  | a + 1, b, σ => by
    rw [Nat.add_right_comm a 1 b]
    cases hs : xstep M ansL σ with
    | halted => rw [xrun_succ_halted hs, xrun_succ_halted hs]
    | never => rw [xrun_succ_never hs, xrun_succ_never hs]
    | exit σ1 => rw [xrun_succ_exit hs, xrun_succ_exit hs]
    | next σ1 =>
      rw [xrun_succ_next hs, xrun_succ_next hs]
      exact xrun_add M ansL a b σ1

theorem xrun_shift {M : TM m n} {ansL : Nat → Fin m → Ans m} {j : Nat} {σ σ2 : XState m n}
    (hj : xrun M ansL j σ = .next σ2) (k : Nat) :
    xrun M ansL (j + k) σ = xrun M ansL k σ2 := by
  rw [xrun_add, hj]

/-! ## How a run of the system ends -/

/-- How a run of the system ends: on a halting instruction, never, or at the
    exit in some state of the system. -/
inductive XOut (m n : Nat) where
  | halt
  | loop
  | wait (σ : XState m n)

/-- The end a result stands for, if it is one. -/
def fin : XRes m n → Option (XOut m n)
  | .halted => some .halt
  | .never => some .loop
  | .exit σ => some (.wait σ)
  | .next _ => none

/-- The run of the system from `σ` ends as `o`. It ends as `loop` when the
    left side says a visit never ends and when the run goes on for ever. -/
def Out (M : TM m n) (ansL : Nat → Fin m → Ans m) (σ : XState m n) (o : XOut m n) : Prop :=
  (∃ k, fin (xrun M ansL k σ) = some o) ∨ (o = .loop ∧ ∀ k, fin (xrun M ansL k σ) = none)

section Ends

variable {M : TM m n} {ansL : Nat → Fin m → Ans m}

theorem fin_add {k : Nat} {σ : XState m n} {o : XOut m n}
    (h : fin (xrun M ansL k σ) = some o) (j : Nat) : fin (xrun M ansL (k + j) σ) = some o := by
  rw [xrun_add]
  cases hr : xrun M ansL k σ with
  | halted => rw [hr] at h; exact h
  | never => rw [hr] at h; exact h
  | exit σ1 => rw [hr] at h; exact h
  | next σ1 => rw [hr] at h; exact nomatch h

theorem fin_le {k k' : Nat} {σ : XState m n} {o : XOut m n}
    (h : fin (xrun M ansL k σ) = some o) (hk : k ≤ k') : fin (xrun M ansL k' σ) = some o := by
  have e : k' = k + (k' - k) := by omega
  rw [e]
  exact fin_add h _

/-- A run ends in one way only. -/
theorem out_fun {σ : XState m n} {o o' : XOut m n} (h : Out M ansL σ o) (h' : Out M ansL σ o') :
    o = o' := by
  rcases h with ⟨k, hk⟩ | ⟨e, hall⟩
  · rcases h' with ⟨k', hk'⟩ | ⟨e', hall'⟩
    · have h1 := fin_le hk (Nat.le_max_left k k')
      have h2 := fin_le hk' (Nat.le_max_right k k')
      rw [h1] at h2
      exact Option.some.inj h2
    · rw [hall' k] at hk
      exact nomatch hk
  · rcases h' with ⟨k', hk'⟩ | ⟨e', hall'⟩
    · rw [hall k'] at hk'
      exact nomatch hk'
    · rw [e, e']

/-- Every run ends in some way. -/
theorem out_total (M : TM m n) (ansL : Nat → Fin m → Ans m) (σ : XState m n) :
    ∃ o, Out M ansL σ o := by
  by_cases h : ∃ k o, fin (xrun M ansL k σ) = some o
  · obtain ⟨k, o, hk⟩ := h
    exact ⟨o, Or.inl ⟨k, hk⟩⟩
  · refine ⟨.loop, Or.inr ⟨rfl, fun k => ?_⟩⟩
    cases hf : fin (xrun M ansL k σ) with
    | none => rfl
    | some o => exact absurd ⟨k, o, hf⟩ h

/-- A run ends as the run from any state it passes through. -/
theorem out_shift {j : Nat} {σ σ2 : XState m n} (hj : xrun M ansL j σ = .next σ2)
    (o : XOut m n) : Out M ansL σ o ↔ Out M ansL σ2 o := by
  have hnone : ∀ k, k ≤ j → fin (xrun M ansL k σ) = none := by
    intro k hk
    cases hf : fin (xrun M ansL k σ) with
    | none => rfl
    | some o' =>
      have := fin_le hf hk
      rw [hj] at this
      exact nomatch this
  constructor
  · rintro (⟨k, hk⟩ | ⟨e, hall⟩)
    · by_cases hkj : k ≤ j
      · rw [hnone k hkj] at hk
        exact nomatch hk
      · have e : k = j + (k - j) := by omega
        rw [e, xrun_shift hj] at hk
        exact Or.inl ⟨k - j, hk⟩
    · refine Or.inr ⟨e, fun k => ?_⟩
      rw [← xrun_shift hj]
      exact hall _
  · rintro (⟨k, hk⟩ | ⟨e, hall⟩)
    · exact Or.inl ⟨j + k, by rw [xrun_shift hj]; exact hk⟩
    · refine Or.inr ⟨e, fun k => ?_⟩
      by_cases hkj : k ≤ j
      · exact hnone k hkj
      · have e : k = j + (k - j) := by omega
        rw [e, xrun_shift hj]
        exact hall _

theorem out_of_step {σ σ2 : XState m n} (h : xstep M ansL σ = .next σ2) (o : XOut m n) :
    Out M ansL σ o ↔ Out M ansL σ2 o :=
  out_shift (j := 1) (by rw [xrun_succ_next h]; rfl) o

theorem out_halt_of_step {σ : XState m n} (h : xstep M ansL σ = .halted) :
    Out M ansL σ .halt :=
  Or.inl ⟨1, by rw [xrun_succ_halted h]; rfl⟩

theorem out_wait_of_step {σ σ1 : XState m n} (h : xstep M ansL σ = .exit σ1) :
    Out M ansL σ (.wait σ1) :=
  Or.inl ⟨1, by rw [xrun_succ_exit h]; rfl⟩

theorem xrun_of_wait {σ σ1 : XState m n} (h : Out M ansL σ (.wait σ1)) :
    ∃ k, xrun M ansL k σ = .exit σ1 := by
  rcases h with ⟨k, hk⟩ | ⟨e, _⟩
  · refine ⟨k, ?_⟩
    cases hr : xrun M ansL k σ with
    | halted => rw [hr] at hk; exact nomatch hk
    | never => rw [hr] at hk; exact nomatch hk
    | next σ' => rw [hr] at hk; exact nomatch hk
    | exit σ' =>
      rw [hr] at hk
      have e : XOut.wait σ' = XOut.wait σ1 := Option.some.inj hk
      injection e with e
      rw [e]
  · exact nomatch e

end Ends

/-! ## One more cell

`snoc σ x` is the system with one more cell, holding `x`, after its last.
Until the exit it does what `σ` does, and where `σ` is at the exit it steps
onto the new cell. `top σ s c` is that: the head on the new cell, which holds
`c`, in state `s`, and the rest as in the exit `σ`. -/

/-- The system taken up at an exit, the head coming back in state `r`. -/
def resume (σ : XState m n) (r : Fin m) : XState m n :=
  ⟨r, σ.t, σ.a⟩

/-- One more cell after the last. -/
def snoc (σ : XState m n) (x : Fin n) : XState m n :=
  ⟨σ.q, ⟨σ.t.left, σ.t.head, σ.t.right ++ [x]⟩, σ.a⟩

/-- The head on a new last cell holding `c`, in state `s`, beyond the exit
    `σ`. -/
def top (σ : XState m n) (s : Fin m) (c : Fin n) : XState m n :=
  ⟨s, ⟨σ.t.head :: σ.t.left, c, []⟩, σ.a⟩

section Snoc

variable {M : TM m n} {ansL : Nat → Fin m → Ans m}

theorem xstep_snoc (M : TM m n) (ansL : Nat → Fin m → Ans m) (σ : XState m n) (x : Fin n) :
    match xstep M ansL σ with
    | .next σ' => xstep M ansL (snoc σ x) = .next (snoc σ' x)
    | .halted => xstep M ansL (snoc σ x) = .halted
    | .never => xstep M ansL (snoc σ x) = .never
    | .exit σ1 => xstep M ansL (snoc σ x) = .next (top σ1 σ1.q x) := by
  cases hM : M.trans σ.q σ.t.head with
  | halt =>
    rw [xstep_halt hM]
    exact xstep_halt (σ := snoc σ x) hM
  | step w d q' =>
    cases d with
    | R =>
      cases hr : σ.t.right with
      | nil =>
        rw [xstep_R_nil hM hr]
        have h2 : (snoc σ x).t.right = [x] := by
          show σ.t.right ++ [x] = [x]
          rw [hr]
          rfl
        exact xstep_R_cons (σ := snoc σ x) hM h2
      | cons y ys =>
        rw [xstep_R_cons hM hr]
        have h2 : (snoc σ x).t.right = y :: (ys ++ [x]) := by
          show σ.t.right ++ [x] = y :: (ys ++ [x])
          rw [hr]
          rfl
        exact xstep_R_cons (σ := snoc σ x) hM h2
    | L =>
      cases hl : σ.t.left with
      | cons y ys =>
        rw [xstep_L_cons hM hl]
        exact xstep_L_cons (σ := snoc σ x) hM hl
      | nil =>
        rw [xstep_L_nil hM hl]
        have h2 : xstep M ansL (snoc σ x) =
            match ansL σ.a q' with
            | .halts => .halted
            | .never => .never
            | .returns r a' => .next ⟨r, ⟨[], w, σ.t.right ++ [x]⟩, a'⟩ :=
          xstep_L_nil (σ := snoc σ x) hM hl
        cases ha : ansL σ.a q' with
        | halts => rw [ha] at h2; exact h2
        | never => rw [ha] at h2; exact h2
        | returns r a' => rw [ha] at h2; exact h2

theorem xrun_snoc (M : TM m n) (ansL : Nat → Fin m → Ans m) (x : Fin n) :
    ∀ (k : Nat) (σ : XState m n),
      match xrun M ansL k σ with
      | .next σ' => xrun M ansL k (snoc σ x) = .next (snoc σ' x)
      | .halted => xrun M ansL k (snoc σ x) = .halted
      | .never => xrun M ansL k (snoc σ x) = .never
      | .exit σ1 => ∃ j, xrun M ansL j (snoc σ x) = .next (top σ1 σ1.q x)
  | 0, _ => rfl
  | k + 1, σ => by
    have hs := xstep_snoc M ansL σ x
    cases hx : xstep M ansL σ with
    | halted =>
      rw [hx] at hs
      rw [xrun_succ_halted hx]
      exact xrun_succ_halted hs
    | never =>
      rw [hx] at hs
      rw [xrun_succ_never hx]
      exact xrun_succ_never hs
    | exit σ1 =>
      rw [hx] at hs
      rw [xrun_succ_exit hx]
      exact ⟨1, by rw [xrun_succ_next hs]; rfl⟩
    | next σ2 =>
      rw [hx] at hs
      rw [xrun_succ_next hx]
      have ih := xrun_snoc M ansL x k σ2
      cases hr : xrun M ansL k σ2 with
      | halted =>
        rw [hr] at ih
        show xrun M ansL (k + 1) (snoc σ x) = .halted
        rw [xrun_succ_next hs]
        exact ih
      | never =>
        rw [hr] at ih
        show xrun M ansL (k + 1) (snoc σ x) = .never
        rw [xrun_succ_next hs]
        exact ih
      | next σ3 =>
        rw [hr] at ih
        show xrun M ansL (k + 1) (snoc σ x) = .next (snoc σ3 x)
        rw [xrun_succ_next hs]
        exact ih
      | exit σ1 =>
        rw [hr] at ih
        obtain ⟨j, hj⟩ := ih
        exact ⟨j + 1, by rw [xrun_succ_next hs]; exact hj⟩

theorem snoc_halt {σ : XState m n} (x : Fin n) (h : Out M ansL σ .halt) :
    Out M ansL (snoc σ x) .halt := by
  rcases h with ⟨k, hk⟩ | ⟨e, _⟩
  · have hs := xrun_snoc M ansL x k σ
    cases hr : xrun M ansL k σ with
    | halted =>
      rw [hr] at hs
      exact Or.inl ⟨k, by rw [hs]; rfl⟩
    | never => rw [hr] at hk; exact nomatch hk
    | next σ' => rw [hr] at hk; exact nomatch hk
    | exit σ' => rw [hr] at hk; exact nomatch hk
  · exact nomatch e

theorem snoc_loop {σ : XState m n} (x : Fin n) (h : Out M ansL σ .loop) :
    Out M ansL (snoc σ x) .loop := by
  rcases h with ⟨k, hk⟩ | ⟨_, hall⟩
  · have hs := xrun_snoc M ansL x k σ
    cases hr : xrun M ansL k σ with
    | never =>
      rw [hr] at hs
      exact Or.inl ⟨k, by rw [hs]; rfl⟩
    | halted => rw [hr] at hk; exact nomatch hk
    | next σ' => rw [hr] at hk; exact nomatch hk
    | exit σ' => rw [hr] at hk; exact nomatch hk
  · refine Or.inr ⟨rfl, fun k => ?_⟩
    have hs := xrun_snoc M ansL x k σ
    have hk := hall k
    cases hr : xrun M ansL k σ with
    | next σ' =>
      rw [hr] at hs
      rw [hs]
      rfl
    | halted => rw [hr] at hk; exact nomatch hk
    | never => rw [hr] at hk; exact nomatch hk
    | exit σ' => rw [hr] at hk; exact nomatch hk

theorem snoc_wait {σ σ1 : XState m n} (x : Fin n) (h : Out M ansL σ (.wait σ1)) :
    ∃ j, xrun M ansL j (snoc σ x) = .next (top σ1 σ1.q x) := by
  obtain ⟨k, hk⟩ := xrun_of_wait h
  have hs := xrun_snoc M ansL x k σ
  rw [hk] at hs
  exact hs

theorem xstep_top_halt {σ : XState m n} {s : Fin m} {c : Fin n} (h : M.trans s c = .halt) :
    xstep M ansL (top σ s c) = .halted :=
  xstep_halt (σ := top σ s c) h

theorem xstep_top_R {σ : XState m n} {s q' : Fin m} {c w : Fin n}
    (h : M.trans s c = .step w .R q') : xstep M ansL (top σ s c) = .exit (top σ q' w) :=
  xstep_R_nil (σ := top σ s c) h rfl

theorem xstep_top_L {σ : XState m n} {s r : Fin m} {c w : Fin n}
    (h : M.trans s c = .step w .L r) (hr : σ.t.right = []) :
    xstep M ansL (top σ s c) = .next (snoc (resume σ r) w) := by
  have h2 : xstep M ansL (top σ s c) = .next ⟨r, ⟨σ.t.left, σ.t.head, [w]⟩, σ.a⟩ :=
    xstep_L_cons (σ := top σ s c) h rfl
  rw [h2]
  show XRes.next ⟨r, ⟨σ.t.left, σ.t.head, [w]⟩, σ.a⟩ =
    XRes.next ⟨r, ⟨σ.t.left, σ.t.head, σ.t.right ++ [w]⟩, σ.a⟩
  rw [hr]
  rfl

/-- An exit: the head has left the last cell by a move right. -/
theorem xstep_exit {σ σ1 : XState m n} (h : xstep M ansL σ = .exit σ1) :
    σ1.t.right = [] ∧ entryB M σ1.q = true ∧ σ1.a = σ.a ∧
      σ1.t.left.length + 1 = σ.t.left.length + 1 + σ.t.right.length := by
  cases hM : M.trans σ.q σ.t.head with
  | halt =>
    rw [xstep_halt hM] at h
    exact nomatch h
  | step w d q' =>
    cases d with
    | R =>
      cases hr : σ.t.right with
      | cons x xs =>
        rw [xstep_R_cons hM hr] at h
        exact nomatch h
      | nil =>
        rw [xstep_R_nil hM hr] at h
        injection h with e
        rw [← e]
        exact ⟨rfl, entry_of_step hM, rfl, rfl⟩
    | L =>
      cases hl : σ.t.left with
      | cons x xs =>
        rw [xstep_L_cons hM hl] at h
        exact nomatch h
      | nil =>
        rw [xstep_L_nil hM hl] at h
        cases ha : ansL σ.a q' with
        | halts => rw [ha] at h; exact nomatch h
        | never => rw [ha] at h; exact nomatch h
        | returns r a' => rw [ha] at h; exact nomatch h

theorem xrun_exit {σ1 : XState m n} :
    ∀ (k : Nat) (σ : XState m n), xrun M ansL k σ = .exit σ1 →
      σ1.t.right = [] ∧ entryB M σ1.q = true
  | 0, _, h => nomatch h
  | k + 1, σ, h => by
    cases hx : xstep M ansL σ with
    | halted => rw [xrun_succ_halted hx] at h; exact nomatch h
    | never => rw [xrun_succ_never hx] at h; exact nomatch h
    | exit σ2 =>
      rw [xrun_succ_exit hx] at h
      injection h with e
      rw [← e]
      exact ⟨(xstep_exit hx).1, (xstep_exit hx).2.1⟩
    | next σ2 =>
      rw [xrun_succ_next hx] at h
      exact xrun_exit k σ2 h

end Snoc

/-! ## What the cells of the open margin can do

A cell of the right margin is entered from the left in some state `q`, a
*request*. Until the head steps back off it to the left the cell is *dealing
with* `q`: each move right off it is a request to the rest of the margin,
and the head comes back in some state, an *answer*. `Cert` holds four tables
for this, and `Closed` is what is checked of them:

- `held c`: a cell can hold `c` when a request enters it;
- `back q r`: a margin entered in `q` can answer `r`;
- `seen q s c`: a cell dealing with `q` can be in state `s` holding `c`;
- `ways q`: the pairs (symbol left, state gone out in) of the moves right a
  cell dealing with `q` can make. -/

/-- The four tables. -/
structure Cert (m n : Nat) where
  held : List Bool
  back : List (List Bool)
  seen : List (List (List Bool))
  ways : List (List (Fin n × Fin m))

def Cert.heldAt (C : Cert m n) (c : Fin n) : Bool :=
  C.held.getD c.val false

def Cert.backAt (C : Cert m n) (q r : Fin m) : Bool :=
  (C.back.getD q.val []).getD r.val false

def Cert.seenAt (C : Cert m n) (q s : Fin m) (c : Fin n) : Bool :=
  ((C.seen.getD q.val []).getD s.val []).getD c.val false

def Cert.waysAt (C : Cert m n) (q : Fin m) : List (Fin n × Fin m) :=
  C.ways.getD q.val []

/-- The tables are closed under the instructions of `M`. -/
structure Closed (M : TM m n) (C : Cert m n) : Prop where
  enter : ∀ q c, entryB M q = true → C.heldAt c = true → C.seenAt q q c = true
  left : ∀ q s c w r, C.seenAt q s c = true → M.trans s c = .step w .L r →
    C.backAt q r = true ∧ C.heldAt w = true
  right : ∀ q s c w q', C.seenAt q s c = true → M.trans s c = .step w .R q' →
    (w, q') ∈ C.waysAt q
  way : ∀ q w q' r, (w, q') ∈ C.waysAt q → C.backAt q' r = true → C.seenAt q r w = true

/-! ## Systems that behave alike, and one more cell on each

`Bisim R`: two exits related by `R` left in the same state, and whatever
answer of `back` comes, the two systems end alike, at exits related by `R`
again. `cong`: if `R` is such a relation, so is `Plus R`, which relates the
exits of the two systems with one more cell each, when the cell holds the
same symbol and was left in the same state, by a way of the request it is
dealing with. -/

/-- Two ends alike: both halt, both never end, or both are at an exit, and
    the exits are related. -/
def ResRel (R : XState m n → XState m n → Prop) : XOut m n → XOut m n → Prop
  | .halt, .halt => True
  | .loop, .loop => True
  | .wait σ, .wait σ' => R σ σ'
  | _, _ => False

/-- The run from `σ'` ends as the run from `σ` does. -/
def Sim (M : TM m n) (ansL : Nat → Fin m → Ans m) (R : XState m n → XState m n → Prop)
    (σ σ' : XState m n) : Prop :=
  ∀ o, Out M ansL σ o → ∃ o', Out M ansL σ' o' ∧ ResRel R o o'

/-- Exits related by `R` behave alike under every answer of `back`. -/
def Bisim (M : TM m n) (ansL : Nat → Fin m → Ans m) (C : Cert m n)
    (R : XState m n → XState m n → Prop) : Prop :=
  ∀ σ σ', R σ σ' → σ.q = σ'.q ∧ σ.t.right = [] ∧ σ'.t.right = [] ∧
    ∀ r, C.backAt σ.q r = true → Sim M ansL R (resume σ r) (resume σ' r)

/-- The relation on the exits of the systems with one more cell. -/
def Plus (C : Cert m n) (R : XState m n → XState m n → Prop) (τ τ' : XState m n) : Prop :=
  ∃ σ σ' w q', R σ σ' ∧ τ = top σ q' w ∧ τ' = top σ' q' w ∧ (w, q') ∈ C.waysAt σ.q

section Cong

variable {M : TM m n} {ansL : Nat → Fin m → Ans m} {C : Cert m n}
  {R : XState m n → XState m n → Prop}

theorem resRel_flip {o o' : XOut m n} (h : ResRel R o o') : ResRel (fun a b => R b a) o' o := by
  cases o <;> cases o' <;> exact h

theorem resRel_mono {R' : XState m n → XState m n → Prop} (hR : ∀ a b, R a b → R' a b)
    {o o' : XOut m n} (h : ResRel R o o') : ResRel R' o o' := by
  cases o with
  | halt => cases o' <;> exact h
  | loop => cases o' <;> exact h
  | wait σ =>
    cases o' with
    | halt => exact h
    | loop => exact h
    | wait σ' => exact hR _ _ h

theorem bisim_flip (hB : Bisim M ansL C R) : Bisim M ansL C (fun a b => R b a) := by
  intro σ' σ h
  obtain ⟨hq, h1, h2, hs⟩ := hB σ σ' h
  refine ⟨hq.symm, h2, h1, fun r hr o' ho' => ?_⟩
  rw [← hq] at hr
  obtain ⟨o, ho⟩ := out_total M ansL (resume σ r)
  obtain ⟨o'', ho'', hrel⟩ := hs r hr o ho
  have e := out_fun ho'' ho'
  rw [e] at hrel
  exact ⟨o, ho, resRel_flip hrel⟩

theorem bisim_congr {R' : XState m n → XState m n → Prop} (hB : Bisim M ansL C R)
    (h1 : ∀ a b, R' a b → R a b) (h2 : ∀ a b, R a b → R' a b) : Bisim M ansL C R' := by
  intro σ σ' h
  obtain ⟨hq, hr1, hr2, hs⟩ := hB σ σ' (h1 _ _ h)
  refine ⟨hq, hr1, hr2, fun r hr o ho => ?_⟩
  obtain ⟨o', ho', hrel⟩ := hs r hr o ho
  exact ⟨o', ho', resRel_mono h2 hrel⟩

/-- The runs from the new cell that end within `k` steps. -/
theorem cong_fin (hC : Closed M C) (hB : Bisim M ansL C R) :
    ∀ (k : Nat) (σ σ' : XState m n) (s : Fin m) (c : Fin n) (o : XOut m n),
      R σ σ' → C.seenAt σ.q s c = true → fin (xrun M ansL k (top σ s c)) = some o →
      ∃ o', Out M ansL (top σ' s c) o' ∧ ResRel (Plus C R) o o' := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro σ σ' s c o hR hseen hfin
    obtain ⟨hq, hr1, hr2, hsim⟩ := hB σ σ' hR
    cases k with
    | zero => exact nomatch hfin
    | succ k =>
      cases hM : M.trans s c with
      | halt =>
        have h1 : xstep M ansL (top σ s c) = .halted := xstep_top_halt hM
        rw [xrun_succ_halted h1] at hfin
        have e : XOut.halt = o := Option.some.inj hfin
        rw [← e]
        exact ⟨.halt, out_halt_of_step (xstep_top_halt hM), trivial⟩
      | step w d r =>
        cases d with
        | R =>
          have h1 : xstep M ansL (top σ s c) = .exit (top σ r w) := xstep_top_R hM
          rw [xrun_succ_exit h1] at hfin
          have e : XOut.wait (top σ r w) = o := Option.some.inj hfin
          rw [← e]
          exact ⟨.wait (top σ' r w), out_wait_of_step (xstep_top_R hM),
            ⟨σ, σ', w, r, hR, rfl, rfl, hC.right _ _ _ _ _ hseen hM⟩⟩
        | L =>
          obtain ⟨hback, hheld⟩ := hC.left _ _ _ _ _ hseen hM
          have h1 : xstep M ansL (top σ s c) = .next (snoc (resume σ r) w) :=
            xstep_top_L hM hr1
          have h1' : xstep M ansL (top σ' s c) = .next (snoc (resume σ' r) w) :=
            xstep_top_L hM hr2
          rw [xrun_succ_next h1] at hfin
          have hO : Out M ansL (snoc (resume σ r) w) o := Or.inl ⟨k, hfin⟩
          obtain ⟨o0, ho0⟩ := out_total M ansL (resume σ r)
          obtain ⟨o0', ho0', hrel⟩ := hsim r hback o0 ho0
          cases o0 with
          | halt =>
            cases o0' with
            | halt =>
              rw [out_fun hO (snoc_halt w ho0)]
              exact ⟨.halt, (out_of_step h1' _).2 (snoc_halt w ho0'), trivial⟩
            | loop => exact False.elim hrel
            | wait _ => exact False.elim hrel
          | loop =>
            cases o0' with
            | loop =>
              rw [out_fun hO (snoc_loop w ho0)]
              exact ⟨.loop, (out_of_step h1' _).2 (snoc_loop w ho0'), trivial⟩
            | halt => exact False.elim hrel
            | wait _ => exact False.elim hrel
          | wait σ1 =>
            cases o0' with
            | halt => exact False.elim hrel
            | loop => exact False.elim hrel
            | wait σ1' =>
              have hR1 : R σ1 σ1' := hrel
              obtain ⟨j, hj⟩ := snoc_wait w ho0
              obtain ⟨j', hj'⟩ := snoc_wait w ho0'
              have hq1 : σ1.q = σ1'.q := (hB σ1 σ1' hR1).1
              obtain ⟨k1, hk1⟩ := xrun_of_wait ho0
              have hseen1 : C.seenAt σ1.q σ1.q w = true :=
                hC.enter _ _ (xrun_exit k1 _ hk1).2 hheld
              have hjk : j ≤ k := by
                refine Classical.byContradiction fun hn => ?_
                have := fin_le hfin (show k ≤ j by omega)
                rw [hj] at this
                exact nomatch this
              have e : k = j + (k - j) := by omega
              rw [e, xrun_shift hj] at hfin
              obtain ⟨o', ho', hrel'⟩ := ih (k - j) (by omega) σ1 σ1' σ1.q w o hR1 hseen1 hfin
              refine ⟨o', (out_of_step h1' _).2 ((out_shift hj' _).2 ?_), hrel'⟩
              rw [← hq1]
              exact ho'

/-- The two systems with the head on the new cell, in the same state on the
    same symbol, end alike. -/
theorem cong_top (hC : Closed M C) (hB : Bisim M ansL C R) {σ σ' : XState m n} {s : Fin m}
    {c : Fin n} (hR : R σ σ') (hseen : C.seenAt σ.q s c = true) :
    Sim M ansL (Plus C R) (top σ s c) (top σ' s c) := by
  intro o ho
  rcases ho with ⟨k, hk⟩ | ⟨e, hall⟩
  · exact cong_fin hC hB k σ σ' s c o hR hseen hk
  · obtain ⟨o', ho'⟩ := out_total M ansL (top σ' s c)
    refine ⟨o', ho', ?_⟩
    rw [e]
    rcases ho' with ⟨k', hk'⟩ | ⟨e', _⟩
    · have hq := (hB σ σ' hR).1
      obtain ⟨o'', ho'', hrel⟩ :=
        cong_fin hC (bisim_flip hB) k' σ' σ s c o' hR (by rw [← hq]; exact hseen) hk'
      have e2 : o'' = .loop := out_fun ho'' (Or.inr ⟨rfl, hall⟩)
      rw [e2] at hrel
      cases o' with
      | loop => trivial
      | halt => exact False.elim hrel
      | wait _ => exact False.elim hrel
    · rw [e']
      trivial

/-- One more cell on each of two systems that behave alike: they behave
    alike. -/
theorem cong (hC : Closed M C) (hB : Bisim M ansL C R) : Bisim M ansL C (Plus C R) := by
  rintro τ τ' ⟨σ, σ', w, q', hR, rfl, rfl, hway⟩
  refine ⟨rfl, rfl, rfl, fun r hr => ?_⟩
  exact cong_top hC hB hR (hC.way _ _ _ _ hway hr)

/-- The same for runs that have not yet been at the exit: the new cell holds
    a symbol of `held`. -/
theorem cong_start (hC : Closed M C) (hB : Bisim M ansL C R) {σ0 σ0' : XState m n}
    (hS : Sim M ansL R σ0 σ0') {x : Fin n} (hx : C.heldAt x = true) :
    Sim M ansL (Plus C R) (snoc σ0 x) (snoc σ0' x) := by
  intro o ho
  obtain ⟨o0, ho0⟩ := out_total M ansL σ0
  obtain ⟨o0', ho0', hrel⟩ := hS o0 ho0
  cases o0 with
  | halt =>
    cases o0' with
    | halt =>
      rw [out_fun ho (snoc_halt x ho0)]
      exact ⟨.halt, snoc_halt x ho0', trivial⟩
    | loop => exact False.elim hrel
    | wait _ => exact False.elim hrel
  | loop =>
    cases o0' with
    | loop =>
      rw [out_fun ho (snoc_loop x ho0)]
      exact ⟨.loop, snoc_loop x ho0', trivial⟩
    | halt => exact False.elim hrel
    | wait _ => exact False.elim hrel
  | wait σ1 =>
    cases o0' with
    | halt => exact False.elim hrel
    | loop => exact False.elim hrel
    | wait σ1' =>
      have hR1 : R σ1 σ1' := hrel
      obtain ⟨j, hj⟩ := snoc_wait x ho0
      obtain ⟨j', hj'⟩ := snoc_wait x ho0'
      have hq1 : σ1.q = σ1'.q := (hB σ1 σ1' hR1).1
      obtain ⟨k1, hk1⟩ := xrun_of_wait ho0
      have ho2 : Out M ansL (top σ1 σ1.q x) o := (out_shift hj o).1 ho
      obtain ⟨o', ho', hrel'⟩ :=
        cong_top hC hB hR1 (hC.enter _ _ (xrun_exit k1 _ hk1).2 hx) o ho2
      refine ⟨o', (out_shift hj' o').2 ?_, hrel'⟩
      rw [← hq1]
      exact ho'

end Cong

end Carry

end Utmost
