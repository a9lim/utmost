import Utmost.Typed

/-!
# Machines one of whose margins passes requests on in boundedly many ways

The family `Carry` of section 16 of `decidability/targets/4x2-structure.md`,
for any number of states and symbols, with the margin cut into blocks of any
number of cells.

A tape is given on finitely many cells; the cells beyond them on each side
are a *margin*. Here the left margin is a `Typed.Side` of the mirror image:
it is in one of finitely many states and answers each visit of the head by
halting, by never ending, or by sending the head back in a state. The right
margin need not be like that. It is cut into *blocks* of the same number of
cells, and what is asked of it is a property of the table: a *request* is a
state the head enters a block in from the left, and while a block deals with
a request each move right off it is a request to the blocks beyond. The pairs
(block left, state gone out in) of those moves are the *ways* of the request,
and the test is that the chains of ways, a way of a request, then a way of
the state that went out, and so on, stay bounded in number as they get
longer.

The proof, in the order of the file:

- `xstep`, `Out`: the system on the cells given, with the left margin as a
  side and an *exit* on the right, where it stops and can be taken up again
  by an answer. Level `d` is the system on the cells given and `d` more
  blocks.
- `Closed`, `cong`: tables of what a block can hold, of the answers to each
  request, of where the head can be in a block dealing with it and of its
  ways, closed under the instructions; and, with them, that two systems
  whose exits behave alike under the answers of the tables still do with one
  more block each.
- `xrel_run`, `never_of_sim` (Lemma B): the system follows the run of the
  machine, and if two levels behave alike and the nearer one ends at its
  exit, the machine never halts.
- `ch`, `V`, `ch_le` (Lemma C′): the numbers of chains of each length are a
  linear recurrence, so once they repeat they are bounded.
- `Cd`, `nm`, `tab`, `deep_halt`: the states the exit of a level can be
  in have names below a bound that does not depend on the level, so among
  enough levels two have the same table of what the named states do, and
  they behave alike.
- `dec`, `decided_of_side`: go up the levels; a level that halts or never
  ends settles the question, and so does an exit that behaves like an
  earlier one, which `check` establishes by a list of pairs it searches for
  and then verifies. It stops below a power of two above the number of
  tables.
- `testC`, `decided_of_certs`, `findC`, `testJ`: the test with the tables
  given, the unverified search for them, and the test for a list of block
  sizes, which tries the machine and its mirror image, first with a table of
  `Margin` for the other side and then with a typing.
- `test`, `family`: single cells. `testB`, `blocks`: blocks of one, two or
  three cells.

The tests, the deciders and what they call are computable, and they and the
theorems depend on `propext` and `Quot.sound` only. `Out` is not decidable
as stated, so a proof that needs a run to end in some way (`Tot`, which
`Bisim` carries) takes it from a state the left side can be in, where
`outF` finds the end; and the names and tables of the levels in
`deep_halt` are computed, the names read back by `ofName`.

The bound on the levels is a tower in the number of cells given. `dec` never
works it out: it compares the level with it by the number of binary digits.
It stopped long before the bound wherever it was tried.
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

/-! ## More cells

`snocs σ xs` is the system with the cells `xs` after its last. Until the exit
it does what `σ` does, and where `σ` is at the exit it steps onto the first
of the new cells. `topB σ s bl c br` is the head among new cells beyond the
exit `σ`: in state `s` on a cell holding `c`, with the cells `bl` between it
and the cells of `σ`, the nearest first, and the cells `br` after it. -/

/-- The system taken up at an exit, the head coming back in state `r`. -/
def resume (σ : XState m n) (r : Fin m) : XState m n :=
  ⟨r, σ.t, σ.a⟩

/-- More cells after the last. -/
def snocs (σ : XState m n) (xs : List (Fin n)) : XState m n :=
  ⟨σ.q, ⟨σ.t.left, σ.t.head, σ.t.right ++ xs⟩, σ.a⟩

/-- The head among new cells beyond the exit `σ`, in state `s` on a cell
    holding `c`, with `bl` before it, the nearest first, and `br` after it. -/
def topB (σ : XState m n) (s : Fin m) (bl : List (Fin n)) (c : Fin n) (br : List (Fin n)) :
    XState m n :=
  ⟨s, ⟨bl ++ σ.t.head :: σ.t.left, c, br⟩, σ.a⟩

section Snoc

variable {M : TM m n} {ansL : Nat → Fin m → Ans m}

theorem xstep_snocs (M : TM m n) (ansL : Nat → Fin m → Ans m) (σ : XState m n) (x : Fin n)
    (xs : List (Fin n)) :
    match xstep M ansL σ with
    | .next σ' => xstep M ansL (snocs σ (x :: xs)) = .next (snocs σ' (x :: xs))
    | .halted => xstep M ansL (snocs σ (x :: xs)) = .halted
    | .never => xstep M ansL (snocs σ (x :: xs)) = .never
    | .exit σ1 => xstep M ansL (snocs σ (x :: xs)) = .next (topB σ1 σ1.q [] x xs) := by
  cases hM : M.trans σ.q σ.t.head with
  | halt =>
    rw [xstep_halt hM]
    exact xstep_halt (σ := snocs σ (x :: xs)) hM
  | step w d q' =>
    cases d with
    | R =>
      cases hr : σ.t.right with
      | nil =>
        rw [xstep_R_nil hM hr]
        have h2 : (snocs σ (x :: xs)).t.right = x :: xs := by
          show σ.t.right ++ x :: xs = x :: xs
          rw [hr]
          rfl
        exact xstep_R_cons (σ := snocs σ (x :: xs)) hM h2
      | cons y ys =>
        rw [xstep_R_cons hM hr]
        have h2 : (snocs σ (x :: xs)).t.right = y :: (ys ++ x :: xs) := by
          show σ.t.right ++ x :: xs = y :: (ys ++ x :: xs)
          rw [hr]
          rfl
        exact xstep_R_cons (σ := snocs σ (x :: xs)) hM h2
    | L =>
      cases hl : σ.t.left with
      | cons y ys =>
        rw [xstep_L_cons hM hl]
        exact xstep_L_cons (σ := snocs σ (x :: xs)) hM hl
      | nil =>
        rw [xstep_L_nil hM hl]
        have h2 : xstep M ansL (snocs σ (x :: xs)) =
            match ansL σ.a q' with
            | .halts => .halted
            | .never => .never
            | .returns r a' => .next ⟨r, ⟨[], w, σ.t.right ++ x :: xs⟩, a'⟩ :=
          xstep_L_nil (σ := snocs σ (x :: xs)) hM hl
        cases ha : ansL σ.a q' with
        | halts => rw [ha] at h2; exact h2
        | never => rw [ha] at h2; exact h2
        | returns r a' => rw [ha] at h2; exact h2

theorem xrun_snocs (M : TM m n) (ansL : Nat → Fin m → Ans m) (x : Fin n) (xs : List (Fin n)) :
    ∀ (k : Nat) (σ : XState m n),
      match xrun M ansL k σ with
      | .next σ' => xrun M ansL k (snocs σ (x :: xs)) = .next (snocs σ' (x :: xs))
      | .halted => xrun M ansL k (snocs σ (x :: xs)) = .halted
      | .never => xrun M ansL k (snocs σ (x :: xs)) = .never
      | .exit σ1 => ∃ j, xrun M ansL j (snocs σ (x :: xs)) = .next (topB σ1 σ1.q [] x xs)
  | 0, _ => rfl
  | k + 1, σ => by
    have hs := xstep_snocs M ansL σ x xs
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
      have ih := xrun_snocs M ansL x xs k σ2
      cases hr : xrun M ansL k σ2 with
      | halted =>
        rw [hr] at ih
        show xrun M ansL (k + 1) (snocs σ (x :: xs)) = .halted
        rw [xrun_succ_next hs]
        exact ih
      | never =>
        rw [hr] at ih
        show xrun M ansL (k + 1) (snocs σ (x :: xs)) = .never
        rw [xrun_succ_next hs]
        exact ih
      | next σ3 =>
        rw [hr] at ih
        show xrun M ansL (k + 1) (snocs σ (x :: xs)) = .next (snocs σ3 (x :: xs))
        rw [xrun_succ_next hs]
        exact ih
      | exit σ1 =>
        rw [hr] at ih
        obtain ⟨j, hj⟩ := ih
        exact ⟨j + 1, by rw [xrun_succ_next hs]; exact hj⟩

theorem snocs_halt {σ : XState m n} (x : Fin n) (xs : List (Fin n)) (h : Out M ansL σ .halt) :
    Out M ansL (snocs σ (x :: xs)) .halt := by
  rcases h with ⟨k, hk⟩ | ⟨e, _⟩
  · have hs := xrun_snocs M ansL x xs k σ
    cases hr : xrun M ansL k σ with
    | halted =>
      rw [hr] at hs
      exact Or.inl ⟨k, by rw [hs]; rfl⟩
    | never => rw [hr] at hk; exact nomatch hk
    | next σ' => rw [hr] at hk; exact nomatch hk
    | exit σ' => rw [hr] at hk; exact nomatch hk
  · exact nomatch e

theorem snocs_loop {σ : XState m n} (x : Fin n) (xs : List (Fin n)) (h : Out M ansL σ .loop) :
    Out M ansL (snocs σ (x :: xs)) .loop := by
  rcases h with ⟨k, hk⟩ | ⟨_, hall⟩
  · have hs := xrun_snocs M ansL x xs k σ
    cases hr : xrun M ansL k σ with
    | never =>
      rw [hr] at hs
      exact Or.inl ⟨k, by rw [hs]; rfl⟩
    | halted => rw [hr] at hk; exact nomatch hk
    | next σ' => rw [hr] at hk; exact nomatch hk
    | exit σ' => rw [hr] at hk; exact nomatch hk
  · refine Or.inr ⟨rfl, fun k => ?_⟩
    have hs := xrun_snocs M ansL x xs k σ
    have hk := hall k
    cases hr : xrun M ansL k σ with
    | next σ' =>
      rw [hr] at hs
      rw [hs]
      rfl
    | halted => rw [hr] at hk; exact nomatch hk
    | never => rw [hr] at hk; exact nomatch hk
    | exit σ' => rw [hr] at hk; exact nomatch hk

theorem snocs_wait {σ σ1 : XState m n} (x : Fin n) (xs : List (Fin n))
    (h : Out M ansL σ (.wait σ1)) :
    ∃ j, xrun M ansL j (snocs σ (x :: xs)) = .next (topB σ1 σ1.q [] x xs) := by
  obtain ⟨k, hk⟩ := xrun_of_wait h
  have hs := xrun_snocs M ansL x xs k σ
  rw [hk] at hs
  exact hs

theorem xstep_topB_halt {σ : XState m n} {s : Fin m} {bl br : List (Fin n)} {c : Fin n}
    (h : M.trans s c = .halt) : xstep M ansL (topB σ s bl c br) = .halted :=
  xstep_halt (σ := topB σ s bl c br) h

/-- A move right off the last of the new cells: the exit. -/
theorem xstep_topB_R_nil {σ : XState m n} {s q' : Fin m} {bl : List (Fin n)} {c w : Fin n}
    (h : M.trans s c = .step w .R q') :
    xstep M ansL (topB σ s bl c []) = .exit (topB σ q' bl w []) :=
  xstep_R_nil (σ := topB σ s bl c []) h rfl

theorem xstep_topB_R_cons {σ : XState m n} {s q' : Fin m} {bl ys : List (Fin n)}
    {c w y : Fin n} (h : M.trans s c = .step w .R q') :
    xstep M ansL (topB σ s bl c (y :: ys)) = .next (topB σ q' (w :: bl) y ys) :=
  xstep_R_cons (σ := topB σ s bl c (y :: ys)) h rfl

theorem xstep_topB_L_cons {σ : XState m n} {s r : Fin m} {ys br : List (Fin n)}
    {c w y : Fin n} (h : M.trans s c = .step w .L r) :
    xstep M ansL (topB σ s (y :: ys) c br) = .next (topB σ r ys y (w :: br)) :=
  xstep_L_cons (σ := topB σ s (y :: ys) c br) h rfl

/-- A move left off the first of the new cells: back onto the cells of `σ`,
    with the new cells as the head leaves them. -/
theorem xstep_topB_L_nil {σ : XState m n} {s r : Fin m} {br : List (Fin n)} {c w : Fin n}
    (h : M.trans s c = .step w .L r) (hr : σ.t.right = []) :
    xstep M ansL (topB σ s [] c br) = .next (snocs (resume σ r) (w :: br)) := by
  have h2 : xstep M ansL (topB σ s [] c br) =
      .next ⟨r, ⟨σ.t.left, σ.t.head, w :: br⟩, σ.a⟩ :=
    xstep_L_cons (σ := topB σ s [] c br) h rfl
  rw [h2]
  show XRes.next ⟨r, ⟨σ.t.left, σ.t.head, w :: br⟩, σ.a⟩ =
    XRes.next ⟨r, ⟨σ.t.left, σ.t.head, σ.t.right ++ w :: br⟩, σ.a⟩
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

/-! ## What the blocks of the open margin can do

The right margin is cut into *blocks* of the same number of cells. A block is
entered from the left in some state `q`, a *request*. Until the head steps
back off it to the left the block is *dealing with* `q`: each move right off
it is a request to the rest of the margin, and the head comes back in some
state, an *answer*. `Cert` holds four tables for this, and `Closed` is what
is checked of them:

- `held`: what a block can hold when a request enters it, its cells from
  the left;
- `back q r`: a margin entered in `q` can answer `r`;
- `seen q`: where a block dealing with `q` can be, as the state, the cells of
  the block before the head, the nearest first, the cell under the head and
  the cells after it;
- `ways q`: the pairs (block left, state gone out in) of the moves right off
  it a block dealing with `q` can make. The block is given from its last
  cell.

With blocks of one cell these are the tables of a cell. -/

/-- A place of the head in a block: state, cells before the head from the
    nearest, cell under it, cells after it. -/
abbrev Entry (m n : Nat) : Type := Fin m × List (Fin n) × Fin n × List (Fin n)

/-- The four tables. -/
structure Cert (m n : Nat) where
  held : List (List (Fin n))
  back : List (List Bool)
  seen : List (List (Entry m n))
  ways : List (List (List (Fin n) × Fin m))
  deriving DecidableEq

def Cert.backAt (C : Cert m n) (q r : Fin m) : Bool :=
  (C.back.getD q.val []).getD r.val false

def Cert.seenAt (C : Cert m n) (q : Fin m) : List (Entry m n) :=
  C.seen.getD q.val []

def Cert.waysAt (C : Cert m n) (q : Fin m) : List (List (Fin n) × Fin m) :=
  C.ways.getD q.val []

/-- The tables are closed under the instructions of `M`. -/
structure Closed (M : TM m n) (C : Cert m n) : Prop where
  enter : ∀ q c br, entryB M q = true → c :: br ∈ C.held → (q, [], c, br) ∈ C.seenAt q
  inR : ∀ q s bl c y ys w q', (s, bl, c, y :: ys) ∈ C.seenAt q →
    M.trans s c = .step w .R q' → (q', w :: bl, y, ys) ∈ C.seenAt q
  inL : ∀ q s y ys c br w r, (s, y :: ys, c, br) ∈ C.seenAt q →
    M.trans s c = .step w .L r → (r, ys, y, w :: br) ∈ C.seenAt q
  left : ∀ q s c br w r, (s, [], c, br) ∈ C.seenAt q → M.trans s c = .step w .L r →
    C.backAt q r = true ∧ w :: br ∈ C.held
  right : ∀ q s bl c w q', (s, bl, c, []) ∈ C.seenAt q → M.trans s c = .step w .R q' →
    (w :: bl, q') ∈ C.waysAt q
  way : ∀ q w bl q' r, (w :: bl, q') ∈ C.waysAt q → C.backAt q' r = true →
    (r, bl, w, []) ∈ C.seenAt q

/-! ## Systems that behave alike, and one more block on each

`Bisim R`: two exits related by `R` left in the same state, and whatever
answer of `back` comes, the two systems end alike, at exits related by `R`
again. `cong`: if `R` is such a relation, so is `Plus R`, which relates the
exits of the two systems with one more block each, when the block is left
holding the same and in the same state, by a way of the request it is dealing
with. -/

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

/-- Every run from a state whose left margin is in state `a` ends in some
    way. That every run ends in some way is the excluded middle for a run
    that need not repeat; for the states a side can be in, `outF` finds the
    end (`tot_of_valid`). -/
def Tot (M : TM m n) (ansL : Nat → Fin m → Ans m) (a : Nat) : Prop :=
  ∀ σ : XState m n, σ.a = a → ∃ o, Out M ansL σ o

/-- Exits related by `R` behave alike under every answer of `back`, and the
    runs from both end. -/
def Bisim (M : TM m n) (ansL : Nat → Fin m → Ans m) (C : Cert m n)
    (R : XState m n → XState m n → Prop) : Prop :=
  ∀ σ σ', R σ σ' → σ.q = σ'.q ∧ σ.t.right = [] ∧ σ'.t.right = [] ∧
    Tot M ansL σ.a ∧ Tot M ansL σ'.a ∧
    ∀ r, C.backAt σ.q r = true → Sim M ansL R (resume σ r) (resume σ' r)

/-- The relation on the exits of the systems with one more block. -/
def Plus (C : Cert m n) (R : XState m n → XState m n → Prop) (τ τ' : XState m n) : Prop :=
  ∃ σ σ' w bl q', R σ σ' ∧ τ = topB σ q' bl w [] ∧ τ' = topB σ' q' bl w [] ∧
    (w :: bl, q') ∈ C.waysAt σ.q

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
  obtain ⟨hq, h1, h2, t1, t2, hs⟩ := hB σ σ' h
  refine ⟨hq.symm, h2, h1, t2, t1, fun r hr o' ho' => ?_⟩
  rw [← hq] at hr
  obtain ⟨o, ho⟩ := t1 (resume σ r) rfl
  obtain ⟨o'', ho'', hrel⟩ := hs r hr o ho
  have e := out_fun ho'' ho'
  rw [e] at hrel
  exact ⟨o, ho, resRel_flip hrel⟩

theorem bisim_congr {R' : XState m n → XState m n → Prop} (hB : Bisim M ansL C R)
    (h1 : ∀ a b, R' a b → R a b) (h2 : ∀ a b, R a b → R' a b) : Bisim M ansL C R' := by
  intro σ σ' h
  obtain ⟨hq, hr1, hr2, t1, t2, hs⟩ := hB σ σ' (h1 _ _ h)
  refine ⟨hq, hr1, hr2, t1, t2, fun r hr o ho => ?_⟩
  obtain ⟨o', ho', hrel⟩ := hs r hr o ho
  exact ⟨o', ho', resRel_mono h2 hrel⟩

/-- The runs from inside the new block that end within `k` steps. -/
theorem cong_fin (hC : Closed M C) (hB : Bisim M ansL C R) :
    ∀ (k : Nat) (σ σ' : XState m n) (s : Fin m) (bl : List (Fin n)) (c : Fin n)
      (br : List (Fin n)) (o : XOut m n),
      R σ σ' → (s, bl, c, br) ∈ C.seenAt σ.q →
      fin (xrun M ansL k (topB σ s bl c br)) = some o →
      ∃ o', Out M ansL (topB σ' s bl c br) o' ∧ ResRel (Plus C R) o o' := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro σ σ' s bl c br o hR hseen hfin
    obtain ⟨hq, hr1, hr2, ht, _, hsim⟩ := hB σ σ' hR
    cases k with
    | zero => exact nomatch hfin
    | succ k =>
      cases hM : M.trans s c with
      | halt =>
        have h1 : xstep M ansL (topB σ s bl c br) = .halted := xstep_topB_halt hM
        rw [xrun_succ_halted h1] at hfin
        have e : XOut.halt = o := Option.some.inj hfin
        rw [← e]
        exact ⟨.halt, out_halt_of_step (xstep_topB_halt hM), trivial⟩
      | step w d r =>
        cases d with
        | R =>
          cases br with
          | nil =>
            have h1 : xstep M ansL (topB σ s bl c []) = .exit (topB σ r bl w []) :=
              xstep_topB_R_nil hM
            rw [xrun_succ_exit h1] at hfin
            have e : XOut.wait (topB σ r bl w []) = o := Option.some.inj hfin
            rw [← e]
            exact ⟨.wait (topB σ' r bl w []), out_wait_of_step (xstep_topB_R_nil hM),
              ⟨σ, σ', w, bl, r, hR, rfl, rfl, hC.right _ _ _ _ _ _ hseen hM⟩⟩
          | cons y ys =>
            have h1 : xstep M ansL (topB σ s bl c (y :: ys)) =
                .next (topB σ r (w :: bl) y ys) := xstep_topB_R_cons hM
            have h1' : xstep M ansL (topB σ' s bl c (y :: ys)) =
                .next (topB σ' r (w :: bl) y ys) := xstep_topB_R_cons hM
            rw [xrun_succ_next h1] at hfin
            obtain ⟨o', ho', hrel⟩ := ih k (Nat.lt_succ_self k) σ σ' r (w :: bl) y ys o hR
              (hC.inR _ _ _ _ _ _ _ _ hseen hM) hfin
            exact ⟨o', (out_of_step h1' _).2 ho', hrel⟩
        | L =>
          cases bl with
          | cons y ys =>
            have h1 : xstep M ansL (topB σ s (y :: ys) c br) =
                .next (topB σ r ys y (w :: br)) := xstep_topB_L_cons hM
            have h1' : xstep M ansL (topB σ' s (y :: ys) c br) =
                .next (topB σ' r ys y (w :: br)) := xstep_topB_L_cons hM
            rw [xrun_succ_next h1] at hfin
            obtain ⟨o', ho', hrel⟩ := ih k (Nat.lt_succ_self k) σ σ' r ys y (w :: br) o hR
              (hC.inL _ _ _ _ _ _ _ _ hseen hM) hfin
            exact ⟨o', (out_of_step h1' _).2 ho', hrel⟩
          | nil =>
            obtain ⟨hback, hheld⟩ := hC.left _ _ _ _ _ _ hseen hM
            have h1 : xstep M ansL (topB σ s [] c br) = .next (snocs (resume σ r) (w :: br)) :=
              xstep_topB_L_nil hM hr1
            have h1' : xstep M ansL (topB σ' s [] c br) =
                .next (snocs (resume σ' r) (w :: br)) := xstep_topB_L_nil hM hr2
            rw [xrun_succ_next h1] at hfin
            have hO : Out M ansL (snocs (resume σ r) (w :: br)) o := Or.inl ⟨k, hfin⟩
            obtain ⟨o0, ho0⟩ := ht (resume σ r) rfl
            obtain ⟨o0', ho0', hrel⟩ := hsim r hback o0 ho0
            cases o0 with
            | halt =>
              cases o0' with
              | halt =>
                rw [out_fun hO (snocs_halt w br ho0)]
                exact ⟨.halt, (out_of_step h1' _).2 (snocs_halt w br ho0'), trivial⟩
              | loop => exact False.elim hrel
              | wait _ => exact False.elim hrel
            | loop =>
              cases o0' with
              | loop =>
                rw [out_fun hO (snocs_loop w br ho0)]
                exact ⟨.loop, (out_of_step h1' _).2 (snocs_loop w br ho0'), trivial⟩
              | halt => exact False.elim hrel
              | wait _ => exact False.elim hrel
            | wait σ1 =>
              cases o0' with
              | halt => exact False.elim hrel
              | loop => exact False.elim hrel
              | wait σ1' =>
                have hR1 : R σ1 σ1' := hrel
                obtain ⟨j, hj⟩ := snocs_wait w br ho0
                obtain ⟨j', hj'⟩ := snocs_wait w br ho0'
                have hq1 : σ1.q = σ1'.q := (hB σ1 σ1' hR1).1
                obtain ⟨k1, hk1⟩ := xrun_of_wait ho0
                have hseen1 : (σ1.q, [], w, br) ∈ C.seenAt σ1.q :=
                  hC.enter _ _ _ (xrun_exit k1 _ hk1).2 hheld
                have hjk : j ≤ k := by
                  refine Decidable.byContradiction fun hn => ?_
                  have := fin_le hfin (show k ≤ j by omega)
                  rw [hj] at this
                  exact nomatch this
                have e : k = j + (k - j) := by omega
                rw [e, xrun_shift hj] at hfin
                obtain ⟨o', ho', hrel'⟩ :=
                  ih (k - j) (by omega) σ1 σ1' σ1.q [] w br o hR1 hseen1 hfin
                refine ⟨o', (out_of_step h1' _).2 ((out_shift hj' _).2 ?_), hrel'⟩
                rw [← hq1]
                exact ho'

/-- The two systems with the head at the same place of the new block, in the
    same state, end alike. -/
theorem cong_top (hC : Closed M C) (hB : Bisim M ansL C R) {σ σ' : XState m n} {s : Fin m}
    {bl br : List (Fin n)} {c : Fin n} (hR : R σ σ') (hseen : (s, bl, c, br) ∈ C.seenAt σ.q) :
    Sim M ansL (Plus C R) (topB σ s bl c br) (topB σ' s bl c br) := by
  intro o ho
  rcases ho with ⟨k, hk⟩ | ⟨e, hall⟩
  · exact cong_fin hC hB k σ σ' s bl c br o hR hseen hk
  · obtain ⟨hq, -, -, -, ht', -⟩ := hB σ σ' hR
    obtain ⟨o', ho'⟩ := ht' (topB σ' s bl c br) rfl
    refine ⟨o', ho', ?_⟩
    rw [e]
    rcases ho' with ⟨k', hk'⟩ | ⟨e', _⟩
    · obtain ⟨o'', ho'', hrel⟩ :=
        cong_fin hC (bisim_flip hB) k' σ' σ s bl c br o' hR (by rw [← hq]; exact hseen) hk'
      have e2 : o'' = .loop := out_fun ho'' (Or.inr ⟨rfl, hall⟩)
      rw [e2] at hrel
      cases o' with
      | loop => trivial
      | halt => exact False.elim hrel
      | wait _ => exact False.elim hrel
    · rw [e']
      trivial

/-- One more block on each of two systems that behave alike: they behave
    alike. -/
theorem cong (hC : Closed M C) (hB : Bisim M ansL C R) : Bisim M ansL C (Plus C R) := by
  rintro τ τ' ⟨σ, σ', w, bl, q', hR, rfl, rfl, hway⟩
  obtain ⟨-, -, -, t1, t2, -⟩ := hB σ σ' hR
  refine ⟨rfl, rfl, rfl, t1, t2, fun r hr => ?_⟩
  exact cong_top hC hB hR (hC.way _ _ _ _ _ hway hr)

/-- The same for runs that have not yet been at the exit, from a state whose
    runs end: the new block holds something of `held`. -/
theorem cong_start (hC : Closed M C) (hB : Bisim M ansL C R) {σ0 σ0' : XState m n}
    (hS : Sim M ansL R σ0 σ0') (h0 : Tot M ansL σ0.a) {x : Fin n} {xs : List (Fin n)}
    (hx : x :: xs ∈ C.held) :
    Sim M ansL (Plus C R) (snocs σ0 (x :: xs)) (snocs σ0' (x :: xs)) := by
  intro o ho
  obtain ⟨o0, ho0⟩ := h0 σ0 rfl
  obtain ⟨o0', ho0', hrel⟩ := hS o0 ho0
  cases o0 with
  | halt =>
    cases o0' with
    | halt =>
      rw [out_fun ho (snocs_halt x xs ho0)]
      exact ⟨.halt, snocs_halt x xs ho0', trivial⟩
    | loop => exact False.elim hrel
    | wait _ => exact False.elim hrel
  | loop =>
    cases o0' with
    | loop =>
      rw [out_fun ho (snocs_loop x xs ho0)]
      exact ⟨.loop, snocs_loop x xs ho0', trivial⟩
    | halt => exact False.elim hrel
    | wait _ => exact False.elim hrel
  | wait σ1 =>
    cases o0' with
    | halt => exact False.elim hrel
    | loop => exact False.elim hrel
    | wait σ1' =>
      have hR1 : R σ1 σ1' := hrel
      obtain ⟨j, hj⟩ := snocs_wait x xs ho0
      obtain ⟨j', hj'⟩ := snocs_wait x xs ho0'
      have hq1 : σ1.q = σ1'.q := (hB σ1 σ1' hR1).1
      obtain ⟨k1, hk1⟩ := xrun_of_wait ho0
      have ho2 : Out M ansL (topB σ1 σ1.q [] x xs) o := (out_shift hj o).1 ho
      obtain ⟨o', ho', hrel'⟩ :=
        cong_top hC hB hR1 (hC.enter _ _ _ (xrun_exit k1 _ hk1).2 hx) o ho2
      refine ⟨o', (out_shift hj' o').2 ?_, hrel'⟩
      rw [← hq1]
      exact ho'

end Cong

variable [NeZero n]

/-! ## The system follows the run

The left margin is a `Side` of the mirror image. `XRel SL lo σ c`: the
configuration `c` holds the zipper of `σ` on the cells from `lo` on, with
blanks beyond it, and its left margin is in the state of `σ`. -/

/-- The state `a` of the left margin is one some tape is in. -/
def Valid {M : TM m n} (SL : Side M.reflect) (a : Nat) : Prop :=
  ∃ f P, SL.Holds a f P

theorem valid_zero {M : TM m n} (SL : Side M.reflect) : Valid SL 0 :=
  ⟨fun _ => blank n, 0, SL.blank _ _ fun _ _ => rfl⟩

theorem valid_lt {M : TM m n} (SL : Side M.reflect) {a : Nat} (h : Valid SL a) : a < SL.size := by
  obtain ⟨f, P, h⟩ := h
  exact SL.lt _ _ _ h

/-- A step keeps the number of cells and a state of the left margin that
    some tape is in. -/
theorem xstep_next {M : TM m n} (SL : Side M.reflect) {σ σ' : XState m n}
    (h : xstep M SL.ans σ = .next σ') :
    σ'.t.left.length + 1 + σ'.t.right.length = σ.t.left.length + 1 + σ.t.right.length ∧
      (Valid SL σ.a → Valid SL σ'.a) := by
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
        injection h with e
        rw [← e]
        refine ⟨?_, id⟩
        show (σ.t.left.length + 1) + 1 + xs.length = σ.t.left.length + 1 + (xs.length + 1)
        omega
      | nil =>
        rw [xstep_R_nil hM hr] at h
        exact nomatch h
    | L =>
      cases hl : σ.t.left with
      | cons x xs =>
        rw [xstep_L_cons hM hl] at h
        injection h with e
        rw [← e]
        refine ⟨?_, id⟩
        show xs.length + 1 + (σ.t.right.length + 1) = (xs.length + 1) + 1 + σ.t.right.length
        omega
      | nil =>
        rw [xstep_L_nil hM hl] at h
        cases ha : SL.ans σ.a q' with
        | halts => rw [ha] at h; exact nomatch h
        | never => rw [ha] at h; exact nomatch h
        | returns r a' =>
          rw [ha] at h
          injection h with e
          rw [← e]
          refine ⟨rfl, ?_⟩
          rintro ⟨f, P, hH⟩
          have hM2 : M.reflect.trans σ.q σ.t.head = .step w .R q' := by
            show (match M.trans σ.q σ.t.head with
              | .halt => Action.halt
              | .step w d q' => Action.step w d.flip q') = _
            rw [hM]
            rfl
          have hs := SL.sound σ.a ⟨q', P, f⟩ hH (entry_of_step hM2)
          have hs' : match SL.ans σ.a q' with
              | .halts => ∃ j, halting M.reflect (iter M.reflect j ⟨q', P, f⟩)
              | .never => ∀ j, ¬ halting M.reflect (iter M.reflect j ⟨q', P, f⟩)
              | .returns r a' => ∃ j, (∀ i, i ≤ j → ¬ halting M.reflect (iter M.reflect i ⟨q', P, f⟩)) ∧
                  (iter M.reflect (j + 1) ⟨q', P, f⟩).q = r ∧
                  (iter M.reflect (j + 1) ⟨q', P, f⟩).p = P - 1 ∧
                  SL.Holds a' (iter M.reflect (j + 1) ⟨q', P, f⟩).f P ∧
                  ∀ x, x < P → (iter M.reflect (j + 1) ⟨q', P, f⟩).f x = f x := hs
          rw [ha] at hs'
          obtain ⟨j, _, _, _, h4, _⟩ := hs'
          exact ⟨_, _, h4⟩

theorem xrun_next_inv {M : TM m n} (SL : Side M.reflect) :
    ∀ (k : Nat) (σ σ' : XState m n), xrun M SL.ans k σ = .next σ' →
      σ'.t.left.length + 1 + σ'.t.right.length = σ.t.left.length + 1 + σ.t.right.length ∧
        (Valid SL σ.a → Valid SL σ'.a)
  | 0, σ, σ', h => by
    have e : XRes.next σ = XRes.next σ' := h
    injection e with e
    rw [e]
    exact ⟨rfl, id⟩
  | k + 1, σ, σ', h => by
    cases hs : xstep M SL.ans σ with
    | halted => rw [xrun_succ_halted hs] at h; exact nomatch h
    | never => rw [xrun_succ_never hs] at h; exact nomatch h
    | exit σ1 => rw [xrun_succ_exit hs] at h; exact nomatch h
    | next σ1 =>
      rw [xrun_succ_next hs] at h
      obtain ⟨h1, h2⟩ := xrun_next_inv SL k σ1 σ' h
      obtain ⟨h3, h4⟩ := xstep_next SL hs
      exact ⟨h1.trans h3, fun hv => h2 (h4 hv)⟩

theorem xrun_exit_inv {M : TM m n} (SL : Side M.reflect) :
    ∀ (k : Nat) (σ σ1 : XState m n), xrun M SL.ans k σ = .exit σ1 →
      σ1.t.left.length + 1 = σ.t.left.length + 1 + σ.t.right.length ∧
        (Valid SL σ.a → Valid SL σ1.a)
  | 0, _, _, h => nomatch h
  | k + 1, σ, σ1, h => by
    cases hs : xstep M SL.ans σ with
    | halted => rw [xrun_succ_halted hs] at h; exact nomatch h
    | never => rw [xrun_succ_never hs] at h; exact nomatch h
    | exit σ2 =>
      rw [xrun_succ_exit hs] at h
      injection h with e
      rw [← e]
      obtain ⟨_, _, h3, h4⟩ := xstep_exit hs
      exact ⟨h4, fun hv => by rw [h3]; exact hv⟩
    | next σ2 =>
      rw [xrun_succ_next hs] at h
      obtain ⟨h1, h2⟩ := xrun_exit_inv SL k σ2 σ1 h
      obtain ⟨h3, h4⟩ := xstep_next SL hs
      exact ⟨h1.trans h3, fun hv => h2 (h4 hv)⟩

/-- The configuration `c` is in the state `σ` of the system. -/
def XRel {M : TM m n} (SL : Side M.reflect) (lo : Int) (σ : XState m n) (c : PConf m n) : Prop :=
  Rep lo c σ.q σ.t ∧ SL.Holds σ.a (fun x => c.f (-x)) (-(lo - 1))

/-- What one step of the system says of the run. -/
theorem xrel_step {M : TM m n} (SL : Side M.reflect) {lo : Int} {σ : XState m n}
    {c : PConf m n} (h : XRel SL lo σ c) :
    match xstep M SL.ans σ with
    | .halted => ∃ j, halting M (iter M j c)
    | .never => ∀ j, ¬ halting M (iter M j c)
    | .next σ' => ∃ j, (∀ i, i ≤ j → ¬ halting M (iter M i c)) ∧
        XRel SL lo σ' (iter M (j + 1) c)
    | .exit σ1 => ¬ halting M c ∧
        (next M c).p = lo + ((σ1.t.left.length + 1 : Nat) : Int) := by
  obtain ⟨hrep, hH⟩ := h
  have hp := hrep.p
  cases hM : M.trans σ.q σ.t.head with
  | halt =>
    rw [xstep_halt hM]
    exact ⟨0, rep_halt hrep (vstep_halt hM)⟩
  | step w d q' =>
    have hM' : M.trans c.q (c.f c.p) = .step w d q' := by rw [hrep.q, hrep.head]; exact hM
    have hne : ∀ x, x ≠ c.p → (next M c).f x = c.f x := fun x hx => next_f_of_ne M c hx
    have hH1 : SL.Holds σ.a (fun x => (next M c).f (-x)) (-(lo - 1)) :=
      SL.ext _ _ _ _ (fun x hx => (hne (-x) (by omega)).symm) hH
    cases d with
    | R =>
      cases hr : σ.t.right with
      | cons x xs =>
        rw [xstep_R_cons hM hr]
        have hv : vstep M σ.q σ.t = .more q' ⟨w :: σ.t.left, x, xs⟩ := by
          have h1 := vstep_R (M := M) hM
          rw [hr] at h1
          exact h1
        obtain ⟨hnh, hrep'⟩ := rep_more hrep hv
        refine ⟨0, fun i hi => ?_, hrep', hH1⟩
        have e : i = 0 := by omega
        rw [e]
        exact hnh
      | nil =>
        rw [xstep_R_nil hM hr]
        have hv : vstep M σ.q σ.t = .more q' ⟨w :: σ.t.left, blank n, []⟩ := by
          have h1 := vstep_R (M := M) hM
          rw [hr] at h1
          exact h1
        obtain ⟨hnh, hrep'⟩ := rep_more hrep hv
        exact ⟨hnh, hrep'.p⟩
    | L =>
      cases hl : σ.t.left with
      | cons x xs =>
        rw [xstep_L_cons hM hl]
        obtain ⟨hnh, hrep'⟩ := rep_more hrep (vstep_L_cons hM hl)
        refine ⟨0, fun i hi => ?_, hrep', hH1⟩
        have e : i = 0 := by omega
        rw [e]
        exact hnh
      | nil =>
        rw [xstep_L_nil hM hl]
        obtain ⟨hnh, hq, hpn, hf⟩ := rep_back hrep (vstep_L_nil hM hl)
        have hH2 : SL.Holds σ.a (fun x => (next M c).f (-x)) (-(next M c).p) := by
          rw [hpn]
          exact hH1
        have hM2 : M.reflect.trans c.q (c.f c.p) = .step w .R q' := by
          show (match M.trans c.q (c.f c.p) with
            | .halt => Action.halt
            | .step w d q' => Action.step w d.flip q') = _
          rw [hM']
          rfl
        have hent : entryB M.reflect (next M c).q = true := by
          rw [hq]
          exact entry_of_step hM2
        have hs := SL.sound_left σ.a (next M c) hH2 hent
        rw [hq] at hs
        cases ha : SL.ans σ.a q' with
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
          refine ⟨j + 1, ?_, ?_, ?_⟩
          · intro i hi
            cases i with
            | zero => exact hnh
            | succ i =>
              rw [iter_succ']
              exact h1 i (by omega)
          · rw [iter_succ']
            refine ⟨h2, ?_, ?_, ?_, ?_⟩
            · show (iter M (j + 1) (next M c)).p = lo + ((0 : Nat) : Int)
              omega
            · show (iter M (j + 1) (next M c)).f (iter M (j + 1) (next M c)).p = w
              rw [h3, h5 _ (by omega)]
              have h6 := hf 0
              have e : (next M c).p + 1 = lo + ((0 : Nat) : Int) := by omega
              rw [e, h6]
              rfl
            · intro i hi
              exact absurd hi (Nat.not_lt_zero i)
            · intro i
              show (iter M (j + 1) (next M c)).f ((iter M (j + 1) (next M c)).p + 1 + i) =
                σ.t.right.getD i (blank n)
              rw [h3, h5 _ (by omega)]
              have h6 := hf (i + 1)
              have e : (next M c).p + 1 + 1 + (i : Int) = lo + ((i + 1 : Nat) : Int) := by omega
              rw [e, h6, List.getD_cons_succ]
          · rw [iter_succ']
            show SL.Holds a' (fun x => (iter M (j + 1) (next M c)).f (-x)) (-(lo - 1))
            have e : -(lo - 1) = -(next M c).p := by omega
            rw [e]
            exact h4

/-- What the system's result after `k` steps says of the run from `c`. -/
def XSem {M : TM m n} (SL : Side M.reflect) (lo : Int) (c : PConf m n) (k : Nat) :
    XRes m n → Prop
  | .halted => ∃ j, halting M (iter M j c)
  | .never => ∀ j, ¬ halting M (iter M j c)
  | .next σ' => ∃ j, k ≤ j ∧ (∀ i, i < j → ¬ halting M (iter M i c)) ∧
      XRel SL lo σ' (iter M j c)
  | .exit σ1 => ∃ j, (∀ i, i ≤ j → ¬ halting M (iter M i c)) ∧
      (iter M (j + 1) c).p = lo + ((σ1.t.left.length + 1 : Nat) : Int)

/-- The system follows the run, up to the exit. -/
theorem xrel_run {M : TM m n} (SL : Side M.reflect) (lo : Int) :
    ∀ (k : Nat) (σ : XState m n) (c : PConf m n), XRel SL lo σ c →
      XSem SL lo c k (xrun M SL.ans k σ)
  | 0, σ, c, h => ⟨0, Nat.le_refl 0, fun i hi => absurd hi (Nat.not_lt_zero i), h⟩
  | k + 1, σ, c, h => by
    have hs := xrel_step SL h
    cases ha : xstep M SL.ans σ with
    | halted =>
      rw [ha] at hs
      rw [xrun_succ_halted ha]
      exact hs
    | never =>
      rw [ha] at hs
      rw [xrun_succ_never ha]
      exact hs
    | exit σ1 =>
      rw [ha] at hs
      rw [xrun_succ_exit ha]
      refine ⟨0, fun i hi => ?_, hs.2⟩
      have e : i = 0 := by omega
      rw [e]
      exact hs.1
    | next σ2 =>
      rw [ha] at hs
      obtain ⟨j0, h1, h2⟩ := hs
      rw [xrun_succ_next ha]
      have ih := xrel_run SL lo k σ2 _ h2
      cases hr : xrun M SL.ans k σ2 with
      | halted =>
        rw [hr] at ih
        obtain ⟨j, hj⟩ := ih
        exact ⟨j + (j0 + 1), by rw [iter_add]; exact hj⟩
      | never =>
        rw [hr] at ih
        intro j
        by_cases hj : j ≤ j0
        · exact h1 j hj
        · have e : j = (j - (j0 + 1)) + (j0 + 1) := by omega
          rw [e, iter_add]
          exact ih _
      | next σ' =>
        rw [hr] at ih
        obtain ⟨j, hj, h3, h4⟩ := ih
        refine ⟨j + (j0 + 1), by omega, fun i hi => ?_, by rw [iter_add]; exact h4⟩
        by_cases hi0 : i ≤ j0
        · exact h1 i hi0
        · have e : i = (i - (j0 + 1)) + (j0 + 1) := by omega
          rw [e, iter_add]
          exact h3 _ (by omega)
      | exit σ1 =>
        rw [hr] at ih
        obtain ⟨j, h3, h4⟩ := ih
        refine ⟨j + (j0 + 1), fun i hi => ?_, ?_⟩
        · by_cases hi0 : i ≤ j0
          · exact h1 i hi0
          · have e : i = (i - (j0 + 1)) + (j0 + 1) := by omega
            rw [e, iter_add]
            exact h3 _ (by omega)
        · have e : j + (j0 + 1) + 1 = (j + 1) + (j0 + 1) := by omega
          rw [e, iter_add]
          exact h4

/-! ## The levels

`init q t d` is the system on the cells given and `d` more cells to their
right, blank at the start. `Out (init q t d)` is how the run of the machine
goes up to the first time the head leaves those cells to the right. Level
`d` with blocks of `j + 1` cells, `lev j q t d`, is that with `d` blocks. -/

/-- The state of the system at the start, with `d` blank cells after the
    cells given. -/
def init (q : Fin m) (t : Tape n) (d : Nat) : XState m n :=
  ⟨q, ⟨t.left, t.head, t.right ++ List.replicate d (blank n)⟩, 0⟩

/-- Level `d` with blocks of `j + 1` cells: the system on the cells given and
    `d` blank blocks after them. -/
def lev (j : Nat) (q : Fin m) (t : Tape n) (d : Nat) : XState m n :=
  init q t (d * (j + 1))

theorem replicate_add {α : Type} (x : α) : ∀ a b : Nat,
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x
  | 0, b => by rw [Nat.zero_add]; rfl
  | a + 1, b => by
    rw [Nat.add_right_comm, List.replicate_succ, List.replicate_succ, replicate_add x a b]
    rfl

theorem lev_succ (j : Nat) (q : Fin m) (t : Tape n) (d : Nat) :
    lev j q t (d + 1) = snocs (lev j q t d) (blank n :: List.replicate j (blank n)) := by
  show XState.mk q ⟨t.left, t.head, t.right ++ List.replicate ((d + 1) * (j + 1)) (blank n)⟩ 0 =
    XState.mk q ⟨t.left, t.head,
      (t.right ++ List.replicate (d * (j + 1)) (blank n)) ++ List.replicate (j + 1) (blank n)⟩ 0
  rw [Nat.succ_mul, replicate_add, List.append_assoc]

theorem getD_replicate_blank : ∀ (d i : Nat),
    (List.replicate d (blank n)).getD i (blank n) = blank n
  | 0, _ => List.getD_nil
  | _ + 1, 0 => rfl
  | d + 1, i + 1 => by
    rw [List.replicate_succ, List.getD_cons_succ]
    exact getD_replicate_blank d i

theorem getD_append_blank (d : Nat) : ∀ (l : List (Fin n)) (i : Nat),
    (l ++ List.replicate d (blank n)).getD i (blank n) = l.getD i (blank n)
  | [], i => by
    rw [List.nil_append, List.getD_nil]
    exact getD_replicate_blank d i
  | _ :: _, 0 => rfl
  | x :: l, i + 1 => by
    rw [List.cons_append, List.getD_cons_succ, List.getD_cons_succ]
    exact getD_append_blank d l i

theorem xrel_init {M : TM m n} (SL : Side M.reflect) (q : Fin m) (t : Tape n) (d : Nat) :
    XRel SL (-(t.left.length : Int)) (init q t d) (PConf.ofTape q 0 t) := by
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show (0 : Int) = -(t.left.length : Int) + (t.left.length : Nat)
    omega
  · show t.cell 0 0 = t.head
    exact Tape.cell_self t 0
  · intro i hi
    show t.cell 0 (0 - 1 - i) = t.left.getD i (blank n)
    unfold Tape.cell
    rw [if_neg (by omega), if_pos (by omega)]
    have e : (0 - (0 - 1 - (i : Int)) - 1).toNat = i := by omega
    rw [e]
  · intro i
    show t.cell 0 (0 + 1 + i) = (t.right ++ List.replicate d (blank n)).getD i (blank n)
    rw [getD_append_blank]
    unfold Tape.cell
    rw [if_neg (by omega), if_neg (by omega)]
    have e : (0 + 1 + (i : Int) - 0 - 1).toNat = i := by omega
    rw [e]
  · refine SL.blank _ _ fun x hx => ?_
    show t.cell 0 (-x) = blank n
    exact t.cell_left 0 (-x) (by omega)

omit [NeZero n] in
/-- The head moves at most one cell a step. -/
theorem pos_le (M : TM m n) (c : PConf m n) : ∀ t : Nat, (iter M t c).p ≤ c.p + t
  | 0 => by
    show c.p ≤ c.p + ((0 : Nat) : Int)
    omega
  | t + 1 => by
    have h1 := pos_le M c t
    have h2 := next_p M (iter M t c)
    have e : (iter M (t + 1) c).p = (next M (iter M t c)).p := rfl
    omega

section Levels

variable {M : TM m n} (SL : Side M.reflect) (q : Fin m) (t : Tape n)

/-- A level that ends on a halting instruction: the machine halts. -/
theorem halts_of_out_halt {d : Nat} (h : Out M SL.ans (init q t d) .halt) :
    ∃ j, halting M (iter M j (PConf.ofTape q 0 t)) := by
  rcases h with ⟨k, hk⟩ | ⟨e, _⟩
  · have hs := xrel_run SL _ k _ _ (xrel_init SL q t d)
    cases hr : xrun M SL.ans k (init q t d) with
    | halted => rw [hr] at hs; exact hs
    | never => rw [hr] at hk; exact nomatch hk
    | next σ' => rw [hr] at hk; exact nomatch hk
    | exit σ' => rw [hr] at hk; exact nomatch hk
  · exact nomatch e

/-- A level that never ends: the machine never halts. -/
theorem never_of_out_loop {d : Nat} (h : Out M SL.ans (init q t d) .loop) :
    ∀ j, ¬ halting M (iter M j (PConf.ofTape q 0 t)) := by
  rcases h with ⟨k, hk⟩ | ⟨_, hall⟩
  · have hs := xrel_run SL _ k _ _ (xrel_init SL q t d)
    cases hr : xrun M SL.ans k (init q t d) with
    | never => rw [hr] at hs; exact hs
    | halted => rw [hr] at hk; exact nomatch hk
    | next σ' => rw [hr] at hk; exact nomatch hk
    | exit σ' => rw [hr] at hk; exact nomatch hk
  · intro j
    have hs := xrel_run SL _ (j + 1) _ _ (xrel_init SL q t d)
    have hk := hall (j + 1)
    cases hr : xrun M SL.ans (j + 1) (init q t d) with
    | next σ' =>
      rw [hr] at hs
      obtain ⟨j', hj', hno, _⟩ := hs
      exact hno j (by omega)
    | halted => rw [hr] at hk; exact nomatch hk
    | never => rw [hr] at hk; exact nomatch hk
    | exit σ' => rw [hr] at hk; exact nomatch hk

end Levels

/-! ## The end of a run, computed

A run of the system that is in one state twice never ends, and one that has
not ended after as many steps as the system has states has been in one state
twice. `outF` follows the run and compares each state with one kept from
before, which it replaces after one step, then three, then seven, and so on,
so that a run that never ends is found out about as soon as it repeats. -/

/-- The number of cells of a tape. -/
def tw (t : Tape n) : Nat := t.left.length + 1 + t.right.length

omit [NeZero n] in
theorem tw_pos (t : Tape n) : 0 < tw t := Nat.succ_le_of_lt (by unfold tw; omega)

omit [NeZero n] in
theorem XState.ext' : ∀ {σ σ' : XState m n}, σ.q = σ'.q → σ.t = σ'.t → σ.a = σ'.a → σ = σ'
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl

omit [NeZero n] in
theorem tape_ext : ∀ {t t' : Tape n}, t.left = t'.left → t.head = t'.head →
    t.right = t'.right → t = t'
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl

section Cycle

omit [NeZero n]

variable {M : TM m n} {ansL : Nat → Fin m → Ans m}

theorem xrun_next_of_le {b : Nat} {σ σ' : XState m n} (h : xrun M ansL b σ = .next σ')
    {a : Nat} (hab : a ≤ b) : ∃ σ'', xrun M ansL a σ = .next σ'' := by
  have e : b = a + (b - a) := by omega
  rw [e, xrun_add] at h
  cases ha : xrun M ansL a σ with
  | halted => rw [ha] at h; exact nomatch h
  | never => rw [ha] at h; exact nomatch h
  | exit σ1 => rw [ha] at h; exact nomatch h
  | next σ'' => exact ⟨σ'', rfl⟩

theorem xrun_cycle_mul {d : Nat} {σ : XState m n} (h : xrun M ansL d σ = .next σ) :
    ∀ r, xrun M ansL (r * d) σ = .next σ
  | 0 => by
    rw [Nat.zero_mul]
    rfl
  | r + 1 => by
    rw [Nat.succ_mul, xrun_add, xrun_cycle_mul h r]
    exact h

/-- A system that is in the same state at two times goes on for ever. -/
theorem xrun_cycle {i j : Nat} {σ0 σ : XState m n} (hi : xrun M ansL i σ0 = .next σ)
    (hj : xrun M ansL j σ0 = .next σ) (hij : i < j) (k : Nat) :
    ∃ σ', xrun M ansL k σ0 = .next σ' := by
  have hd : xrun M ansL (j - i) σ = .next σ := by
    have e : j = i + (j - i) := by omega
    rw [e, xrun_add, hi] at hj
    exact hj
  have hK : xrun M ansL (i + k * (j - i)) σ0 = .next σ := by
    rw [xrun_add, hi]
    exact xrun_cycle_mul hd k
  refine xrun_next_of_le hK ?_
  have := Nat.le_mul_of_pos_right k (show 0 < j - i by omega)
  omega

end Cycle

/-- The number of states a system on the cells of `σ` has. -/
def cap (sL : Nat) (σ : XState m n) : Nat :=
  n ^ tw σ.t * tw σ.t * m * sL

/-- A number for a result that is a state. -/
def codeR (h sL : Nat) : XRes m n → Nat
  | .next σ => Typed.acode h sL 1 ⟨σ.q, σ.t, σ.a, 0⟩
  | _ => 0

/-- The run from `σ`, for at most `f` more steps. `τ` is a state the run was
    in before; if the run is in it again it never ends. After `left` more
    steps `τ` is replaced by the state then, for twice as many steps. -/
def outG (M : TM m n) (ansL : Nat → Fin m → Ans m) :
    Nat → XState m n → XState m n → Nat → Nat → XOut m n
  | 0, _, _, _, _ => .loop
  | f + 1, σ, τ, left, span =>
    match xstep M ansL σ with
    | .halted => .halt
    | .never => .loop
    | .exit σ1 => .wait σ1
    | .next σ' =>
      if σ' = τ then .loop
      else
        match left with
        | 0 => outG M ansL f σ' σ' (2 * span + 1) (2 * span + 1)
        | l + 1 => outG M ansL f σ' τ l span

/-- How the run from `σ` ends: follow it until it ends, is in a state a
    second time, or has made as many steps as the system has states. -/
def outF (M : TM m n) (ansL : Nat → Fin m → Ans m) (sL : Nat) (σ : XState m n) : XOut m n :=
  outG M ansL (cap sL σ) σ σ 0 0

/-- A run that has not ended after as many steps as the system has states
    never ends. -/
theorem loop_of_cap {M : TM m n} (SL : Side M.reflect) {σ σN : XState m n}
    (hv : Valid SL σ.a) (hr : xrun M SL.ans (cap SL.size σ) σ = .next σN) :
    Out M SL.ans σ .loop := by
  have hex : ∀ k, k ≤ cap SL.size σ → ∃ σ', xrun M SL.ans k σ = .next σ' :=
    fun k hk => xrun_next_of_le hr hk
  have hfit : ∀ k σ', xrun M SL.ans k σ = .next σ' →
      Typed.Fits (tw σ.t) SL.size 1 ⟨σ'.q, σ'.t, σ'.a, 0⟩ := by
    intro k σ' hσ'
    obtain ⟨h1, h2⟩ := xrun_next_inv SL k σ σ' hσ'
    exact ⟨h1, valid_lt SL (h2 hv), Nat.zero_lt_one⟩
  obtain ⟨i, j, hij, hj, he⟩ := exists_repeat_nat (cap SL.size σ)
    (fun k => codeR (tw σ.t) SL.size (xrun M SL.ans k σ))
    (fun k hk => by
      obtain ⟨σ', hσ'⟩ := hex k hk
      show codeR (tw σ.t) SL.size (xrun M SL.ans k σ) < _
      rw [hσ']
      have := Typed.acode_lt (hfit k σ' hσ')
      rw [Nat.mul_one] at this
      exact this)
  obtain ⟨σi, hσi⟩ := hex i (by omega)
  obtain ⟨σj, hσj⟩ := hex j hj
  have he' : codeR (tw σ.t) SL.size (xrun M SL.ans i σ) =
      codeR (tw σ.t) SL.size (xrun M SL.ans j σ) := he
  rw [hσi, hσj] at he'
  have heq0 := Typed.acode_inj (hfit i σi hσi) (hfit j σj hσj) he'
  have heq : σi = σj :=
    XState.ext' (congrArg Typed.AState.q heq0) (congrArg Typed.AState.t heq0)
      (congrArg Typed.AState.aL heq0)
  rw [← heq] at hσj
  refine Or.inr ⟨rfl, fun k => ?_⟩
  obtain ⟨σ', hσ'⟩ := xrun_cycle hσi hσj hij k
  rw [hσ']
  rfl

theorem outG_spec {M : TM m n} (SL : Side M.reflect) {σ0 : XState m n} (hv : Valid SL σ0.a) :
    ∀ (f : Nat) (σ τ : XState m n) (left span i j : Nat),
      xrun M SL.ans j σ0 = .next σ → xrun M SL.ans i σ0 = .next τ → i ≤ j →
      j + f = cap SL.size σ0 → Out M SL.ans σ0 (outG M SL.ans f σ τ left span)
  | 0, σ, τ, left, span, i, j, hj, _, _, hf => by
    have e : j = cap SL.size σ0 := by omega
    rw [e] at hj
    exact loop_of_cap SL hv hj
  | f + 1, σ, τ, left, span, i, j, hj, hi, hij, hf => by
    cases hs : xstep M SL.ans σ with
    | halted =>
      have e : outG M SL.ans (f + 1) σ τ left span = .halt := by simp only [outG, hs]
      rw [e]
      exact Or.inl ⟨j + 1, by rw [xrun_shift hj, xrun_succ_halted hs]; rfl⟩
    | never =>
      have e : outG M SL.ans (f + 1) σ τ left span = .loop := by simp only [outG, hs]
      rw [e]
      exact Or.inl ⟨j + 1, by rw [xrun_shift hj, xrun_succ_never hs]; rfl⟩
    | exit σ1 =>
      have e : outG M SL.ans (f + 1) σ τ left span = .wait σ1 := by simp only [outG, hs]
      rw [e]
      exact Or.inl ⟨j + 1, by rw [xrun_shift hj, xrun_succ_exit hs]; rfl⟩
    | next σ' =>
      have hj' : xrun M SL.ans (j + 1) σ0 = .next σ' := by
        rw [xrun_shift hj, xrun_succ_next hs]
        rfl
      by_cases he : σ' = τ
      · have e : outG M SL.ans (f + 1) σ τ left span = .loop := by
          simp only [outG, hs, if_pos he]
        rw [e]
        rw [he] at hj'
        refine Or.inr ⟨rfl, fun k => ?_⟩
        obtain ⟨σ'', hσ''⟩ := xrun_cycle hi hj' (by omega) k
        rw [hσ'']
        rfl
      · cases left with
        | zero =>
          have e : outG M SL.ans (f + 1) σ τ 0 span =
              outG M SL.ans f σ' σ' (2 * span + 1) (2 * span + 1) := by
            simp only [outG, hs, if_neg he]
          rw [e]
          exact outG_spec SL hv f σ' σ' _ _ (j + 1) (j + 1) hj' hj' (Nat.le_refl _) (by omega)
        | succ l =>
          have e : outG M SL.ans (f + 1) σ τ (l + 1) span = outG M SL.ans f σ' τ l span := by
            simp only [outG, hs, if_neg he]
          rw [e]
          exact outG_spec SL hv f σ' τ l span i (j + 1) hj' hi (by omega) (by omega)

theorem outF_spec {M : TM m n} (SL : Side M.reflect) {σ : XState m n} (hv : Valid SL σ.a) :
    Out M SL.ans σ (outF M SL.ans SL.size σ) :=
  outG_spec SL hv _ σ σ 0 0 0 0 rfl rfl (Nat.le_refl 0) (Nat.zero_add _)

/-- What is known of an exit. -/
theorem exit_props {M : TM m n} (SL : Side M.reflect) {σ σ1 : XState m n}
    (h : Out M SL.ans σ (.wait σ1)) :
    σ1.t.right = [] ∧ entryB M σ1.q = true ∧
      σ1.t.left.length + 1 = σ.t.left.length + 1 + σ.t.right.length ∧
      (Valid SL σ.a → Valid SL σ1.a) := by
  obtain ⟨k, hk⟩ := xrun_of_wait h
  obtain ⟨h1, h2⟩ := xrun_exit k σ hk
  obtain ⟨h3, h4⟩ := xrun_exit_inv SL k σ σ1 hk
  exact ⟨h1, h2, h3, h4⟩

/-- The runs from the states a side can be in end. -/
theorem tot_of_valid {M : TM m n} (SL : Side M.reflect) {a : Nat} (hv : Valid SL a) :
    Tot M SL.ans a := fun σ e => ⟨_, outF_spec SL (by rw [e]; exact hv)⟩

/-! ## Two levels that behave alike -/

section Alike

variable {M : TM m n} (SL : Side M.reflect) (q : Fin m) (t : Tape n) {C : Cert m n}

/-- A run that halts at time `T` ends every level from `T` on by halting: it
    has no time to reach the exit. -/
theorem out_halt_of_halts {T d : Nat} (hT : halting M (iter M T (PConf.ofTape q 0 t)))
    (hd : T ≤ d) : Out M SL.ans (init q t d) .halt := by
  obtain ⟨o, ho⟩ : ∃ o, Out M SL.ans (init q t d) o := ⟨_, outF_spec SL (valid_zero SL)⟩
  cases o with
  | halt => exact ho
  | loop => exact absurd hT (never_of_out_loop SL q t ho T)
  | wait σ1 =>
    exfalso
    obtain ⟨k, hk⟩ := xrun_of_wait ho
    have hs := xrel_run SL _ k _ _ (xrel_init SL q t d)
    rw [hk] at hs
    obtain ⟨j, hno, hp⟩ := hs
    have hw : σ1.t.left.length + 1 =
        t.left.length + 1 + (t.right ++ List.replicate d (blank n)).length :=
      (xrun_exit_inv SL k _ _ hk).1
    rw [List.length_append, List.length_replicate] at hw
    have hpos := pos_le M (PConf.ofTape q 0 t) (j + 1)
    have h0 : (PConf.ofTape q 0 t).p = 0 := rfl
    rw [h0] at hpos
    exact hno T (by omega) hT

theorem sim_levels {j : Nat} (hC : Closed M C)
    (hblank : blank n :: List.replicate j (blank n) ∈ C.held)
    {R : XState m n → XState m n → Prop} (hB : Bisim M SL.ans C R) {i i' : Nat}
    (hS : Sim M SL.ans R (lev j q t i) (lev j q t i')) :
    ∀ k, ∃ R', Bisim M SL.ans C R' ∧ Sim M SL.ans R' (lev j q t (i + k)) (lev j q t (i' + k))
  | 0 => ⟨R, hB, hS⟩
  | k + 1 => by
    obtain ⟨R', hB', hS'⟩ := sim_levels hC hblank hB hS k
    refine ⟨Plus C R', cong hC hB', ?_⟩
    have h := cong_start hC hB' hS' (tot_of_valid SL (valid_zero SL)) hblank
    show Sim M SL.ans (Plus C R') (lev j q t (i + k + 1)) (lev j q t (i' + k + 1))
    rw [lev_succ, lev_succ]
    exact h

/-- Lemma B. If two levels behave alike and the nearer one ends at its exit,
    the machine never halts: every level a multiple of the difference further
    on ends at its exit too, and a run that halts leaves the late levels no
    time for that. -/
theorem never_of_sim {j : Nat} (hC : Closed M C)
    (hblank : blank n :: List.replicate j (blank n) ∈ C.held)
    {R : XState m n → XState m n → Prop} (hB : Bisim M SL.ans C R) {i i' : Nat} (hij : i < i')
    (hS : Sim M SL.ans R (lev j q t i) (lev j q t i'))
    (hw : ∃ σ, Out M SL.ans (lev j q t i) (.wait σ)) :
    ∀ T, ¬ halting M (iter M T (PConf.ofTape q 0 t)) := by
  intro T hT
  have key : ∀ k, ∃ σ, Out M SL.ans (lev j q t (i + k * (i' - i))) (.wait σ) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero]
      exact hw
    | succ k ih =>
      obtain ⟨σ, hσ⟩ := ih
      obtain ⟨R', _, hS'⟩ := sim_levels SL q t hC hblank hB hS (k * (i' - i))
      obtain ⟨o', ho', hrel⟩ := hS' _ hσ
      have e : i + (k + 1) * (i' - i) = i' + k * (i' - i) := by
        rw [Nat.succ_mul]
        omega
      rw [e]
      cases o' with
      | wait σ' => exact ⟨σ', ho'⟩
      | halt => exact False.elim hrel
      | loop => exact False.elim hrel
  obtain ⟨σ, hσ⟩ := key T
  have hle : T ≤ (i + T * (i' - i)) * (j + 1) := by
    have h1 := Nat.le_mul_of_pos_right T (show 0 < i' - i by omega)
    have h2 := Nat.le_mul_of_pos_right (i + T * (i' - i)) (show 0 < j + 1 by omega)
    omega
  exact nomatch out_fun (out_halt_of_halts SL q t hT hle) hσ

end Alike

/-! ## Chains of ways, and how many there are

The exit of a level is left through its last cell by a way of the request
that cell is dealing with, which entered it by a way of the request the cell
before is dealing with, and so on: a *chain* of ways from an entry state.
`ch d q` lists the chains of length `d` that end in state `q`, and `V d` is
the vector of their numbers. `V` is a linear recurrence, so if it repeats
once it repeats for ever, and the numbers are bounded. -/

section Count

omit [NeZero n]

/-- `ws` is the blocks left by a chain of ways from the request `q0`, the
    last first, and `q` is the state the last way goes out in. -/
def Chain (C : Cert m n) (q0 : Fin m) : List (List (Fin n)) → Fin m → Prop
  | [], q => q = q0
  | w :: ws, q => ∃ q1, Chain C q0 ws q1 ∧ (w, q) ∈ C.waysAt q1

/-- The chains of length `d` that end in `q`, with repeats. -/
def ch (M : TM m n) (C : Cert m n) : Nat → Fin m → List (List (List (Fin n)))
  | 0, q => if entryB M q = true then [[]] else []
  | d + 1, q => (List.finRange m).flatMap fun q1 =>
      ((C.waysAt q1).filter fun e => decide (e.2 = q)).flatMap fun e =>
        (ch M C d q1).map (e.1 :: ·)

theorem mem_ch {M : TM m n} {C : Cert m n} {q0 : Fin m} (h0 : entryB M q0 = true) :
    ∀ (ws : List (List (Fin n))) (q : Fin m), Chain C q0 ws q → ws ∈ ch M C ws.length q
  | [], q, h => by
    have e : q = q0 := h
    show [] ∈ (if entryB M q = true then [[]] else [])
    rw [e, if_pos h0]
    exact List.mem_cons_self
  | w :: ws, q, h => by
    obtain ⟨q1, hch, hw⟩ := h
    show (w :: ws) ∈ (List.finRange m).flatMap fun q1 =>
      ((C.waysAt q1).filter fun e => decide (e.2 = q)).flatMap fun e =>
        (ch M C ws.length q1).map (e.1 :: ·)
    exact List.mem_flatMap.2 ⟨q1, List.mem_finRange q1, List.mem_flatMap.2
      ⟨(w, q), List.mem_filter.2 ⟨hw, decide_eq_true rfl⟩,
        List.mem_map.2 ⟨ws, mem_ch h0 ws q1 hch, rfl⟩⟩⟩

/-- One step of the recurrence. -/
def stepV (C : Cert m n) (v : List Nat) : List Nat :=
  (List.finRange m).map fun q => ((List.finRange m).map fun q1 =>
    ((C.waysAt q1).filter fun e => decide (e.2 = q)).length * v.getD q1.val 0).sum

/-- The numbers of chains of length `d`, by the state they end in. -/
def V (M : TM m n) (C : Cert m n) : Nat → List Nat
  | 0 => (List.finRange m).map fun q => if entryB M q = true then 1 else 0
  | d + 1 => stepV C (V M C d)

theorem getD_map_finRange {k : Nat} (f : Fin k → Nat) (q : Fin k) :
    ((List.finRange k).map f).getD q.val 0 = f q := by
  have h : (List.finRange k)[q.val]? = some q := by
    rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact q.isLt),
      List.getElem_finRange]
    rfl
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]
  rfl

theorem sum_map_const {α : Type} (c : Nat) : ∀ l : List α, (l.map fun _ => c).sum = l.length * c
  | [] => by rw [List.map_nil, List.length_nil, Nat.zero_mul]; rfl
  | _ :: l => by
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, sum_map_const c l]
    omega

theorem V_eq (M : TM m n) (C : Cert m n) :
    ∀ d, V M C d = (List.finRange m).map fun q => (ch M C d q).length
  | 0 => by
    refine List.map_congr_left fun q _ => ?_
    show (if entryB M q = true then 1 else 0) =
      (if entryB M q = true then [[]] else ([] : List (List (List (Fin n))))).length
    by_cases h : entryB M q = true
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h]
      rfl
  | d + 1 => by
    show stepV C (V M C d) = _
    rw [V_eq M C d]
    refine List.map_congr_left fun q _ => ?_
    show ((List.finRange m).map fun q1 =>
        ((C.waysAt q1).filter fun e => decide (e.2 = q)).length *
          ((List.finRange m).map fun q => (ch M C d q).length).getD q1.val 0).sum =
      ((List.finRange m).flatMap fun q1 =>
        ((C.waysAt q1).filter fun e => decide (e.2 = q)).flatMap fun e =>
          (ch M C d q1).map (e.1 :: ·)).length
    rw [List.length_flatMap]
    congr 1
    refine List.map_congr_left fun q1 _ => ?_
    rw [getD_map_finRange, List.length_flatMap]
    have e : (fun e : List (Fin n) × Fin m => ((ch M C d q1).map (e.1 :: ·)).length) =
        fun _ => (ch M C d q1).length := funext fun e => by rw [List.length_map]
    rw [e, sum_map_const]

def lmax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (lmax xs)

theorem getD_le_lmax : ∀ (l : List Nat) (i : Nat), l.getD i 0 ≤ lmax l
  | [], i => by rw [List.getD_nil]; exact Nat.zero_le _
  | x :: xs, 0 => Nat.le_max_left x (lmax xs)
  | x :: xs, i + 1 => by
    rw [List.getD_cons_succ]
    exact Nat.le_trans (getD_le_lmax xs i) (Nat.le_max_right x (lmax xs))

/-- The largest number in the vectors before the `k`th. -/
def bmax (M : TM m n) (C : Cert m n) : Nat → Nat
  | 0 => 0
  | k + 1 => max (bmax M C k) (lmax (V M C k))

theorem le_bmax (M : TM m n) (C : Cert m n) :
    ∀ (k d : Nat), d < k → lmax (V M C d) ≤ bmax M C k
  | 0, d, h => absurd h (Nat.not_lt_zero d)
  | k + 1, d, h => by
    show _ ≤ max (bmax M C k) (lmax (V M C k))
    by_cases hd : d = k
    · rw [hd]
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (le_bmax M C k d (by omega)) (Nat.le_max_left _ _)

/-! The kernel evaluates lazily and may evaluate a value again at each use,
so a recurrence written plainly can cost it a time exponential in the number
of steps. `forceNat`, `forceList` and the like hand a value to what follows
only once it is worked out. Each is the plain application, as the lemmas
after them say. -/

def forceNat {α : Type} : Nat → (Nat → α) → α
  | 0, k => k 0
  | x + 1, k => k (x + 1)

def forceBool {α : Type} : Bool → (Bool → α) → α
  | true, k => k true
  | false, k => k false

def forceList {α β : Type} (fe : β → (β → α) → α) : List β → (List β → α) → α
  | [], k => k []
  | x :: xs, k => fe x fun x' => forceList fe xs fun xs' => k (x' :: xs')

theorem forceNat_eq {α : Type} : ∀ (x : Nat) (k : Nat → α), forceNat x k = k x
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem forceList_eq {α β : Type} {fe : β → (β → α) → α} (hfe : ∀ x k, fe x k = k x) :
    ∀ (l : List β) (k : List β → α), forceList fe l k = k l
  | [], _ => rfl
  | x :: xs, k => by
    show fe x (fun x' => forceList fe xs fun xs' => k (x' :: xs')) = k (x :: xs)
    rw [hfe, forceList_eq hfe xs]

/-- `k` steps of the recurrence from `v`. -/
def iterV (C : Cert m n) : Nat → List Nat → List Nat
  | 0, v => v
  | k + 1, v => forceList forceNat (stepV C v) (iterV C k)

theorem iterV_eq (M : TM m n) (C : Cert m n) :
    ∀ (k d : Nat), iterV C k (V M C d) = V M C (d + k)
  | 0, _ => rfl
  | k + 1, d => by
    show forceList forceNat (stepV C (V M C d)) (iterV C k) = V M C (d + (k + 1))
    rw [forceList_eq forceNat_eq]
    have h := iterV_eq M C k (d + 1)
    have e : d + 1 + k = d + (k + 1) := by omega
    rw [e] at h
    exact h

/-- The vectors repeat: the one at `a` is the one at `a + p`. -/
def boundB (M : TM m n) (C : Cert m n) (a p : Nat) : Bool :=
  decide (0 < p) &&
    forceList forceNat (iterV C a (V M C 0)) fun va => decide (va = iterV C p va)

theorem boundB_spec {M : TM m n} {C : Cert m n} {a p : Nat} (hb : boundB M C a p = true) :
    0 < p ∧ V M C a = V M C (a + p) := by
  unfold boundB at hb
  rw [Bool.and_eq_true, forceList_eq forceNat_eq, iterV_eq, iterV_eq, Nat.zero_add] at hb
  exact ⟨of_decide_eq_true hb.1, of_decide_eq_true hb.2⟩

theorem V_period {M : TM m n} {C : Cert m n} {a p : Nat} (h : V M C a = V M C (a + p)) :
    ∀ k, V M C (a + k) = V M C (a + p + k)
  | 0 => h
  | k + 1 => by
    show stepV C (V M C (a + k)) = stepV C (V M C (a + p + k))
    rw [V_period h k]

theorem V_small {M : TM m n} {C : Cert m n} {a p : Nat} (hp : 0 < p)
    (h : V M C a = V M C (a + p)) : ∀ d, ∃ d', d' < a + p ∧ V M C d = V M C d' := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    by_cases hd : d < a + p
    · exact ⟨d, hd, rfl⟩
    · obtain ⟨d', hd', e⟩ := ih (d - p) (by omega)
      refine ⟨d', hd', ?_⟩
      have hk := V_period h (d - p - a)
      have e1 : a + (d - p - a) = d - p := by omega
      have e2 : a + p + (d - p - a) = d := by omega
      rw [e1, e2] at hk
      rw [← hk]
      exact e

/-- Lemma C′. If the vectors repeat, no level has more chains to a state than
    the largest number seen before the repeat. -/
theorem ch_le {M : TM m n} {C : Cert m n} {a p : Nat} (hb : boundB M C a p = true) (d : Nat)
    (q : Fin m) : (ch M C d q).length ≤ bmax M C (a + p) := by
  obtain ⟨hp, hper⟩ := boundB_spec hb
  obtain ⟨d', hd', e⟩ := V_small hp hper d
  have h1 : (V M C d).getD q.val 0 = (ch M C d q).length := by
    rw [V_eq, getD_map_finRange]
  rw [← h1, e]
  exact Nat.le_trans (getD_le_lmax _ _) (le_bmax M C _ _ hd')

/-- A number for a function on the numbers below `L` with values below `b`. -/
def encT (b : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => encT b f L * b + f L

theorem encT_lt {b : Nat} {f : Nat → Nat} : ∀ L, (∀ x, x < L → f x < b) → encT b f L < b ^ L
  | 0, _ => Nat.lt_succ_self 0
  | L + 1, h => by
    show encT b f L * b + f L < b ^ (L + 1)
    rw [Nat.pow_succ]
    exact Typed.mul_add_lt (encT_lt L fun x hx => h x (by omega)) (h L (by omega))

theorem encT_inj {b : Nat} {f g : Nat → Nat} :
    ∀ L, (∀ x, x < L → f x < b) → (∀ x, x < L → g x < b) → encT b f L = encT b g L →
      ∀ x, x < L → f x = g x
  | 0, _, _, _, x, hx => absurd hx (Nat.not_lt_zero x)
  | L + 1, hf, hg, he, x, hx => by
    obtain ⟨e1, e2⟩ := Typed.mul_add_inj (hf L (by omega)) (hg L (by omega)) he
    by_cases hxL : x = L
    · rw [hxL]
      exact e2
    · exact encT_inj L (fun y hy => hf y (by omega)) (fun y hy => hg y (by omega)) e1 x
        (by omega)

end Count

/-! ## The exits of a level

`Cd h d` holds of the states the exit of level `d` can be in, when the cells
given are `h`: an exit of the cells given, and `d` blocks after it, each left
by a way of the request the one before is dealing with. It is kept by every
answer of `back`, by `cong` on the relation that holds of a state and
itself. -/

/-- The relation of a state of `S` to itself. -/
def Diag (S : XState m n → Prop) (σ σ' : XState m n) : Prop :=
  σ = σ' ∧ S σ

section Exits

omit [NeZero n] in
theorem sim_mono {M : TM m n} {ansL : Nat → Fin m → Ans m}
    {R R' : XState m n → XState m n → Prop} (hR : ∀ a b, R a b → R' a b)
    {σ σ' : XState m n} (h : Sim M ansL R σ σ') : Sim M ansL R' σ σ' := fun o ho => by
  obtain ⟨o', ho', hrel⟩ := h o ho
  exact ⟨o', ho', resRel_mono hR hrel⟩

omit [NeZero n] in
theorem resRel_diag {S : XState m n → Prop} :
    ∀ {o : XOut m n}, (∀ σ1, o = .wait σ1 → S σ1) → ResRel (Diag S) o o
  | .halt, _ => trivial
  | .loop, _ => trivial
  | .wait σ1, h => ⟨rfl, h σ1 rfl⟩

omit [NeZero n] in
theorem of_resRel_diag {S : XState m n → Prop} {σ1 : XState m n} :
    ∀ {o' : XOut m n}, ResRel (Diag S) (.wait σ1) o' → S σ1
  | .halt, h => False.elim h
  | .loop, h => False.elim h
  | .wait _, h => h.2

variable {M : TM m n} (SL : Side M.reflect) {C : Cert m n}

/-- The states the exit of level `d` can be in. -/
def Cd (M : TM m n) (SL : Side M.reflect) (C : Cert m n) (h : Nat) : Nat → XState m n → Prop
  | 0 => fun τ =>
    τ.t.right = [] ∧ Valid SL τ.a ∧ τ.t.left.length + 1 = h ∧ entryB M τ.q = true
  | d + 1 => fun τ => Plus C (Diag (Cd M SL C h d)) τ τ

theorem cd_right {h : Nat} : ∀ {d : Nat} {τ : XState m n}, Cd M SL C h d τ → τ.t.right = []
  | 0, _, hc => hc.1
  | _ + 1, _, ⟨_, _, _, _, _, _, e, _, _⟩ => by
    rw [e]
    rfl

theorem cd_valid {h : Nat} : ∀ {d : Nat} {τ : XState m n}, Cd M SL C h d τ → Valid SL τ.a
  | 0, _, hc => hc.2.1
  | _ + 1, _, ⟨_, _, _, _, _, hR, e, _, _⟩ => by
    have hv := cd_valid hR.2
    rw [e]
    exact hv

theorem cd_bisim_zero (h : Nat) : Bisim M SL.ans C (Diag (Cd M SL C h 0)) := by
  rintro σ σ' ⟨rfl, hc⟩
  obtain ⟨hr, hv, hl, _⟩ : σ.t.right = [] ∧ Valid SL σ.a ∧ σ.t.left.length + 1 = h ∧
    entryB M σ.q = true := hc
  refine ⟨rfl, hr, hr, tot_of_valid SL hv, tot_of_valid SL hv,
    fun r _ o ho => ⟨o, ho, resRel_diag fun σ1 e => ?_⟩⟩
  rw [e] at ho
  obtain ⟨h1, h2, h3, h4⟩ := exit_props SL ho
  refine ⟨h1, h4 hv, ?_, h2⟩
  have h3' : σ1.t.left.length + 1 = σ.t.left.length + 1 + σ.t.right.length := h3
  rw [hr, List.length_nil] at h3'
  omega

theorem cd_plus {h d : Nat} (τ τ' : XState m n) :
    Plus C (Diag (Cd M SL C h d)) τ τ' ↔ Diag (Cd M SL C h (d + 1)) τ τ' := by
  constructor
  · rintro ⟨σ, σ', w, bl, q', ⟨rfl, hc⟩, rfl, rfl, hway⟩
    exact ⟨rfl, σ, σ, w, bl, q', ⟨rfl, hc⟩, rfl, rfl, hway⟩
  · rintro ⟨rfl, hc⟩
    exact hc

theorem cd_bisim (hC : Closed M C) {h : Nat} : ∀ d, Bisim M SL.ans C (Diag (Cd M SL C h d))
  | 0 => cd_bisim_zero SL h
  | d + 1 => bisim_congr (cong hC (cd_bisim hC (h := h) d)) (fun a b => (cd_plus SL a b).2)
      (fun a b => (cd_plus SL a b).1)

theorem cd_init {j : Nat} (hC : Closed M C)
    (hblank : blank n :: List.replicate j (blank n) ∈ C.held) (q : Fin m) (t : Tape n) :
    ∀ d, Sim M SL.ans (Diag (Cd M SL C (tw t) d)) (lev j q t d) (lev j q t d)
  | 0 => fun o ho => ⟨o, ho, resRel_diag fun σ1 e => by
      rw [e] at ho
      obtain ⟨h1, h2, h3, h4⟩ := exit_props SL ho
      refine ⟨h1, h4 (valid_zero SL), ?_, h2⟩
      have h3' : σ1.t.left.length + 1 =
          t.left.length + 1 + (t.right ++ List.replicate (0 * (j + 1)) (blank n)).length := h3
      rw [Nat.zero_mul, List.replicate_zero, List.append_nil] at h3'
      exact h3'⟩
  | d + 1 => by
    have h := cong_start hC (cd_bisim SL hC d) (cd_init hC hblank q t d)
      (tot_of_valid SL (valid_zero SL)) hblank
    rw [lev_succ]
    exact sim_mono (fun a b => (cd_plus SL a b).1) h

/-- The exit of level `d` is in a state of `Cd d`. -/
theorem cd_exit {j : Nat} (hC : Closed M C)
    (hblank : blank n :: List.replicate j (blank n) ∈ C.held) {q : Fin m}
    {t : Tape n} {d : Nat} {σ : XState m n} (h : Out M SL.ans (lev j q t d) (.wait σ)) :
    Cd M SL C (tw t) d σ := by
  obtain ⟨o', _, hrel⟩ := cd_init SL hC hblank q t d _ h
  exact of_resRel_diag hrel

/-- An answer of `back` takes a state of `Cd d` to one. -/
theorem cd_closed (hC : Closed M C) {h d : Nat} {σ σ1 : XState m n}
    {r : Fin m} (hc : Cd M SL C h d σ) (hr : C.backAt σ.q r = true)
    (ho : Out M SL.ans (resume σ r) (.wait σ1)) : Cd M SL C h d σ1 := by
  obtain ⟨_, _, _, _, _, hs⟩ := cd_bisim SL hC d σ σ ⟨rfl, hc⟩
  obtain ⟨o', _, hrel⟩ := hs r hr _ ho
  exact of_resRel_diag hrel

/-- A state of `Cd d` is `h` cells and, after them, the blocks of a chain of
    `d` ways from an entry state to its own. -/
theorem cd_chain {h : Nat} : ∀ (d : Nat) (τ : XState m n), Cd M SL C h d τ →
    ∃ q0 ws u, entryB M q0 = true ∧ Chain C q0 ws τ.q ∧ ws.length = d ∧ u.length = h ∧
      τ.t.head :: τ.t.left = ws.flatten ++ u
  | 0, τ, hc => by
    obtain ⟨_, _, hl, he⟩ : τ.t.right = [] ∧ Valid SL τ.a ∧ τ.t.left.length + 1 = h ∧
      entryB M τ.q = true := hc
    exact ⟨τ.q, [], τ.t.head :: τ.t.left, he, rfl, rfl, hl, rfl⟩
  | d + 1, τ, ⟨σ, _, w, bl, q', hR, e, _, hway⟩ => by
    obtain ⟨q0, ws, u, h1, h2, h3, h4, h5⟩ := cd_chain d σ hR.2
    refine ⟨q0, (w :: bl) :: ws, u, h1, ?_, ?_, h4, ?_⟩
    · rw [e]
      exact ⟨σ.q, h2, hway⟩
    · rw [List.length_cons, h3]
    · rw [e]
      show w :: (bl ++ σ.t.head :: σ.t.left) = ((w :: bl) :: ws).flatten ++ u
      rw [h5, List.flatten_cons, List.append_assoc]
      rfl

/-! ## Names for the states of `Cd d`

A state of `Cd d` is the cells given, the state of the left margin, a chain
of length `d`, and the state it ends in. Its cells, the last first, are the
blocks of the chain and then the cells given, so the place in `ch d q` of
the first chain with those blocks gives it a number below a bound that does
not depend on `d`. The number is computed, and `ofName` reads the state back
from it. -/

/-- The cells of a state, the last first. -/
def cells (τ : XState m n) : List (Fin n) :=
  τ.t.head :: τ.t.left

/-- The first `h` cells of a state, the last first. -/
def given (h : Nat) (τ : XState m n) : List (Fin n) :=
  (cells τ).drop ((cells τ).length - h)

/-- The cells of a state after the first `h`, the last first. -/
def added (h : Nat) (τ : XState m n) : List (Fin n) :=
  (cells τ).take ((cells τ).length - h)

/-- The place in `ch d` of the first chain whose blocks are the cells of `τ`
    after the first `h`. -/
def place (M : TM m n) (C : Cert m n) (h d : Nat) (τ : XState m n) : Nat :=
  (ch M C d τ.q).findIdx fun ws => decide (ws.flatten = added h τ)

/-- The name of a state of level `d`, with `h` cells given, `sL` states of
    the left margin and at most `B` chains to a state. -/
def nm (M : TM m n) (C : Cert m n) (sL B h d : Nat) (τ : XState m n) : Nat :=
  ((Typed.encList (given h τ) * sL + τ.a) * B + place M C h d τ) * m + τ.q.val

/-- The symbols of a tape, the last first, as a tape that ends at its last
    cell. -/
def tapeOf (L : List (Fin n)) : Tape n :=
  ⟨L.tail, L.headD (blank n), []⟩

/-- The `k` symbols with number `e` in base `n`, the inverse of `encList`. -/
def decList (n : Nat) [NeZero n] : Nat → Nat → List (Fin n)
  | 0, _ => []
  | k + 1, e => ⟨e % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩ :: decList n k (e / n)

/-- The state of level `d` named `y`, if a state of `Cd d` is. -/
def ofName (M : TM m n) (C : Cert m n) (sL B h d : Nat) (hm : 0 < m) (y : Nat) : XState m n :=
  ⟨⟨y % m, Nat.mod_lt _ hm⟩,
    tapeOf (((ch M C d ⟨y % m, Nat.mod_lt _ hm⟩).getD (y / m % B) []).flatten ++
      decList n h (y / m / B / sL)),
    y / m / B % sL⟩

theorem findIdx_getD {α : Type} (p : α → Bool) (x : α) :
    ∀ l : List α, l.findIdx p < l.length → p (l.getD (l.findIdx p) x) = true
  | [], h => absurd h (Nat.lt_irrefl 0)
  | y :: l, h => by
    rw [List.findIdx_cons] at h ⊢
    cases hy : p y with
    | true =>
      rw [cond_true, List.getD_cons_zero]
      exact hy
    | false =>
      rw [hy, cond_false, List.length_cons] at h
      rw [cond_false, List.getD_cons_succ]
      exact findIdx_getD p x l (Nat.lt_of_succ_lt_succ h)

theorem div_mod_of {x r B : Nat} (hr : r < B) : (x * B + r) / B = x ∧ (x * B + r) % B = r := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem decList_encList : ∀ {k : Nat} (l : List (Fin n)), l.length = k →
    decList n k (Typed.encList l) = l
  | _, [], rfl => rfl
  | _, x :: xs, rfl => by
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have e1 : (x.val + n * Typed.encList xs) % n = x.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]
    have e2 : (x.val + n * Typed.encList xs) / n = Typed.encList xs := by
      rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt x.isLt, Nat.zero_add]
    show (⟨(x.val + n * Typed.encList xs) % n, _⟩ : Fin n) ::
      decList n xs.length ((x.val + n * Typed.encList xs) / n) = x :: xs
    rw [e2, decList_encList xs rfl]
    exact congrArg (· :: xs) (Fin.ext e1)

/-- The cells of a state of `Cd d` after the first `h` are the blocks of a
    chain of `ch d`. -/
theorem cd_parts {h d : Nat} {τ : XState m n} (hc : Cd M SL C h d τ) :
    (given h τ).length = h ∧ ∃ ws, ws ∈ ch M C d τ.q ∧ ws.flatten = added h τ := by
  obtain ⟨q0, ws, u, h1, h2, h3, h4, h5⟩ := cd_chain SL d τ hc
  have hc' : cells τ = ws.flatten ++ u := h5
  have hk : (cells τ).length - h = ws.flatten.length := by
    rw [hc', List.length_append, h4]
    omega
  refine ⟨?_, ws, ?_, ?_⟩
  · show ((cells τ).drop ((cells τ).length - h)).length = h
    rw [hk, hc', List.drop_left, h4]
  · have hm := mem_ch h1 ws τ.q h2
    rw [h3] at hm
    exact hm
  · show ws.flatten = (cells τ).take ((cells τ).length - h)
    rw [hk, hc', List.take_left]

theorem place_lt {h d : Nat} {τ : XState m n} (hc : Cd M SL C h d τ) :
    place M C h d τ < (ch M C d τ.q).length := by
  obtain ⟨-, ws, hm, hw⟩ := cd_parts SL hc
  exact List.findIdx_lt_length_of_exists ⟨ws, hm, decide_eq_true hw⟩

theorem added_eq {h d : Nat} {τ : XState m n} (hc : Cd M SL C h d τ) :
    ((ch M C d τ.q).getD (place M C h d τ) []).flatten = added h τ :=
  of_decide_eq_true (findIdx_getD (fun ws : List (List (Fin n)) => decide (ws.flatten = added h τ))
    [] (ch M C d τ.q) (place_lt SL hc))

/-- The names are below a bound that does not depend on the level. -/
theorem nm_lt {B h d : Nat} (hB : ∀ d q, (ch M C d q).length ≤ B) {τ : XState m n}
    (hc : Cd M SL C h d τ) : nm M C SL.size B h d τ < n ^ h * SL.size * B * m := by
  have hu : Typed.encList (given h τ) < n ^ h := by
    have := Typed.encList_lt (given h τ)
    rw [(cd_parts SL hc).1] at this
    exact this
  exact Typed.mul_add_lt (Typed.mul_add_lt (Typed.mul_add_lt hu (valid_lt SL (cd_valid SL hc)))
    (Nat.lt_of_lt_of_le (place_lt SL hc) (hB d τ.q))) τ.q.isLt

omit [NeZero n] in
/-- The name tells the state of the machine. -/
theorem nm_q {sL B h d e : Nat} {τ τ' : XState m n}
    (he : nm M C sL B h d τ = nm M C sL B h e τ') : τ.q = τ'.q :=
  Fin.ext (Typed.mul_add_inj τ.q.isLt τ'.q.isLt he).2

/-- The name of a state of `Cd d` gives it back. -/
theorem ofName_nm {B h d : Nat} (hB : ∀ d q, (ch M C d q).length ≤ B) (hm : 0 < m)
    {τ : XState m n} (hc : Cd M SL C h d τ) :
    ofName M C SL.size B h d hm (nm M C SL.size B h d τ) = τ := by
  have hp := Nat.lt_of_lt_of_le (place_lt SL hc) (hB d τ.q)
  have ha := valid_lt SL (cd_valid SL hc)
  obtain ⟨d1, m1⟩ := div_mod_of (x := (Typed.encList (given h τ) * SL.size + τ.a) * B +
    place M C h d τ) τ.q.isLt
  obtain ⟨d2, m2⟩ := div_mod_of (x := Typed.encList (given h τ) * SL.size + τ.a) hp
  obtain ⟨d3, m3⟩ := div_mod_of (x := Typed.encList (given h τ)) ha
  have hq : (⟨nm M C SL.size B h d τ % m, Nat.mod_lt _ hm⟩ : Fin m) = τ.q := Fin.ext m1
  have e1 : nm M C SL.size B h d τ / m =
      (Typed.encList (given h τ) * SL.size + τ.a) * B + place M C h d τ := d1
  refine XState.ext' hq ?_ ?_
  · show tapeOf (((ch M C d ⟨nm M C SL.size B h d τ % m, Nat.mod_lt _ hm⟩).getD
      (nm M C SL.size B h d τ / m % B) []).flatten ++
      decList n h (nm M C SL.size B h d τ / m / B / SL.size)) = τ.t
    rw [hq, e1, m2, d2, d3, added_eq SL hc, decList_encList _ (cd_parts SL hc).1]
    show tapeOf ((cells τ).take ((cells τ).length - h) ++
      (cells τ).drop ((cells τ).length - h)) = τ.t
    rw [List.take_append_drop]
    exact tape_ext rfl rfl (cd_right SL hc).symm
  · show nm M C SL.size B h d τ / m / B % SL.size = τ.a
    rw [e1, d2, m3]

end Exits

/-! ## Deep enough, two levels behave alike

Give each level the table of what its named states do under each answer, and
the end of the level. There are finitely many such tables, so two levels have
the same one, and the states of the two with the same name behave alike. The
table is computed: it reads each name back to its state and follows the run
with `outF`. -/

section Deep

variable {M : TM m n} (SL : Side M.reflect) {C : Cert m n}

/-- A number for the end of a run from a state of a level, by the names of
    the level. -/
def ocode (nu : XState m n → Nat) : XOut m n → Nat
  | .halt => 1
  | .loop => 2
  | .wait σ => 3 + nu σ

/-- `v` if it is below `b`, else `0`. -/
def clip (b v : Nat) : Nat :=
  if v < b then v else 0

/-- The table of level `d`, with names below `K`: at `x * m + r` the end of
    the run from the state named `x` under the answer `r`, and at `K * m` the
    end of the level. -/
def tab (M : TM m n) (SL : Side M.reflect) (C : Cert m n) (B j : Nat) (q : Fin m) (t : Tape n)
    (K d x : Nat) : Nat :=
  clip (K + 3) (ocode (nm M C SL.size B (tw t) d) (outF M SL.ans SL.size
    (if x = K * m then lev j q t d
    else resume (ofName M C SL.size B (tw t) d q.pos (x / m)) ⟨x % m, Nat.mod_lt _ q.pos⟩)))

theorem clip_of_lt {b v : Nat} (h : v < b) : clip b v = v :=
  if_pos h

theorem tab_lt {B j : Nat} {q : Fin m} {t : Tape n} {K d x : Nat} :
    tab M SL C B j q t K d x < K + 3 := by
  unfold tab clip
  by_cases h : ocode (nm M C SL.size B (tw t) d) (outF M SL.ans SL.size
    (if x = K * m then lev j q t d
    else resume (ofName M C SL.size B (tw t) d q.pos (x / m)) ⟨x % m, Nat.mod_lt _ q.pos⟩)) < K + 3
  · rw [if_pos h]
    exact h
  · rw [if_neg h]
    omega

/-- The end of a run from a state of `Cd d` under an answer of `back` has a
    number below the bound. -/
theorem ocode_lt (hC : Closed M C) {B h d : Nat} (hB : ∀ d q, (ch M C d q).length ≤ B)
    {τ : XState m n} {r : Fin m} {o : XOut m n} (hc : Cd M SL C h d τ)
    (hr : C.backAt τ.q r = true) (ho : Out M SL.ans (resume τ r) o) :
    ocode (nm M C SL.size B h d) o < n ^ h * SL.size * B * m + 3 := by
  cases o with
  | halt => show 1 < _; omega
  | loop => show 2 < _; omega
  | wait σ1 =>
    have := nm_lt SL hB (cd_closed SL hC hc hr ho)
    show 3 + _ < _
    omega

/-- The table holds how the runs from the states of the level end. -/
theorem tab_spec (hC : Closed M C) {B : Nat} (hB : ∀ d q, (ch M C d q).length ≤ B) (j : Nat)
    (q : Fin m) (t : Tape n) {d : Nat} {τ : XState m n} {r : Fin m} {o : XOut m n}
    (hc : Cd M SL C (tw t) d τ) (hr : C.backAt τ.q r = true)
    (ho : Out M SL.ans (resume τ r) o) :
    tab M SL C B j q t (n ^ tw t * SL.size * B * m) d (nm M C SL.size B (tw t) d τ * m + r.val) =
      ocode (nm M C SL.size B (tw t) d) o := by
  have hK := Typed.mul_add_lt (nm_lt SL hB hc) r.isLt
  have hne : nm M C SL.size B (tw t) d τ * m + r.val ≠ n ^ tw t * SL.size * B * m * m := by
    omega
  obtain ⟨d1, m1⟩ := div_mod_of (x := nm M C SL.size B (tw t) d τ) r.isLt
  have hr' : (⟨(nm M C SL.size B (tw t) d τ * m + r.val) % m, Nat.mod_lt _ q.pos⟩ : Fin m) = r :=
    Fin.ext m1
  unfold tab
  rw [if_neg hne, hr', d1, ofName_nm SL hB q.pos hc,
    out_fun (outF_spec SL (σ := resume τ r) (cd_valid SL hc : Valid SL τ.a)) ho]
  exact clip_of_lt (ocode_lt SL hC hB hc hr ho)

/-- The table holds the end of the level. -/
theorem tab_exit {j : Nat} (hC : Closed M C)
    (hblank : blank n :: List.replicate j (blank n) ∈ C.held) {B : Nat}
    (hB : ∀ d q, (ch M C d q).length ≤ B) (q : Fin m) (t : Tape n) {d : Nat} {σ : XState m n}
    (h : Out M SL.ans (lev j q t d) (.wait σ)) :
    tab M SL C B j q t (n ^ tw t * SL.size * B * m) d (n ^ tw t * SL.size * B * m * m) =
      3 + nm M C SL.size B (tw t) d σ := by
  have hK := nm_lt SL hB (cd_exit SL hC hblank h)
  unfold tab
  rw [if_pos rfl, out_fun (outF_spec SL (σ := lev j q t d) (valid_zero SL)) h]
  exact clip_of_lt (v := 3 + nm M C SL.size B (tw t) d σ) (by omega)

/-- If every level up to the number of tables ends at its exit, the machine
    never halts. -/
theorem deep_halt {j : Nat} (hC : Closed M C)
    (hblank : blank n :: List.replicate j (blank n) ∈ C.held) {B : Nat}
    (hB : ∀ d q, (ch M C d q).length ≤ B) (q : Fin m) (t : Tape n)
    (hall : ∀ d, d ≤ (n ^ tw t * SL.size * B * m + 3) ^ (n ^ tw t * SL.size * B * m * m + 1) →
      ∃ σ, Out M SL.ans (lev j q t d) (.wait σ)) :
    ∀ T, ¬ halting M (iter M T (PConf.ofTape q 0 t)) := by
  obtain ⟨i, i', hij, hj, he⟩ := exists_repeat_nat _
    (fun d => encT (n ^ tw t * SL.size * B * m + 3)
      (tab M SL C B j q t (n ^ tw t * SL.size * B * m) d) (n ^ tw t * SL.size * B * m * m + 1))
    (fun d _ => encT_lt _ fun x _ => tab_lt SL)
  have hsame : ∀ x, x < n ^ tw t * SL.size * B * m * m + 1 →
      tab M SL C B j q t (n ^ tw t * SL.size * B * m) i x =
        tab M SL C B j q t (n ^ tw t * SL.size * B * m) i' x :=
    encT_inj _ (fun x _ => tab_lt SL) (fun x _ => tab_lt SL) he
  obtain ⟨σi, hσi⟩ := hall i (by omega)
  obtain ⟨σj, hσj⟩ := hall i' hj
  have hci := cd_exit SL hC hblank hσi
  have hcj := cd_exit SL hC hblank hσj
  have hBis : Bisim M SL.ans C (fun σ σ' => Cd M SL C (tw t) i σ ∧ Cd M SL C (tw t) i' σ' ∧
      nm M C SL.size B (tw t) i σ = nm M C SL.size B (tw t) i' σ') := by
    rintro σ σ' ⟨h1, h2, hn⟩
    have hq : σ.q = σ'.q := nm_q hn
    refine ⟨hq, cd_right SL h1, cd_right SL h2, tot_of_valid SL (cd_valid SL h1),
      tot_of_valid SL (cd_valid SL h2), fun r hr o ho => ?_⟩
    have hr' : C.backAt σ'.q r = true := by rw [← hq]; exact hr
    obtain ⟨o', ho'⟩ : ∃ o', Out M SL.ans (resume σ' r) o' :=
      ⟨_, outF_spec SL (σ := resume σ' r) (cd_valid SL h2 : Valid SL σ'.a)⟩
    refine ⟨o', ho', ?_⟩
    have c1 := tab_spec SL hC hB j q t h1 hr ho
    have c2 := tab_spec SL hC hB j q t h2 hr' ho'
    have hlt' : nm M C SL.size B (tw t) i σ * m + r.val < n ^ tw t * SL.size * B * m * m + 1 :=
      Nat.lt_succ_of_lt (Typed.mul_add_lt (nm_lt SL hB h1) r.isLt)
    have hs := hsame _ hlt'
    rw [c1, hn, c2] at hs
    cases o with
    | halt =>
      cases o' with
      | halt => trivial
      | loop => exact absurd hs (by show ¬ (1 = 2); omega)
      | wait _ => exact absurd hs (by show ¬ (1 = 3 + _); omega)
    | loop =>
      cases o' with
      | loop => trivial
      | halt => exact absurd hs (by show ¬ (2 = 1); omega)
      | wait _ => exact absurd hs (by show ¬ (2 = 3 + _); omega)
    | wait σ1 =>
      cases o' with
      | halt => exact absurd hs (by show ¬ (3 + _ = 1); omega)
      | loop => exact absurd hs (by show ¬ (3 + _ = 2); omega)
      | wait σ1' =>
        have hs' : 3 + nm M C SL.size B (tw t) i σ1 = 3 + nm M C SL.size B (tw t) i' σ1' := hs
        exact ⟨cd_closed SL hC h1 hr ho, cd_closed SL hC h2 hr' ho', by omega⟩
  have hn : nm M C SL.size B (tw t) i σi = nm M C SL.size B (tw t) i' σj := by
    have hs := hsame _ (Nat.lt_succ_self _)
    rw [tab_exit SL hC hblank hB q t hσi, tab_exit SL hC hblank hB q t hσj] at hs
    omega
  refine never_of_sim SL q t hC hblank hBis hij (fun o ho => ?_) ⟨σi, hσi⟩
  rw [out_fun ho hσi]
  exact ⟨.wait σj, hσj, hci, hcj, hn⟩

end Deep

/-! ## The decider

Go up the levels. A level that halts or never ends settles the question. A
level that ends at its exit is compared with the exits of the levels before:
`check` looks for a list of pairs of states, with the two exits among them,
that is closed under the answers of `back`, and if it finds one the two
levels behave alike and the machine never halts. Past the number of tables
the machine never halts either. That number is a tower in the number of
cells given, so `dec` does not count down from it: it goes on while the
level has fewer binary digits than a power of two above it. -/

section Decide

/-- Two ends alike, with exits that are a pair of the list. -/
def alikeB (ps : List (XState m n × XState m n)) : XOut m n → XOut m n → Bool
  | .halt, .halt => true
  | .loop, .loop => true
  | .wait a, .wait b => ps.any fun p => decide (p = (a, b))
  | _, _ => false

/-- The pairs of the list leave in the same state and end alike under every
    answer of `back`, at a pair of the list. -/
def bisimB (M : TM m n) (ansL : Nat → Fin m → Ans m) (sL : Nat) (C : Cert m n)
    (ps : List (XState m n × XState m n)) : Bool :=
  ps.all fun p =>
    decide (p.1.q = p.2.q) && decide (p.1.t.right = []) && decide (p.2.t.right = []) &&
      (List.finRange m).all fun r =>
        !C.backAt p.1.q r ||
          alikeB ps (outF M ansL sL (resume p.1 r)) (outF M ansL sL (resume p.2 r))

omit [NeZero n] in
theorem mem_of_any {α : Type} [DecidableEq α] {l : List α} {x : α}
    (h : (l.any fun p => decide (p = x)) = true) : x ∈ l := by
  obtain ⟨p, hp, e⟩ := List.any_eq_true.1 h
  rw [← of_decide_eq_true e]
  exact hp

omit [NeZero n] in
theorem all_finRange {k : Nat} {p : Fin k → Bool} (h : (List.finRange k).all p = true)
    (x : Fin k) : p x = true :=
  List.all_eq_true.1 h x (List.mem_finRange x)

omit [NeZero n] in
theorem resRel_of_alikeB {ps : List (XState m n × XState m n)} {P P' : XState m n → Prop} :
    ∀ {o o' : XOut m n}, alikeB ps o o' = true → (∀ a, o = .wait a → P a) →
      (∀ b, o' = .wait b → P' b) → ResRel (fun σ σ' => (σ, σ') ∈ ps ∧ P σ ∧ P' σ') o o'
  | .halt, .halt, _, _, _ => trivial
  | .loop, .loop, _, _, _ => trivial
  | .wait a, .wait b, h, ha, hb => ⟨mem_of_any h, ha a rfl, hb b rfl⟩
  | .halt, .loop, h, _, _ => absurd h Bool.false_ne_true
  | .halt, .wait _, h, _, _ => absurd h Bool.false_ne_true
  | .loop, .halt, h, _, _ => absurd h Bool.false_ne_true
  | .loop, .wait _, h, _, _ => absurd h Bool.false_ne_true
  | .wait _, .halt, h, _, _ => absurd h Bool.false_ne_true
  | .wait _, .loop, h, _, _ => absurd h Bool.false_ne_true

theorem bisim_of_bisimB {M : TM m n} (SL : Side M.reflect) {C : Cert m n}
    {ps : List (XState m n × XState m n)} (h : bisimB M SL.ans SL.size C ps = true) :
    Bisim M SL.ans C (fun σ σ' => (σ, σ') ∈ ps ∧ Valid SL σ.a ∧ Valid SL σ'.a) := by
  rintro σ σ' ⟨hmem, hv, hv'⟩
  unfold bisimB at h
  have hp : (decide (σ.q = σ'.q) && decide (σ.t.right = []) && decide (σ'.t.right = []) &&
      (List.finRange m).all fun r =>
        !C.backAt σ.q r ||
          alikeB ps (outF M SL.ans SL.size (resume σ r)) (outF M SL.ans SL.size (resume σ' r)))
      = true := List.all_eq_true.1 h (σ, σ') hmem
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨hq, hr⟩, hr'⟩, hall⟩ := hp
  refine ⟨of_decide_eq_true hq, of_decide_eq_true hr, of_decide_eq_true hr',
    tot_of_valid SL hv, tot_of_valid SL hv', fun r hback o ho => ?_⟩
  have ha := all_finRange hall r
  rw [hback] at ha
  have ha' : alikeB ps (outF M SL.ans SL.size (resume σ r))
      (outF M SL.ans SL.size (resume σ' r)) = true := ha
  have h1 : Out M SL.ans (resume σ r) (outF M SL.ans SL.size (resume σ r)) := outF_spec SL hv
  have h2 : Out M SL.ans (resume σ' r) (outF M SL.ans SL.size (resume σ' r)) :=
    outF_spec SL hv'
  rw [out_fun ho h1]
  refine ⟨_, h2, resRel_of_alikeB ha' (fun a e => ?_) (fun b e => ?_)⟩
  · rw [e] at h1
    exact (exit_props SL h1).2.2.2 hv
  · rw [e] at h2
    exact (exit_props SL h2).2.2.2 hv'

/-- A search for a closed list of pairs from the pairs of `todo`. Nothing is
    proved of it: `bisimB` checks what it finds. -/
def grow (M : TM m n) (ansL : Nat → Fin m → Ans m) (sL : Nat) (C : Cert m n) :
    Nat → List (XState m n × XState m n) → List (XState m n × XState m n) →
      List (XState m n × XState m n)
  | 0, _, ps => ps
  | _ + 1, [], ps => ps
  | f + 1, p :: rest, ps =>
    if ps.any (fun p' => decide (p' = p)) then grow M ansL sL C f rest ps
    else
      grow M ansL sL C f
        (((List.finRange m).filterMap fun r =>
          if C.backAt p.1.q r then
            match outF M ansL sL (resume p.1 r), outF M ansL sL (resume p.2 r) with
            | .wait a, .wait b => some (a, b)
            | _, _ => none
          else none) ++ rest) (p :: ps)

/-- The exits `σi` and `σ` behave alike, by a list of pairs found within `G`
    steps. -/
def check (M : TM m n) (ansL : Nat → Fin m → Ans m) (sL : Nat) (C : Cert m n) (G : Nat)
    (σi σ : XState m n) : Bool :=
  let ps := grow M ansL sL C G [(σi, σ)] []
  (ps.any fun p => decide (p = (σi, σ))) && bisimB M ansL sL C ps

/-- Go up the levels from `d`, with the exits of the levels before in `hist`,
    for as long as `d` is below `2 ^ E`. The bound is not worked out: `d` is
    compared with it by the number of its binary digits. -/
def dec (M : TM m n) (ansL : Nat → Fin m → Ans m) (sL : Nat) (C : Cert m n) (G j : Nat)
    (q : Fin m) (t : Tape n) (E d : Nat) (hist : List (XState m n)) : Bool :=
  if _ : d.log2 < E then
    match outF M ansL sL (lev j q t d) with
    | .halt => true
    | .loop => false
    | .wait σ =>
      if hist.any (fun σi => check M ansL sL C G σi σ) = true then false
      else dec M ansL sL C G j q t E (d + 1) (σ :: hist)
  else false
termination_by 2 ^ E - d
decreasing_by
  have hd : d < 2 ^ E := by
    by_cases h0 : d = 0
    · rw [h0]
      exact Nat.two_pow_pos E
    · exact (Nat.log2_lt h0).1 (by assumption)
  omega

/-- The decider: the levels up to a power of two above the number of
    tables. -/
def cdecide (j : Nat) (ansL : Nat → Fin m → Ans m) (sL : Nat) (C : Cert m n) (B G : Nat)
    (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  dec M ansL sL C G j q t
    (((n ^ tw t * sL * B * m + 3).log2 + 1) * (n ^ tw t * sL * B * m * m + 1)) 0 []

omit [NeZero n] in
theorem pow_lt_two_pow (a e : Nat) : a ^ (e + 1) < 2 ^ ((a.log2 + 1) * (e + 1)) := by
  rw [Nat.pow_mul]
  exact Nat.pow_lt_pow_left Nat.lt_log2_self (Nat.succ_ne_zero e)

theorem dec_spec {M : TM m n} (SL : Side M.reflect) {C : Cert m n} {j : Nat} (hC : Closed M C)
    (hblank : blank n :: List.replicate j (blank n) ∈ C.held) {B : Nat}
    (hB : ∀ d q, (ch M C d q).length ≤ B) (G : Nat) (q : Fin m) (t : Tape n) {E : Nat}
    (hE : (n ^ tw t * SL.size * B * m + 3) ^ (n ^ tw t * SL.size * B * m * m + 1) < 2 ^ E)
    (hE0 : 0 < E) :
    ∀ (k d : Nat) (hist : List (XState m n)), 2 ^ E - d ≤ k →
      (∀ d', d' < d → ∃ σ, Out M SL.ans (lev j q t d') (.wait σ)) →
      (∀ σi, σi ∈ hist → ∃ i, i < d ∧ Out M SL.ans (lev j q t i) (.wait σi)) →
      (dec M SL.ans SL.size C G j q t E d hist = true ↔
        ∃ T, halting M (iter M T (PConf.ofTape q 0 t)))
  | k, d, hist, hk, hlev, hhist => by
    by_cases hg : d.log2 < E
    · have hd : d < 2 ^ E := by
        by_cases h0 : d = 0
        · rw [h0]
          exact Nat.two_pow_pos E
        · exact (Nat.log2_lt h0).1 hg
      cases k with
      | zero => exfalso; omega
      | succ k =>
        have ho : Out M SL.ans (lev j q t d) (outF M SL.ans SL.size (lev j q t d)) :=
          outF_spec SL (valid_zero SL)
        rw [dec, dif_pos hg]
        cases hout : outF M SL.ans SL.size (lev j q t d) with
        | halt =>
          rw [hout] at ho
          exact ⟨fun _ => halts_of_out_halt SL q t ho, fun _ => rfl⟩
        | loop =>
          rw [hout] at ho
          constructor
          · intro h
            exact absurd h Bool.false_ne_true
          · rintro ⟨T, hT⟩
            exact absurd hT (never_of_out_loop SL q t ho T)
        | wait σ =>
          rw [hout] at ho
          show (if hist.any (fun σi => check M SL.ans SL.size C G σi σ) = true then false
            else dec M SL.ans SL.size C G j q t E (d + 1) (σ :: hist)) = true ↔ _
          by_cases hany : hist.any (fun σi => check M SL.ans SL.size C G σi σ) = true
          · rw [if_pos hany]
            obtain ⟨σi, hmem, hchk⟩ := List.any_eq_true.1 hany
            obtain ⟨i, hi, hσi⟩ := hhist σi hmem
            have hchk' : ((grow M SL.ans SL.size C G [(σi, σ)] []).any
                  (fun p => decide (p = (σi, σ))) &&
                bisimB M SL.ans SL.size C (grow M SL.ans SL.size C G [(σi, σ)] [])) = true := hchk
            rw [Bool.and_eq_true] at hchk'
            have hno := never_of_sim SL q t hC hblank (bisim_of_bisimB SL hchk'.2) hi
              (fun o ho' => by
                rw [out_fun ho' hσi]
                exact ⟨.wait σ, ho, mem_of_any hchk'.1,
                  (exit_props SL hσi).2.2.2 (valid_zero SL),
                  (exit_props SL ho).2.2.2 (valid_zero SL)⟩) ⟨σi, hσi⟩
            constructor
            · intro h
              exact absurd h Bool.false_ne_true
            · rintro ⟨T, hT⟩
              exact absurd hT (hno T)
          · rw [if_neg hany]
            exact dec_spec SL hC hblank hB G q t hE hE0 k (d + 1) (σ :: hist) (by omega)
              (fun d' hd' => by
                by_cases hd : d' = d
                · rw [hd]
                  exact ⟨σ, ho⟩
                · exact hlev d' (by omega))
              (fun σi hmem => by
                rcases List.mem_cons.1 hmem with h | h
                · rw [h]
                  exact ⟨d, Nat.lt_succ_self d, ho⟩
                · obtain ⟨i, hi, hσi⟩ := hhist σi h
                  exact ⟨i, by omega, hσi⟩)
    · rw [dec, dif_neg hg]
      have hge : 2 ^ E ≤ d := by
        refine Nat.le_of_not_lt fun hlt => hg ?_
        by_cases h0 : d = 0
        · rw [h0, Nat.log2_zero]
          exact hE0
        · exact (Nat.log2_lt h0).2 hlt
      have hno := deep_halt SL hC hblank hB q t fun d' hd' => hlev d' (by omega)
      constructor
      · intro h
        exact absurd h Bool.false_ne_true
      · rintro ⟨T, hT⟩
        exact absurd hT (hno T)

/-- A machine whose left margin is a side, with closed tables for the blocks
    of its right margin and boundedly many chains of ways, is decided by
    going up the levels. -/
theorem decided_of_side {M : TM m n} (SL : Side M.reflect) {C : Cert m n} {j : Nat}
    (hC : Closed M C) (hblank : blank n :: List.replicate j (blank n) ∈ C.held) {B : Nat}
    (hB : ∀ d q, (ch M C d q).length ≤ B) (G : Nat) :
    MachineDecidedBy M (cdecide j SL.ans SL.size C B G M) := by
  intro q t
  have h := dec_spec SL hC hblank hB G q t (pow_lt_two_pow _ _)
    (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) _ 0 [] (Nat.le_refl _)
    (fun d' hd' => absurd hd' (Nat.not_lt_zero d')) (fun σi hmem => nomatch hmem)
  refine Iff.trans h ⟨?_, ?_⟩
  · rintro ⟨j, hj⟩
    exact ⟨j + 1, PConf.run_of_halting M j q t 0 hj⟩
  · rintro ⟨k, hk⟩
    exact PConf.halting_of_run M k q t 0 hk

end Decide

/-! ## The test -/

section Test

/-- A block that a request can enter is where the tables say. -/
def enterOK (C : Cert m n) (q : Fin m) : List (Fin n) → Bool
  | [] => true
  | c :: br => (C.seenAt q).any fun e => decide (e = (q, [], c, br))

/-- What the instruction at a place of `seen q` leads to is in the tables. -/
def stepOK (M : TM m n) (C : Cert m n) (q : Fin m) : Entry m n → Bool
  | (s, bl, c, br) =>
    match M.trans s c with
    | .halt => true
    | .step w .L r =>
      match bl with
      | [] => C.backAt q r && C.held.any fun h => decide (h = w :: br)
      | y :: ys => (C.seenAt q).any fun e => decide (e = (r, ys, y, w :: br))
    | .step w .R q' =>
      match br with
      | [] => (C.waysAt q).any fun e => decide (e = (w :: bl, q'))
      | y :: ys => (C.seenAt q).any fun e => decide (e = (q', w :: bl, y, ys))

/-- Every answer to a way of `q` is a place of `seen q`. -/
def wayOK (C : Cert m n) (q : Fin m) : List (Fin n) × Fin m → Bool
  | ([], _) => true
  | (w :: bl, q') => (List.finRange m).all fun r =>
      !C.backAt q' r || (C.seenAt q).any fun e => decide (e = (r, bl, w, []))

/-- The tables are closed, as a check. -/
def closedB (M : TM m n) (C : Cert m n) : Bool :=
  (List.finRange m).all fun q =>
    (!entryB M q || C.held.all (enterOK C q)) && (C.seenAt q).all (stepOK M C q) &&
      (C.waysAt q).all (wayOK C q)

omit [NeZero n] in
theorem closed_of_closedB {M : TM m n} {C : Cert m n} (h : closedB M C = true) :
    Closed M C := by
  unfold closedB at h
  have hq : ∀ q, ((!entryB M q || C.held.all (enterOK C q)) = true ∧
      (C.seenAt q).all (stepOK M C q) = true) ∧ (C.waysAt q).all (wayOK C q) = true := by
    intro q
    have h1 := all_finRange h q
    rw [Bool.and_eq_true, Bool.and_eq_true] at h1
    exact h1
  have hstep : ∀ q e, e ∈ C.seenAt q → stepOK M C q e = true := fun q e he =>
    List.all_eq_true.1 (hq q).1.2 e he
  refine ⟨fun q c br he hh => ?_, fun q s bl c y ys w q' hs hM => ?_,
    fun q s y ys c br w r hs hM => ?_, fun q s c br w r hs hM => ?_,
    fun q s bl c w q' hs hM => ?_, fun q w bl q' r hw hb => ?_⟩
  · have h1 := (hq q).1.1
    rw [he] at h1
    have h2 : enterOK C q (c :: br) = true := List.all_eq_true.1 h1 _ hh
    exact mem_of_any h2
  · have h2 := hstep q _ hs
    simp only [stepOK, hM] at h2
    exact mem_of_any h2
  · have h2 := hstep q _ hs
    simp only [stepOK, hM] at h2
    exact mem_of_any h2
  · have h2 := hstep q _ hs
    simp only [stepOK, hM, Bool.and_eq_true] at h2
    exact ⟨h2.1, mem_of_any h2.2⟩
  · have h2 := hstep q _ hs
    simp only [stepOK, hM] at h2
    exact mem_of_any h2
  · have h2 : wayOK C q (w :: bl, q') = true := List.all_eq_true.1 (hq q).2 _ hw
    have h3 : (!C.backAt q' r || (C.seenAt q).any fun e => decide (e = (r, bl, w, []))) = true :=
      all_finRange h2 r
    rw [hb] at h3
    exact mem_of_any h3

/-- The test of the right margin in blocks of `j + 1` cells, with the tables
    given: they are closed, a blank block is in `held`, and the chains of
    ways repeat between lengths `a` and `a + p`. -/
def openC (j a p : Nat) (C : Cert m n) (M : TM m n) : Bool :=
  closedB M C && (C.held.any fun h => decide (h = blank n :: List.replicate j (blank n))) &&
    boundB M C a p

/-- The test, with the certificates given: tables for the right margin in
    blocks of `j + 1` cells, and a side for the left margin. -/
def testC (j D K a p : Nat) (cL : Typed.Cert m n) (C : Cert m n) (M : TM m n) : Bool :=
  openC j a p C M && Typed.certB M.reflect D K cL

/-- The decider, with the certificates given. -/
def decideC (j K a p G : Nat) (cL : Typed.Cert m n) (C : Cert m n) (M : TM m n) (q : Fin m)
    (t : Tape n) : Bool :=
  cdecide j (Typed.certAns M.reflect K cL) (Typed.certSize cL) C (bmax M C (a + p)) G M q t

theorem decided_of_certs {j D K a p G : Nat} {cL : Typed.Cert m n} {C : Cert m n} {M : TM m n}
    (h : testC j D K a p cL C M = true) : MachineDecidedBy M (decideC j K a p G cL C M) := by
  unfold testC openC at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨SL, hL1, hL2⟩ := Typed.side_of_cert h4
  have hd := decided_of_side SL (closed_of_closedB h1) (mem_of_any h2) (ch_le h3) G
  rw [hL1, hL2] at hd
  exact hd

/-! ## An unverified search for the tables

The least tables closed under the instructions, by rounds. A round follows
the instructions inside a block from every place the tables so far let the
head enter it, and reads the answers, the blocks held and the ways off what
it met. Nothing is proved of it: `closedB` checks what it finds. -/

/-- The elements of a list once each, onto `acc`. -/
def dedupAcc {α : Type} [DecidableEq α] : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc =>
    if acc.any (fun y => decide (y = x)) then dedupAcc xs acc else dedupAcc xs (x :: acc)

/-- Follow the instructions inside a block from the place `e`, adding the
    places met to `acc`, until the head leaves the block, halts or is at a
    place of `acc`. -/
def walk (M : TM m n) : Nat → Entry m n → List (Entry m n) → List (Entry m n)
  | 0, _, acc => acc
  | f + 1, e, acc =>
    if acc.any (fun e' => decide (e' = e)) then acc
    else
      match e with
      | (s, bl, c, br) =>
        match M.trans s c with
        | .halt => e :: acc
        | .step w .L r =>
          match bl with
          | [] => e :: acc
          | y :: ys => walk M f (r, ys, y, w :: br) (e :: acc)
        | .step w .R q' =>
          match br with
          | [] => e :: acc
          | y :: ys => walk M f (q', w :: bl, y, ys) (e :: acc)

/-- `walk` from each place of a list. The match is there for the kernel,
    which works out what one walk met before it starts the next. -/
def walks (M : TM m n) (F : Nat) : List (Entry m n) → List (Entry m n) → List (Entry m n)
  | [], acc => acc
  | e :: es, acc =>
    match walk M F e acc with
    | [] => walks M F es []
    | x :: xs => walks M F es (x :: xs)

/-- Where the head can enter a block dealing with `q`: from the left, the
    block holding something of `held`, and from the right, by an answer to
    one of its ways. -/
def starts (M : TM m n) (C : Cert m n) (q : Fin m) : List (Entry m n) :=
  (if entryB M q = true then
    C.held.filterMap fun h =>
      match h with
      | c :: br => some (q, [], c, br)
      | [] => none
  else []) ++
  (C.waysAt q).flatMap fun e =>
    match e.1 with
    | w :: bl => (List.finRange m).filterMap fun r =>
        if C.backAt e.2 r = true then some (r, bl, w, []) else none
    | [] => []

/-- The blocks the head leaves by a move left off them, in `seen`. -/
def heldOf (M : TM m n) (seen : List (List (Entry m n))) : List (List (Fin n)) :=
  seen.flatMap fun es => es.filterMap fun e =>
    match e with
    | (s, [], c, br) =>
      match M.trans s c with
      | .step w .L _ => some (w :: br)
      | _ => none
    | _ => none

/-- The states the head leaves a block in by a move left, by request. -/
def backOf (M : TM m n) (seen : List (List (Entry m n))) : List (List Bool) :=
  (List.finRange m).map fun q => (List.finRange m).map fun r =>
    (seen.getD q.val []).any fun e =>
      match e with
      | (s, [], c, _) =>
        match M.trans s c with
        | .step _ .L r' => decide (r' = r)
        | _ => false
      | _ => false

/-- The moves right off a block, by request. -/
def waysOf (M : TM m n) (seen : List (List (Entry m n))) : List (List (List (Fin n) × Fin m)) :=
  seen.map fun es => dedupAcc (es.filterMap fun e =>
    match e with
    | (s, bl, c, []) =>
      match M.trans s c with
      | .step w .R q' => some (w :: bl, q')
      | _ => none
    | _ => none) []

def forceFin {α : Type} {k : Nat} (x : Fin k) (c : Fin k → α) : α :=
  match h : x.val with
  | 0 => c ⟨0, by have := x.isLt; omega⟩
  | v + 1 => c ⟨v + 1, by have := x.isLt; omega⟩

def forceEntry {α : Type} (e : Entry m n) (k : Entry m n → α) : α :=
  forceFin e.1 fun s => forceList forceFin e.2.1 fun bl => forceFin e.2.2.1 fun c =>
    forceList forceFin e.2.2.2 fun br => k (s, bl, c, br)

def forceWay {α : Type} (e : List (Fin n) × Fin m) (k : List (Fin n) × Fin m → α) : α :=
  forceList forceFin e.1 fun l => forceFin e.2 fun q => k (l, q)

/-- The tables worked out, before what follows. -/
def forceCert {α : Type} (C : Cert m n) (k : Cert m n → α) : α :=
  forceList (forceList forceFin) C.held fun h =>
  forceList (forceList forceBool) C.back fun b =>
  forceList (forceList forceEntry) C.seen fun s =>
  forceList (forceList forceWay) C.ways fun w => k ⟨h, b, s, w⟩

/-- One round, for blocks of `j + 1` cells, following the instructions for
    at most `F` steps from each place. -/
def roundC (j F : Nat) (M : TM m n) (C : Cert m n) : Cert m n :=
  forceList (forceList forceEntry)
    ((List.finRange m).map fun q => walks M F (starts M C q) (C.seenAt q)) fun seen =>
      ⟨dedupAcc (heldOf M seen) [blank n :: List.replicate j (blank n)], backOf M seen, seen,
        waysOf M seen⟩

/-- Rounds until nothing changes. The match is there for the kernel, which
    works the tables of a round out before it goes on to the next. -/
def iterC (j F : Nat) (M : TM m n) : Nat → Cert m n → Cert m n
  | 0, C => C
  | k + 1, C =>
    match forceCert (roundC j F M C) id with
    | ⟨h, b, s, w⟩ => if (⟨h, b, s, w⟩ : Cert m n) = C then C else iterC j F M k ⟨h, b, s, w⟩

/-- The tables found for `M` with blocks of `j + 1` cells. -/
def findC (j : Nat) (M : TM m n) : Cert m n :=
  iterC j ((j + 1) * m * n ^ (j + 1) + 1) M ((m * m + 1) * (n ^ (j + 1) + 1) + 2)
    ⟨[], [], [], []⟩

/-- The least common multiple of the numbers up to `k`. -/
def lcmUpTo : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.lcm (lcmUpTo k) (k + 1)

/-- The test of the right margin of `M` in blocks of `j + 1` cells: the
    tables found are closed and their chains repeat. -/
def openB (j : Nat) (M : TM m n) : Bool :=
  match findC j M with
  | ⟨h, b, s, w⟩ => openC j (2 * m + 2) (lcmUpTo m) ⟨h, b, s, w⟩ M

theorem openB_eq (j : Nat) (M : TM m n) :
    openB j M = openC j (2 * m + 2) (lcmUpTo m) (findC j M) M := by
  unfold openB
  generalize findC j M = C
  cases C
  rfl

/-- The side the search of `Margin` alone gives for `M`. It is tried first:
    the search for a typing is slow where it fails. -/
def findM (M : TM m n) : Typed.Cert m n :=
  match Margin.find 64 32 4096 M with
  | some T => .margin T
  | none => .margin []

/-- The test for the right margin of `M` in blocks of one of the sizes
    `js`, each a number of cells less one, with the search `fd` for the left
    margin: the right margin passes `openB` for one of the sizes, and what
    `fd` gives for the left margin passes its checks. -/
def testW (js : List Nat) (fd : TM m n → Typed.Cert m n) (M : TM m n) : Bool :=
  (js.any fun j => openB j M) && Typed.certB M.reflect 32 4096 (fd M.reflect)

/-- The decider for a machine that passes `testW js fd`: go up the levels of
    the first size that passes. -/
def decideW (fd : TM m n → Typed.Cert m n) (M : TM m n) (q : Fin m) (t : Tape n) :
    List Nat → Bool
  | [] => false
  | j :: js =>
    if openB j M = true then
      decideC j 4096 (2 * m + 2) (lcmUpTo m) 4096 (fd M.reflect) (findC j M) M q t
    else decideW fd M q t js

theorem decided_of_testW {fd : TM m n → Typed.Cert m n} {M : TM m n} :
    ∀ {js : List Nat}, testW js fd M = true → MachineDecidedBy M (fun q t => decideW fd M q t js)
  | [], h => by
    unfold testW at h
    rw [Bool.and_eq_true] at h
    exact absurd h.1 Bool.false_ne_true
  | j :: js, h => by
    unfold testW at h
    rw [Bool.and_eq_true] at h
    intro q t
    show (if openB j M = true then
        decideC j 4096 (2 * m + 2) (lcmUpTo m) 4096 (fd M.reflect) (findC j M) M q t
      else decideW fd M q t js) = true ↔ _
    by_cases hj : openB j M = true
    · rw [if_pos hj]
      have hc : testC j 32 4096 (2 * m + 2) (lcmUpTo m) (fd M.reflect) (findC j M) M = true := by
        unfold testC
        rw [← openB_eq, hj, h.2]
        rfl
      exact decided_of_certs hc q t
    · rw [if_neg hj]
      have h1 : (js.any fun j => openB j M) = true := by
        have h2 : (openB j M || js.any fun j => openB j M) = true := h.1
        rw [Bool.or_eq_true] at h2
        exact h2.resolve_left hj
      exact decided_of_testW (js := js) (by unfold testW; rw [h1, h.2]; rfl) q t

/-- The test with blocks of the sizes `js`: one margin passes requests on in
    boundedly many ways and the other is a side. The machine and its mirror
    image are tried with a table of `Margin` for the side, then with whatever
    `Typed.find` gives. -/
def testJ (js : List Nat) (M : TM m n) : Bool :=
  testW js findM M || testW js findM M.reflect ||
    testW js (Typed.find 64 32 4096) M || testW js (Typed.find 64 32 4096) M.reflect

/-- The decider: go up the levels of the first that passes. -/
def decideJ (js : List Nat) (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  if testW js findM M = true then decideW findM M q t js
  else if testW js findM M.reflect = true then decideW findM M.reflect q t.reflect js
  else if testW js (Typed.find 64 32 4096) M = true then
    decideW (Typed.find 64 32 4096) M q t js
  else decideW (Typed.find 64 32 4096) M.reflect q t.reflect js

theorem machineDecidedByJ {js : List Nat} {M : TM m n} (h : testJ js M = true) :
    MachineDecidedBy M (decideJ js M) := by
  unfold testJ at h
  intro q t
  unfold decideJ
  by_cases h1 : testW js findM M = true
  · rw [if_pos h1]
    exact decided_of_testW h1 q t
  · rw [if_neg h1]
    by_cases h2 : testW js findM M.reflect = true
    · rw [if_pos h2]
      exact (decided_of_testW h2 q t.reflect).trans (haltsFrom_reflect M q t)
    · rw [if_neg h2]
      by_cases h3 : testW js (Typed.find 64 32 4096) M = true
      · rw [if_pos h3]
        exact decided_of_testW h3 q t
      · rw [if_neg h3]
        rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
        have h4 : testW js (Typed.find 64 32 4096) M.reflect = true :=
          h.resolve_left fun h' => h'.elim (fun h'' => h''.elim h1 h2) h3
        exact (decided_of_testW h4 q t.reflect).trans (haltsFrom_reflect M q t)

/-- The test with single cells. -/
def test (M : TM m n) : Bool :=
  testJ [0] M

/-- The decider for a machine that passes `test`. -/
def decide (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  decideJ [0] M q t

theorem machineDecidedBy {M : TM m n} (h : test M = true) : MachineDecidedBy M (decide M) :=
  machineDecidedByJ h

/-- The family with single cells. -/
def family : Family m n where
  test := test
  decide := decide
  sound _ h := machineDecidedBy h

/-- The test with blocks of one, two or three cells. -/
def testB (M : TM m n) : Bool :=
  testJ [0, 1, 2] M

/-- The decider for a machine that passes `testB`. -/
def decideB (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  decideJ [0, 1, 2] M q t

theorem machineDecidedByB {M : TM m n} (h : testB M = true) :
    MachineDecidedBy M (decideB M) :=
  machineDecidedByJ h

/-- The family with blocks of one, two or three cells. It takes every
    machine `family` takes. -/
def blocks : Family m n where
  test := testB
  decide := decideB
  sound _ h := machineDecidedByB h

end Test

end Carry

end Utmost
