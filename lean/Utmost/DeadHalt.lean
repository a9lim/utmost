import Utmost.Family
import Utmost.Route
import Utmost.Position

/-!
# Machines whose halt nothing can reach after a few steps

Every family before this one is about what the tape can hold. This one asks
whether the halting entry can be read at all once the machine has been
running for a while. If it cannot be read after `k` instructions, the machine
halts within `k` steps or never, and running it for `k` steps decides it. It
is stated for any number of states and symbols.

**What is followed.** A run of `k` instructions is followed from any state on
a tape of which nothing is known. Of a cell the run has written, the symbol
last written is known; of any other cell, nothing. The known part is kept as
a zipper around the head (`left`, `head`, `right`, nearest cell first), each
cell `some s` or `none`, with `none` beyond the ends of the lists. An
instruction may be taken on the symbol `s` if the head cell is `none` or
`some s` (`fits`). Taking it makes the cell `some w` for the symbol `w` it
writes and moves the zipper. So *a sequence of `k` instructions the machine
can execute in a row* is a sequence of `k` non-halting entries of the table,
each starting in the state the one before ends in, in which an instruction on
a cell that an earlier one of the sequence wrote reads what was last written
there, and an instruction on any other cell reads any symbol.

**The test.** `reach M k q L h R`: some such sequence of `k` instructions
from state `q` and the zipper `(L, h, R)` ends in a state and on a cell where
a halting entry can be read: the cell is `none` and the state has a halting
entry, or it is `some s` and the entry for `s` halts. `deadB k M`: no state
has `reach M k q [] none []`.

**The argument.** `reach_of_run`: if a zipper agrees with a tape and the
machine, run on that tape for `k` steps, is then on a halting entry, then
`reach` holds for the zipper. A zipper that knows nothing agrees with every
tape, so with `deadB k M` no run is on a halting entry after exactly `k`
steps, from any state and tape. A run that is on a halting entry after
`j ≥ k` steps is, from its configuration after `j - k` steps, one that is
there after exactly `k` (`no_late_halt`); this is the step "its last `k`
instructions are a `k`-run" of the hand proof, and the zipper is what makes
"the tape is what they wrote, where they wrote" exact. So a halting run takes
its halting entry at step `k` at the latest (`machineDecidedBy`).

The test is the one of `examples/multipliers.rs` (`halt_after`, `--dead`):
the same search, with the known cells as a zipper in place of a list of
positions. The cells a run has written are the cells it has been on, which
are an interval, so the two hold the same.

- `deadB k M` is the test, `decide k M` the decider: run `k` steps.
- `machineDecidedBy`: the decider is right on a machine that passes.
- `family k`, `route k`: the same as a `Family` and as a `Route`.
-/

namespace Utmost

namespace DeadHalt

variable {m n : Nat}

/-! ## The test -/

/-- The head may read `s` on a cell of which `h` is known. -/
def fits (h : Option (Fin n)) (s : Fin n) : Bool :=
  match h with
  | none => true
  | some x => decide (x = s)

/-- The entry of state `q` on symbol `s` halts. -/
def haltsB (M : TM m n) (q : Fin m) (s : Fin n) : Bool :=
  match M.trans q s with
  | .halt => true
  | .step _ _ _ => false

/-- Some sequence of `k` instructions from state `q`, followed on the cells
    known as `(L, h, R)`, ends where a halting entry can be read. -/
def reach (M : TM m n) :
    Nat → Fin m → List (Option (Fin n)) → Option (Fin n) → List (Option (Fin n)) → Bool
  | 0, q, _, h, _ => (List.finRange n).any fun s => fits h s && haltsB M q s
  | k + 1, q, L, h, R => (List.finRange n).any fun s => fits h s &&
      match M.trans q s with
      | .halt => false
      | .step w .L p => reach M k p L.tail (L.headD none) (some w :: R)
      | .step w .R p => reach M k p (some w :: L) (R.headD none) R.tail

/-- The test: no sequence of `k` instructions, from any state on a tape of
    which nothing is known, ends where a halting entry can be read. -/
def deadB (k : Nat) (M : TM m n) : Bool :=
  !(List.finRange m).any fun q => reach M k q [] none []

/-! ## A zipper of known cells against a tape -/

variable [NeZero n]

/-- One side of a tape holds what is known of it. -/
def Agree : List (Option (Fin n)) → List (Fin n) → Prop
  | [], _ => True
  | o :: as, l => (∀ s, o = some s → l.headD (blank n) = s) ∧ Agree as l.tail

theorem agree_tail {L : List (Option (Fin n))} {l : List (Fin n)} (h : Agree L l) :
    Agree L.tail l.tail := by
  cases L with
  | nil => exact trivial
  | cons o as => exact h.2

theorem agree_head {L : List (Option (Fin n))} {l : List (Fin n)} (h : Agree L l) (s : Fin n)
    (hs : L.headD none = some s) : l.headD (blank n) = s := by
  cases L with
  | nil => cases hs
  | cons o as => exact h.1 s hs

theorem agree_cons {R : List (Option (Fin n))} {r : List (Fin n)} (h : Agree R r) (w : Fin n) :
    Agree (some w :: R) (w :: r) :=
  ⟨fun _ hs => Option.some.inj hs, h⟩

theorem moveLeft_eq (t : Tape n) :
    t.moveLeft = { left := t.left.tail, head := t.left.headD (blank n), right := t.head :: t.right } := by
  obtain ⟨l, h, r⟩ := t
  cases l <;> rfl

theorem moveRight_eq (t : Tape n) :
    t.moveRight = { left := t.head :: t.left, head := t.right.headD (blank n), right := t.right.tail } := by
  obtain ⟨l, h, r⟩ := t
  cases r <;> rfl

omit [NeZero n] in
theorem fits_of_known {h : Option (Fin n)} {x : Fin n} (hh : ∀ s, h = some s → x = s) :
    fits h x = true := by
  cases h with
  | none => rfl
  | some y => exact decide_eq_true (hh y rfl).symm

/-- **A run on a tape is followed by the zipper.** If the zipper agrees with
    the tape and the machine is on a halting entry after exactly `k` steps,
    the search finds it. -/
theorem reach_of_run (M : TM m n) :
    ∀ (k : Nat) (q : Fin m) (t : Tape n) (L : List (Option (Fin n))) (h : Option (Fin n))
      (R : List (Option (Fin n))),
      Agree L t.left → (∀ s, h = some s → t.head = s) → Agree R t.right →
      ∀ (q' : Fin m) (t' : Tape n), run M k (.running q t) = .running q' t' →
        M.trans q' t'.head = .halt → reach M k q L h R = true
  | 0, q, t, L, h, R, _, hh, _, q', t', hrun, htr => by
    have e : Config.running q t = Config.running q' t' := hrun
    injection e with e1 e2
    subst e1 e2
    refine List.any_eq_true.2 ⟨t.head, List.mem_finRange _, ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨fits_of_known hh, ?_⟩
    unfold haltsB
    rw [htr]
  | k + 1, q, t, L, h, R, hL, hh, hR, q', t', hrun, htr => by
    have hrun' : run M k (step M (.running q t)) = .running q' t' := hrun
    refine List.any_eq_true.2 ⟨t.head, List.mem_finRange _, ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨fits_of_known hh, ?_⟩
    cases hM : M.trans q t.head with
    | halt =>
      have e : step M (.running q t) = .halted t := by simp only [step, hM]
      rw [e, run_halted] at hrun'
      cases hrun'
    | step w d p =>
      have e : step M (.running q t) = .running p (Tape.move d { t with head := w }) := by
        simp only [step, hM]
      rw [e] at hrun'
      cases d with
      | L =>
        refine reach_of_run M k p _ L.tail (L.headD none) (some w :: R) ?_ ?_ ?_ q' t' hrun' htr
        · show Agree L.tail (Tape.moveLeft { t with head := w }).left
          rw [moveLeft_eq]
          exact agree_tail hL
        · show ∀ s, L.headD none = some s → (Tape.moveLeft { t with head := w }).head = s
          rw [moveLeft_eq]
          exact agree_head hL
        · show Agree (some w :: R) (Tape.moveLeft { t with head := w }).right
          rw [moveLeft_eq]
          exact agree_cons hR w
      | R =>
        refine reach_of_run M k p _ (some w :: L) (R.headD none) R.tail ?_ ?_ ?_ q' t' hrun' htr
        · show Agree (some w :: L) (Tape.moveRight { t with head := w }).left
          rw [moveRight_eq]
          exact agree_cons hL w
        · show ∀ s, R.headD none = some s → (Tape.moveRight { t with head := w }).head = s
          rw [moveRight_eq]
          exact agree_head hR
        · show Agree R.tail (Tape.moveRight { t with head := w }).right
          rw [moveRight_eq]
          exact agree_tail hR

/-! ## No halt after `k` steps -/

/-- With the test passed, no run is on a halting entry after exactly `k`
    steps. -/
theorem no_halt_at (k : Nat) (M : TM m n) (hd : deadB k M = true) (q : Fin m) (t : Tape n)
    (q' : Fin m) (t' : Tape n) (hrun : run M k (.running q t) = .running q' t') :
    M.trans q' t'.head ≠ .halt := by
  intro htr
  have h1 : reach M k q [] none [] = true :=
    reach_of_run M k q t [] none [] trivial (fun _ hs => nomatch hs) trivial q' t'
      hrun htr
  have h2 : ((List.finRange m).any fun q => reach M k q [] none []) = false := by
    unfold deadB at hd
    cases hx : (List.finRange m).any fun q => reach M k q [] none [] with
    | false => rfl
    | true => rw [hx] at hd; exact absurd hd Bool.false_ne_true
  have h3 := List.any_eq_false.1 h2 q (List.mem_finRange q)
  exact h3 h1

/-- **Nor after more:** the last `k` steps of a longer run are a run of `k`
    steps. -/
theorem no_late_halt (k : Nat) (M : TM m n) (hd : deadB k M = true) (j : Nat) (hj : k ≤ j)
    (q : Fin m) (t : Tape n) (q' : Fin m) (t' : Tape n)
    (hrun : run M j (.running q t) = .running q' t') : M.trans q' t'.head ≠ .halt := by
  have e : j = (j - k) + k := by omega
  rw [e, run_add] at hrun
  cases hc : run M (j - k) (.running q t) with
  | halted t0 =>
    rw [hc, run_halted] at hrun
    cases hrun
  | running q0 t0 =>
    rw [hc] at hrun
    exact no_halt_at k M hd q0 t0 q' t' hrun

/-- A run that halts is on a halting entry one step before. -/
theorem first_halt (M : TM m n) :
    ∀ (j : Nat) (c : Config m n), c.isHalted = false → (run M j c).isHalted = true →
      ∃ (i : Nat) (q' : Fin m) (t' : Tape n), i < j ∧ run M i c = .running q' t' ∧
        M.trans q' t'.head = .halt
  | 0, c, h0, h => by
    have : c.isHalted = true := h
    rw [h0] at this
    exact absurd this Bool.false_ne_true
  | j + 1, .halted _, h0, _ => by cases h0
  | j + 1, .running q t, _, h => by
    cases hM : M.trans q t.head with
    | halt => exact ⟨0, q, t, Nat.succ_pos j, rfl, hM⟩
    | step w d p =>
      have e : step M (.running q t) = .running p (Tape.move d { t with head := w }) := by
        simp only [step, hM]
      have h' : (run M j (step M (.running q t))).isHalted = true := h
      rw [e] at h'
      obtain ⟨i, q', t', hi, hrun, htr⟩ := first_halt M j _ rfl h'
      refine ⟨i + 1, q', t', by omega, ?_, htr⟩
      show run M i (step M (.running q t)) = _
      rw [e]
      exact hrun

/-! ## The decider and the family -/

/-- The decider: run `k` steps. -/
def decide (k : Nat) (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  (run M k (.running q t)).isHalted

/-- **A machine that passes the test halts within `k` steps or never,** from
    every state and every finite-support tape. -/
theorem machineDecidedBy (k : Nat) (M : TM m n) (hd : deadB k M = true) :
    MachineDecidedBy M (decide k M) := by
  intro q t
  constructor
  · intro h
    exact ⟨k, h⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, q', t', _, hrun, htr⟩ := first_halt M j (.running q t) rfl hj
    have hik : i < k := by
      apply Nat.lt_of_not_le
      intro hki
      exact no_late_halt k M hd i hki q t q' t' hrun htr
    have h1 : (run M (i + 1) (.running q t)).isHalted = true := by
      rw [run_add, hrun]
      show (step M (.running q' t')).isHalted = true
      simp only [step, htr]
      rfl
    exact isHalted_run_mono M (show i + 1 ≤ k by omega) h1

/-- The machines that cannot read a halting entry after `k` instructions, as
    a family. -/
def family (k : Nat) : Family m n where
  test := deadB k
  decide := decide k
  sound := machineDecidedBy k

/-- The same as a route, with no proof attached. -/
def route (k : Nat) : Route m n :=
  ⟨"dead-halt", deadB k, decide k⟩

theorem route_sound (k : Nat) : (route k : Route m n).Sound :=
  machineDecidedBy k

end DeadHalt

end Utmost
