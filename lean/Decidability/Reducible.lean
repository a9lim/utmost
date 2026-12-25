import Utmost.Reduce
import Decidability.OneState
import Decidability.M2N2

/-!
# Machines whose state graph is not strongly connected

`Utmost/Reduce.lean` cuts a machine along a set of states that no transition
leaves. Here that is applied to the classes with two symbols.

- `Reducible.two`: every machine with two states, from `M2N2.decidedBy`.
- `Reducible.three`: the three-state machines with a closed set of states,
  and those with no halting transition. Nothing is assumed: both sides of the
  cut are two-state machines.
- `Reducible.four`: the four-state machines that a closed set cuts into two
  machines of `Reducible.three`, and those with no halting transition. These
  include every machine whose state graph has no strongly connected component
  of more than two states, and every machine whose only larger component is
  never left and has no halting transition.
- `M3N2.decidedBy_of_core` and `M4N2.decidedBy_of_cores`: the classes `(3, 2)`
  and `(4, 2)` are decided once their irreducible machines with a halting
  transition are.

`Triangular.decider` is the same reduction with nothing but the one-state
theorem underneath, for any number of states and symbols: a machine whose
transitions never lead to a lower-numbered state.
-/

namespace Utmost

namespace Reducible

/-- Every two-state, two-symbol machine. -/
def two : Choice 2 2 :=
  Choice.ofClass Decidability.M2N2.decide Decidability.M2N2.decidedBy

/-- The three-state, two-symbol machines with a closed set of states, and
    those with no halting transition. -/
def three : Choice 3 2 :=
  two.reduce.orElse Choice.noHalt

/-- The four-state, two-symbol machines that a closed set of states cuts into
    two machines of `three`, and those with no halting transition. -/
def four : Choice 4 2 :=
  three.reduce.orElse Choice.noHalt

/-- A three-state machine outside `three` is irreducible. -/
theorem irreducible_of_not_three (M : TM 3 2) (h : three.mem M = false) : Irreducible M := by
  have h' : (two.reduce.mem M || Choice.noHalt.mem M) = false := by
    rw [← Choice.mem_orElse]
    exact h
  exact Choice.reduce_complete two (fun _ => rfl) M (Bool.or_eq_false_iff.mp h').1

end Reducible

namespace M3N2

/-- The decider of `(3, 2)` from a decider for its irreducible machines. -/
def decide (dCore : TM 3 2 → Fin 3 → Tape 2 → Bool) : TM 3 2 → Fin 3 → Tape 2 → Bool :=
  reduceDecide Decidability.M2N2.decide Decidability.M2N2.decidedBy dCore

/-- **`(3, 2)` is decided once its irreducible machines with a halting
    transition are.** -/
theorem decidedBy_of_core (dCore : TM 3 2 → Fin 3 → Tape 2 → Bool)
    (hCore : ∀ M : TM 3 2, Irreducible M → hasHaltTransB M = true →
      MachineDecidedBy M (dCore M)) :
    DecidedBy (decide dCore) :=
  decidedBy_of_irreducible _ _ dCore hCore

end M3N2

namespace M4N2

/-- The decider of `(4, 2)` from deciders for the irreducible machines with
    three states and with four. -/
def decide (c3 : TM 3 2 → Fin 3 → Tape 2 → Bool)
    (h3 : ∀ M : TM 3 2, Irreducible M → hasHaltTransB M = true → MachineDecidedBy M (c3 M))
    (c4 : TM 4 2 → Fin 4 → Tape 2 → Bool) : TM 4 2 → Fin 4 → Tape 2 → Bool :=
  reduceDecide (M3N2.decide c3) (M3N2.decidedBy_of_core c3 h3) c4

/-- **`(4, 2)` is decided once the irreducible machines with a halting
    transition are, those with three states and those with four.** -/
theorem decidedBy_of_cores (c3 : TM 3 2 → Fin 3 → Tape 2 → Bool)
    (h3 : ∀ M : TM 3 2, Irreducible M → hasHaltTransB M = true → MachineDecidedBy M (c3 M))
    (c4 : TM 4 2 → Fin 4 → Tape 2 → Bool)
    (h4 : ∀ M : TM 4 2, Irreducible M → hasHaltTransB M = true → MachineDecidedBy M (c4 M)) :
    DecidedBy (decide c3 h3 c4) :=
  decidedBy_of_irreducible _ _ c4 h4

/-- The same from a decider for the whole class `(3, 2)`. -/
theorem decidedBy_of_three (d3 : TM 3 2 → Fin 3 → Tape 2 → Bool) (h3 : DecidedBy d3)
    (c4 : TM 4 2 → Fin 4 → Tape 2 → Bool)
    (h4 : ∀ M : TM 4 2, Irreducible M → hasHaltTransB M = true → MachineDecidedBy M (c4 M)) :
    DecidedBy (reduceDecide d3 h3 c4) :=
  decidedBy_of_irreducible d3 h3 c4 h4

end M4N2

/-! ## Machines that never go back to an earlier state -/

namespace Triangular

variable {n : Nat} [NeZero n]

/-- No transition leads to a lower-numbered state. Up to the numbering of the
    states, these are the machines whose state graph has no cycle through two
    different states. -/
def Triangular {m : Nat} (M : TM m n) : Prop :=
  ∀ (q : Fin m) (s w : Fin n) (d : Dir) (q' : Fin m), M.trans q s = .step w d q' → q.val ≤ q'.val

/-- `Triangular`, computed. -/
def triangularB {m : Nat} (M : TM m n) : Bool :=
  allFin m fun q => allFin n fun s =>
    match M.trans q s with
    | .halt => true
    | .step _ _ q' => Nat.ble q.val q'.val

omit [NeZero n] in
theorem triangularB_iff {m : Nat} (M : TM m n) : triangularB M = true ↔ Triangular M := by
  unfold triangularB Triangular
  rw [allFin_eq_true_iff]
  constructor
  · intro h q s w d q' htr
    have hs := allFin_eq_true_iff.mp (h q) s
    rw [htr] at hs
    exact Nat.le_of_ble_eq_true hs
  · intro h q
    rw [allFin_eq_true_iff]
    intro s
    cases htr : M.trans q s with
    | halt => rfl
    | step w d q' => exact Nat.ble_eq_true_of_le (h q s w d q' htr)

/-- State `0` alone. -/
def first (m : Nat) : StateMap 1 (m + 1) where
  emb _ := ⟨0, Nat.succ_pos m⟩
  back q := if q.val = 0 then some ⟨0, Nat.zero_lt_one⟩ else none
  emb_back := by
    intro q i h
    by_cases hq : q.val = 0
    · exact Fin.ext hq.symm
    · rw [if_neg hq] at h
      nomatch h

/-- Every state but `0`. -/
def later (m : Nat) : StateMap m (m + 1) where
  emb i := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  back q := if h : q.val = 0 then none else some ⟨q.val - 1, by have := q.isLt; omega⟩
  emb_back := by
    intro q i h
    by_cases hq : q.val = 0
    · rw [dif_pos hq] at h
      nomatch h
    · rw [dif_neg hq] at h
      injection h with h
      subst h
      exact Fin.ext (by show q.val - 1 + 1 = q.val; omega)

omit [NeZero n] in
theorem later_closed {m : Nat} (M : TM (m + 1) n) (hM : Triangular M) : ClosedMap M (later m) := by
  intro q i hq s w d q' htr
  have hq0 : q.val ≠ 0 := by
    intro h0
    have h' : (if h : q.val = 0 then none else some _) = some i := hq
    rw [dif_pos h0] at h'
    nomatch h'
  have hle := hM q s w d q' htr
  have hq'0 : ¬ q'.val = 0 := by omega
  exact ⟨_, show (if h : q'.val = 0 then none else some _) = _ by rw [dif_neg hq'0]⟩

omit [NeZero n] in
theorem sub_later_triangular {m : Nat} (M : TM (m + 1) n) (hM : Triangular M) :
    Triangular (M.sub (later m)) := by
  intro i s w d j htr
  cases hc : M.trans ((later m).emb i) s with
  | halt =>
    rw [sub_trans_of_halt hc] at htr
    nomatch htr
  | step w' d' q' =>
    cases hb : (later m).back q' with
    | none =>
      rw [sub_trans_of_exit hc hb] at htr
      nomatch htr
    | some j' =>
      rw [sub_trans_of_inside hc hb] at htr
      injection htr with _ _ hj
      subst hj
      have hle := hM _ s w' d' q' hc
      have hemb := (later m).emb_back q' j' hb
      have h1 : ((later m).emb i).val = i.val + 1 := rfl
      have h2 : ((later m).emb j').val = j'.val + 1 := rfl
      rw [← hemb] at hle
      omega

/-- **Every machine that never returns to an earlier state is decided,** for
    any number of states and symbols: state `0` is a one-state machine until
    it is left, and the other states are a machine of the same kind. -/
def decider : (m : Nat) → (M : TM m n) → Triangular M → Decider M
  | 0, _, _ => ⟨fun q _ => q.elim0, fun q _ => q.elim0⟩
  | m + 1, M, hM =>
    Decider.split M (first m) (later m)
      (fun q hq => by
        have hq0 : ¬ q.val = 0 := by
          intro h0
          have h' : (if q.val = 0 then some _ else none) = (none : Option (Fin 1)) := hq
          rw [if_pos h0] at h'
          nomatch h'
        exact ⟨_, show (if h : q.val = 0 then none else some _) = _ by rw [dif_neg hq0]⟩)
      (later_closed M hM)
      ⟨OneState.decide (M.sub (first m)), OneState.decidedBy (M.sub (first m))⟩
      (decider m (M.sub (later m)) (sub_later_triangular M hM))

/-- The triangular machines as a family. -/
def family (m : Nat) : Choice m n :=
  fun M => if h : triangularB M = true then some (decider m M ((triangularB_iff M).mp h)) else none

theorem mem_family {m : Nat} (M : TM m n) : (family m).mem M = triangularB M := by
  unfold Choice.mem family
  by_cases h : triangularB M = true
  · rw [dif_pos h, h]
    rfl
  · rw [dif_neg h]
    cases hq : triangularB M with
    | true => exact absurd hq h
    | false => rfl

end Triangular


/-! ## The deciders run

The answers below are the ones `utmost run` gives by simulation. -/

namespace Reducible

/-- Standard-format TM (3, 2): `1RB1LA_1LA1RC_0RC---` -/
def threeExample : Utmost.TM 3 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 2, 1 => .halt
  | _, _ => .halt

/-- Standard-format TM (4, 2): `1RB1LB_1LA1RC_1RD0LC_1RD---` -/
def fourExample : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 1 => .halt
  | _, _ => .halt

-- `threeExample`: states `A` and `B` lead to each other and to `C`, which is
-- never left.
#guard three.mem threeExample
-- `utmost run 1RB1LA_1LA1RC_0RC---`: halts after 6 steps.
#guard three.decide threeExample 0 Tape.blank
-- `utmost run 1RB1LA_1LA1RC_0RC--- --state C`: runs to the right forever.
#guard !three.decide threeExample 2 Tape.blank
-- `utmost run 1RB1LA_1LA1RC_0RC--- --state C --tape 001`: halts after 3 steps.
#guard three.decide threeExample 2 (Tape.ofList [0, 0, 1])

-- `fourExample`: components `{A, B}`, `{C}` and `{D}`.
#guard four.mem fourExample
-- `utmost run 1RB1LB_1LA1RC_1RD0LC_1RD---`: halts after 14 steps.
#guard four.decide fourExample 0 Tape.blank
-- `utmost run 1RB1LB_1LA1RC_1RD0LC_1RD--- --state B --tape 1`: runs to the
-- right forever in state `D`.
#guard !four.decide fourExample 1 (Tape.ofList [1])
-- `utmost run 1RB1LB_1LA1RC_1RD0LC_1RD--- --state B --tape 101`: halts after 3 steps.
#guard four.decide fourExample 1 (Tape.ofList [1, 0, 1])

/-- Standard-format TM (4, 2): `1RB---_1LC0RD_1RD1LB_0LB1RC` -/
def sinkExample : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | _, _ => .halt

-- `sinkExample`: `A` leads to `{B, C, D}`, which is strongly connected, is
-- never left and has no halting transition.
#guard four.mem sinkExample
-- `utmost run 1RB---_1LC0RD_1RD1LB_0LB1RC`: no halt in 100,000 steps.
#guard !four.decide sinkExample 0 Tape.blank
-- `utmost run 1RB---_1LC0RD_1RD1LB_0LB1RC --tape 1`: halts after 1 step.
#guard four.decide sinkExample 0 (Tape.ofList [1])

end Reducible

namespace Triangular

/-- Standard-format TM (3, 2): `1RA1RB_0LB1RC_1RC---` -/
def ladder : Utmost.TM 3 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 1 => .halt
  | _, _ => .halt

#guard triangularB ladder
-- `utmost run 1RA1RB_0LB1RC_1RC---`: runs to the right forever.
#guard !((family 3).decide ladder 0 Tape.blank)
-- `utmost run 1RA1RB_0LB1RC_1RC--- --tape 0111`: halts after 4 steps.
#guard (family 3).decide ladder 0 (Tape.ofList [0, 1, 1, 1])
-- `utmost run 1RA1RB_0LB1RC_1RC--- --tape 011`: runs to the right forever.
#guard !((family 3).decide ladder 0 (Tape.ofList [0, 1, 1]))

end Triangular

end Utmost
