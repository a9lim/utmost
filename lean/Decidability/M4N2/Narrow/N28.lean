import Decidability.M4N2.Narrow.N34

/-!
# `---1LB_1LC1RD_1RA0LD_1LA0RB`: #34 with a detour, so decided with it

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 258,395,637), #28 of the narrow
survey's growing tier (`decidability/targets/4x2-growing.md` §14, §18). Its table is #34's
(`Decidability.M4N2.Narrow.N34`) except at `C` on 0: `1RA` here, `1RD` there.

The only instruction that leads to `C` is `B` on 0, `1LC`, which leaves a 1 on the right of
the head. So in every configuration after the first step, `C` on a 0 has a 1 on its right
(`Inv`, kept by #34: `inv_step`), and there this machine goes `1RA`, then `A` on that 1 `1LB`,
then `B` on the 1 just written `1RD`: three steps to the configuration #34 reaches in one
(`sim`). So from a configuration in `Inv` the two machines halt together
(`halts_iff`), and from one outside it (`C` on a 0 with a 0 on its right) this one halts in two
steps (`halts_of_true`). `decided_of` turns any decider of #34 into one of this machine.
-/

namespace Decidability.M4N2.Narrow.N28

open Utmost

/-- Standard-format TM (4, 2): `---1LB_1LC1RD_1RA0LD_1LA0RB` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

/-- `machine` is the table of code 258,395,637, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 258395637 := by decide +kernel

abbrev M34 : TM 4 2 := N34.machine
abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1

/-- `C` on a 0 has a 1 on its right. -/
def Inv : Config 4 2 → Prop
  | .halted _ => True
  | .running q t => q = sC → t.head = O → t.right.headD O = I

/-- The tables agree away from `C` on 0. -/
theorem trans_eq : ∀ (q : Fin 4) (a : Fin 2), (q = sC ∧ a = O) ∨ machine.trans q a = M34.trans q a := by
  decide

/-- In #34 only `B` on 0 leads to `C`, writing 1 and moving left. -/
def toCOK (q : Fin 4) (a : Fin 2) : Bool :=
  match M34.trans q a with
  | .step w d q' => q' != sC || (w == I && d == .L)
  | .halt => true

theorem to_C : ∀ (q : Fin 4) (a : Fin 2), toCOK q a = true := by decide

theorem inv_step (c : Config 4 2) : Inv (step M34 c) := by
  cases c with
  | halted t => trivial
  | running q t =>
    have h := to_C q t.head
    unfold toCOK at h
    simp only [step]
    cases hm : M34.trans q t.head with
    | halt => trivial
    | step w d q' =>
      rw [hm] at h
      simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      simp only [Inv]
      intro hq _
      rcases h with h | ⟨rfl, hd⟩
      · exact absurd hq h
      · cases d with
        | R => exact absurd hd (by decide)
        | L =>
          show (Tape.moveLeft { t with head := I }).right.headD O = I
          unfold Tape.moveLeft
          cases t.left <;> rfl

theorem sim (q : Fin 4) (t : Tape 2) (h : Inv (.running q t)) :
    ∃ j, 0 < j ∧ run machine j (.running q t) = step M34 (.running q t) := by
  rcases trans_eq q t.head with ⟨rfl, hO⟩ | he
  · have hr := h rfl hO
    obtain ⟨L, a, R⟩ := t
    simp only at hO hr
    subst hO
    cases R with
    | nil => exact absurd hr (by decide)
    | cons r R =>
      simp only [List.headD] at hr
      subst hr
      exact ⟨3, by decide, rfl⟩
  · refine ⟨1, by decide, ?_⟩
    show step machine (.running q t) = step M34 (.running q t)
    simp only [step, he]

/-- Outside `Inv`, `C` on a 0 with a 0 on its right: `1RA`, then `A` on that 0 halts. -/
theorem halts_of_true (q : Fin 4) (t : Tape 2)
    (hb : (q == sC && t.head == O && t.right.headD O == O) = true) :
    Halts machine (.running q t) := by
  obtain ⟨L, a, R⟩ := t
  have e : ∀ (q : Fin 4) (a x : Fin 2), (q == sC && a == O && x == O) = true →
      q = sC ∧ a = O ∧ x = O := by decide
  obtain ⟨rfl, rfl, hx⟩ := e q a (R.headD O) hb
  cases R with
  | nil => exact ⟨2, rfl⟩
  | cons r R =>
    simp only [List.headD] at hx
    subst hx
    exact ⟨2, rfl⟩

theorem inv_of_false (q : Fin 4) (t : Tape 2)
    (hb : (q == sC && t.head == O && t.right.headD O == O) = false) : Inv (.running q t) := by
  show q = sC → t.head = O → t.right.headD O = I
  intro hq ha
  subst hq
  rw [ha] at hb
  have e : ∀ x : Fin 2, (sC == sC && O == O && x == O) = false → x = I := by decide
  exact e _ hb

theorem run_succ' (M : TM 4 2) (k : Nat) (c : Config 4 2) :
    run M (k + 1) c = run M k (step M c) := rfl

theorem halts_34_of_28 : ∀ (k : Nat) (c : Config 4 2), Inv c →
    (run machine k c).isHalted = true → Halts M34 c := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro c hc hk
    cases c with
    | halted t => exact ⟨0, rfl⟩
    | running q t =>
      cases hs : step M34 (.running q t) with
      | halted t' => exact ⟨1, by show (step M34 (.running q t)).isHalted = true; rw [hs]; rfl⟩
      | running q' t' =>
        obtain ⟨j, hj, hrun⟩ := sim q t hc
        have hjk : j < k := by
          refine Nat.lt_of_not_le fun hle => ?_
          have : run machine j (.running q t) = run machine (j - k) (run machine k (.running q t)) := by
            rw [← run_add, Nat.add_sub_cancel' hle]
          rw [hrun, hs] at this
          cases hh : run machine k (.running q t) with
          | halted u => rw [hh, run_halted] at this; cases this
          | running _ _ => rw [hh] at hk; cases hk
        have hrest : (run machine (k - j) (step M34 (.running q t))).isHalted = true := by
          rw [← hrun, ← run_add, Nat.add_sub_cancel' (Nat.le_of_lt hjk)]
          exact hk
        obtain ⟨n, hn⟩ := ih (k - j) (by omega) _ (inv_step _) hrest
        exact ⟨n + 1, hn⟩

theorem halts_28_of_34 : ∀ (k : Nat) (c : Config 4 2), Inv c →
    (run M34 k c).isHalted = true → Halts machine c := by
  intro k
  induction k with
  | zero => intro c _ hk; exact ⟨0, hk⟩
  | succ k ih =>
    intro c hc hk
    cases c with
    | halted t => exact ⟨0, rfl⟩
    | running q t =>
      obtain ⟨j, _, hrun⟩ := sim q t hc
      obtain ⟨n, hn⟩ := ih _ (inv_step _) hk
      exact ⟨j + n, by rw [run_add, hrun]; exact hn⟩

theorem halts_iff (q : Fin 4) (t : Tape 2) (h : Inv (.running q t)) :
    HaltsFrom machine q t ↔ HaltsFrom M34 q t :=
  ⟨fun ⟨k, hk⟩ => halts_34_of_28 k _ h hk, fun ⟨k, hk⟩ => halts_28_of_34 k _ h hk⟩

/-- A configuration outside `Inv` halts; on the rest, ask the decider of #34. -/
def decider (d : Fin 4 → Tape 2 → Bool) : Fin 4 → Tape 2 → Bool := fun q t =>
  (q == sC && t.head == O && t.right.headD O == O) || d q t

/-- Any decider of #34 gives one of this machine. -/
theorem decided_of {d : Fin 4 → Tape 2 → Bool} (h : MachineDecidedBy M34 d) :
    MachineDecidedBy machine (decider d) := by
  intro q t
  cases hb : (q == sC && t.head == O && t.right.headD O == O) with
  | false =>
    simp only [decider, hb, Bool.false_or]
    rw [halts_iff q t (inv_of_false q t hb)]
    exact h q t
  | true =>
    simp only [decider, hb, Bool.true_or]
    exact ⟨fun _ => halts_of_true q t hb, fun _ => trivial⟩

end Decidability.M4N2.Narrow.N28
