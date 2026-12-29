import Utmost.Exempt

/-!
# `---0LB_1LB0LC_1LA0RD_1RD1RC`: decided, given its right frontier

A hole of `(4, 2)` (kind 2 of `decidability/targets/4x2-flat.md`, group AT of
`decidability/data/4x2-aside-exempt.tsv`). `A`: 0 halts, 1 → 0LB. `B`: 0 → 1LB,
1 → 0LC. `C`: 0 → 1LA, 1 → 0RD. `D`: 0 → 1RD, 1 → 1RC.

**This module does not decide the machine.** It proves a reduction: if `C` on a blank with
only blanks to its right reaches a halt or the closed set, whatever lies to its left
(`FrontierSettles`), then running the machine until it halts or enters the closed set decides
it (`decided_of_frontier`). The hypothesis is open; `decidability/targets/4x2-extend.md` has
the evidence and the plan.

**The certificate.** The closed set is the evtc set of nine patterns: the `D` glider, the `B`
glider, and the seven phases of the period-7 cycler `C:.*111[0]`, a `111` walking right on
blanks. The rank has five levels and
falls at every step between two configurations outside the closed set and outside `C:.*[0]`.
The definitions from `machine` to `machine_decided_of_exempt` are the output of

```bash
utmost rank '---0LB_1LB0LC_1LA0RD_1RD1RC' --sweep --exempt 'C:.*[0]' --lean machine \
  --closed 'B:[0].*' --closed 'D:.*[0]' --closed 'B:.*1[1]01' --closed 'A:.*11[1]1' \
  --closed 'D:.*01[0]1' --closed 'D:.*011[1]' --closed 'D:.*0[0]01' --closed 'C:.*[1]001' \
  --closed 'C:.*111[0]'
```

unchanged.

**The C-walker** (`leftJump`, `rightJump`). Every step but the halt belongs to a jump of `C`.
On a 1, `D` walks right over `0^a` writing 1s and passes the 1 that ends them:
`[1] 0^a 1 y → 0 1^a 1 [y]`. On a 0, `A` needs a 1 to its left (else `haltAt`), and `B` walks
left over `0^a` writing 1s and zeroes the 1 that ends them: `y 1 0^a 1 [0] → [y] 0 1^a 0 1`.
With the half-tapes written outward from `C`, the run is two stacks with a head bouncing
between them, and a frontier configuration is a left jump with the right stack empty. The
notes' conjecture is that a run makes at most three of them outside the closed set.
`glide_110111` is the commonest last case: `C` on the frontier with `1 1 0 1 1 1` (outward)
to its left enters the closed set after six jumps, whatever lies beyond.
-/

namespace Decidability.M4N2.Extend.Kind2

/-- Standard-format TM (4, 2): `---0LB_1LB0LC_1LA0RD_1RD1RC` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 5 5
    [0, 1, 2, 3, 2, 1, 2, 4, 2, 4]
    [0, 1, 2, 3, 4, 3, 3, 3, 3, 3]
    0x601200400860020040016000000000e00200000160007c00

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `C:.*[0]`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 5 0x1000000000100000000010000000001000000000100000

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 5 5 1 3 0x1 0x1 0x9249249 0x9249249 0x9210e2204444920b03365b2cc100009210e2204444920b03365b2cc100009210e0204441248b2d165bacdb80009210e2004444920b03365bacd880009210e0204441248492000000000000,
  .ofPacked 4 2 5 5 2 1 0x1 0x1 0x7777777711 0xbf77bf1599 0xb7b000700007000b7b1007000070000700000000b7b000700007000b7b1007000070000700000000b7b0007000070000000007000070000700000000b7b000700007000b7b10070000700007000000003330001000010000000000000000000000000000,
  .ofPacked 4 2 5 5 2 1 0x1 0x1 0x77dd77b731 0x1977191999 0x7000070000700017110070000700007000000000d0000d0000d0004d4400d0000d0000d00000000070000700007000000000700007000070000000007000070000700017150070000700007000000000000003000010000000000000000000000000000,
  .ofPacked 4 2 5 5 2 2 0x1 0x1 0x85818581858185810101 0x1418222014101414141 0x22000000002200000000210000001120121200002100000000200000000021000000000000000000220000000022000000002100000011201212000021000000002000000000210000000000000000002200000000220000000021000000000000000000210000000020000000002100000000000000000022000000002200000000210000001120110000002100000000200000000020000000000000000000000000000001000000000900000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 5 5 3 1 0x1 0x1 0x20f0783c1e0f0783c1e0f31 0x29349a4d269349a4d269391 0x28140a05028140a05028180a05028140a41209048241209048241209048241209048241209048200000000000028140a05028140a05028180a05028140a41209048241209048241209048241209048241209048200000000000028140a05028140a05028180a05028140a41209048241209048241209048241209048241209048200000000000028140a05028140a05028180a05028140a41209048241209048241209048241209048241209048200000000000028140a05028140a05028180a05028140a48241209048209048241209209048241208241209048200000000000]

theorem machineRank_check :
    Utmost.Rank.check (machineClosed.exempt machineExempt) machineRank machine = true := by decide +kernel

/-- Halting of `machine` from every state and finite tape is decided, by running it until it
    halts or enters the closed set, given that every configuration of `machineExempt` does one
    of the two. -/
theorem machine_decided_of_exempt
    (hE : ∀ q t, (machineClosed.mark machineExempt).inN q t = true →
      Utmost.Rank.Reaches machine (Utmost.Rank.settled machineClosed) (.running q t)) :
    Utmost.MachineDecidedBy machine
      (Utmost.Rank.decideOfReaches machineClosed machine
        (Utmost.Rank.reaches_of_check_exempt machineClosed_check machineRank_check hE)) :=
  Utmost.machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check hE


open Utmost

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- The blank. -/
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1

/-- `k` blanks. -/
abbrev zeros (k : Nat) : List (Fin 2) := List.replicate k O

/-- `k` ones. -/
abbrev ones (k : Nat) : List (Fin 2) := List.replicate k I

/-- The open hypothesis: from `C` on a blank with only blanks to its right, whatever is to its
    left, the machine halts or enters the closed set. -/
def FrontierSettles : Prop :=
  ∀ (L : List (Fin 2)) (k : Nat),
    Rank.Reaches machine (Rank.settled machineClosed) (.running sC ⟨L, O, zeros k⟩)

/-- The right half-tapes of class 0 are the blank ones. -/
theorem blank_of_classR : ∀ R : List (Fin 2), machineClosed.classR R = 0 → R = zeros R.length
  | [], _ => rfl
  | x :: R, h => by
    have hwf := Mitm.wellFormed_of_check machineClosed_check
    obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have hr : machineClosed.classR R < 5 := machineClosed.classR_lt hR hdR R
    have key : ∀ (b : Fin 5) (x : Fin 2), machineClosed.dR b.val x.val = 0 → b.val = 0 ∧ x = O := by
      decide +kernel
    obtain ⟨hb, hx⟩ := key ⟨_, hr⟩ x h
    subst hx
    exact congrArg (O :: ·) (blank_of_classR R hb)

/-- The classes `machineExempt` marks: `C` on a blank, the right half-tape of class 0. -/
theorem machineExempt_spec : ∀ (a : Fin 5) (q : Fin 4) (s : Fin 2) (b : Fin 5),
    machineExempt a.val q.val s.val b.val = true → q = sC ∧ s = O ∧ b.val = 0 := by
  decide +kernel

/-- Under the hypothesis, every configuration in a class of `machineExempt` halts or enters the
    closed set. -/
theorem exempt_settles (h : FrontierSettles) (q : Fin 4) (t : Tape 2)
    (hin : (machineClosed.mark machineExempt).inN q t = true) :
    Rank.Reaches machine (Rank.settled machineClosed) (.running q t) := by
  rw [Mitm.mark_inN] at hin
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨hL, hR, hdL, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hl : machineClosed.classL t.left < 5 := machineClosed.classL_lt hL hdL t.left
  have hr : machineClosed.classR t.right < 5 := machineClosed.classR_lt hR hdR t.right
  obtain ⟨hq, hs, hb⟩ := machineExempt_spec ⟨_, hl⟩ q t.head ⟨_, hr⟩ hin
  subst hq
  cases t with
  | mk l hd r =>
    have hs' : hd = O := hs
    subst hs'
    have e : (⟨l, O, r⟩ : Tape 2) = ⟨l, O, zeros r.length⟩ :=
      congrArg (Tape.mk l O) (blank_of_classR r hb)
    rw [e]
    exact h l r.length

/-- If `---0LB_1LB0LC_1LA0RD_1RD1RC` halts or enters its closed set from every frontier
    configuration, running it until it does decides it. -/
theorem decided_of_frontier (h : FrontierSettles) :
    MachineDecidedBy machine
      (Rank.decideOfReaches machineClosed machine
        (Rank.reaches_of_check_exempt machineClosed_check machineRank_check (exempt_settles h))) :=
  machine_decided_of_exempt (exempt_settles h)

/-! ## Steps -/

/-- The head of a half-tape, blank beyond its end. -/
def hd0 (l : List (Fin 2)) : Fin 2 := l.headD 0

theorem step_A0 (l r : List (Fin 2)) :
    step machine (.running sA ⟨l, O, r⟩) = .halted ⟨l, O, r⟩ := rfl

theorem step_A1 (l r : List (Fin 2)) :
    step machine (.running sA ⟨l, I, r⟩) = .running sB ⟨l.tail, hd0 l, O :: r⟩ := by
  cases l <;> rfl

theorem step_B0 (l r : List (Fin 2)) :
    step machine (.running sB ⟨l, O, r⟩) = .running sB ⟨l.tail, hd0 l, I :: r⟩ := by
  cases l <;> rfl

theorem step_B1 (l r : List (Fin 2)) :
    step machine (.running sB ⟨l, I, r⟩) = .running sC ⟨l.tail, hd0 l, O :: r⟩ := by
  cases l <;> rfl

theorem step_C0 (l r : List (Fin 2)) :
    step machine (.running sC ⟨l, O, r⟩) = .running sA ⟨l.tail, hd0 l, I :: r⟩ := by
  cases l <;> rfl

theorem step_C1 (l r : List (Fin 2)) :
    step machine (.running sC ⟨l, I, r⟩) = .running sD ⟨O :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_D0 (l r : List (Fin 2)) :
    step machine (.running sD ⟨l, O, r⟩) = .running sD ⟨I :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_D1 (l r : List (Fin 2)) :
    step machine (.running sD ⟨l, I, r⟩) = .running sC ⟨I :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem run_succ (k : Nat) (c : Config 4 2) : run machine (k + 1) c = run machine k (step machine c) :=
  rfl

/-! ## The C-walker -/

/-- `B` walking left over `a` blanks, writing 1s. The word `w` is what `B` reads, head first. -/
theorem walkB (a : Nat) (w r : List (Fin 2)) :
    run machine a (.running sB ⟨(zeros a ++ w).tail, hd0 (zeros a ++ w), r⟩)
      = .running sB ⟨w.tail, hd0 w, ones a ++ r⟩ := by
  induction a generalizing r with
  | zero => rfl
  | succ a ih =>
    rw [run_succ]
    show run machine a (step machine (.running sB ⟨zeros a ++ w, O, r⟩)) = _
    rw [step_B0, ih]
    simp only [List.replicate_succ', List.append_assoc, List.singleton_append]

/-- `D` walking right over `a` blanks, writing 1s. The word `w` is what `D` reads, head first. -/
theorem walkD (a : Nat) (l w : List (Fin 2)) :
    run machine a (.running sD ⟨l, hd0 (zeros a ++ w), (zeros a ++ w).tail⟩)
      = .running sD ⟨ones a ++ l, hd0 w, w.tail⟩ := by
  induction a generalizing l with
  | zero => rfl
  | succ a ih =>
    rw [run_succ]
    show run machine a (step machine (.running sD ⟨l, O, zeros a ++ w⟩)) = _
    rw [step_D0, ih]
    simp only [List.replicate_succ', List.append_assoc, List.singleton_append]

/-- The left jump: `y 1 0^a 1 [0] → [y] 0 1^a 0 1`. -/
theorem leftJump (a : Nat) (w r : List (Fin 2)) :
    run machine (a + 3) (.running sC ⟨I :: (zeros a ++ I :: w), O, r⟩)
      = .running sC ⟨w.tail, hd0 w, O :: (ones a ++ O :: I :: r)⟩ := by
  rw [show a + 3 = (a + 1) + 1 + 1 from rfl, run_succ, run_succ, step_C0]
  show run machine (a + 1) (step machine (.running sA ⟨zeros a ++ I :: w, I, I :: r⟩)) = _
  rw [step_A1, Utmost.run_add, walkB]
  show step machine (.running sB ⟨w, I, ones a ++ O :: I :: r⟩) = _
  rw [step_B1]

/-- The right jump: `[1] 0^a 1 y → 0 1^a 1 [y]`. -/
theorem rightJump (a : Nat) (l w : List (Fin 2)) :
    run machine (a + 2) (.running sC ⟨l, I, zeros a ++ I :: w⟩)
      = .running sC ⟨I :: (ones a ++ O :: l), hd0 w, w.tail⟩ := by
  rw [show a + 2 = (a + 1) + 1 from rfl, run_succ, step_C1, Utmost.run_add, walkD]
  show step machine (.running sD ⟨ones a ++ O :: l, I, w⟩) = _
  rw [step_D1]

/-- `C` on a 0 with a 0 (or the blank end) to its left halts in two steps. -/
theorem haltAt (w r : List (Fin 2)) (hw : hd0 w = O) :
    run machine 2 (.running sC ⟨w, O, r⟩) = .halted ⟨w.tail, O, I :: r⟩ := by
  show step machine (step machine (.running sC ⟨w, O, r⟩)) = _
  rw [step_C0, hw, step_A0]

/-! ## The commonest last frontier: `1 1 0 1 1 1` to the left -/

/-- `D` on a blank with only blanks to its right is in the closed set (the `D` glider). -/
theorem glider_settled (l : List (Fin 2)) (k : Nat) :
    Rank.settled machineClosed (.running sD ⟨l, O, zeros k⟩ : Config 4 2) = true := by
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨hL, _, hdL, _, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hl : machineClosed.classL l < 5 := machineClosed.classL_lt hL hdL l
  have hz : ∀ k, machineClosed.classR (zeros k) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show machineClosed.dR (machineClosed.classR (zeros k)) 0 = 0
      rw [ih]
      rfl
  have key : ∀ a : Fin 5, machineClosed.nonhalt a.val 3 0 0 = true := by decide +kernel
  show machineClosed.nonhalt (machineClosed.classL l) 3 0 (machineClosed.classR (zeros k)) = true
  rw [hz]
  exact key ⟨_, hl⟩

/-- From `C` on the frontier with `1 1 0 1 1 1` (outward) to its left, six jumps and one step
    reach the `D` glider, whatever lies beyond. -/
theorem glide_110111 (w : List (Fin 2)) (k : Nat) :
    Rank.Reaches machine (Rank.settled machineClosed)
      (.running sC ⟨I :: I :: O :: I :: I :: I :: w, O, zeros (k + 1)⟩) := by
  have j1 : run machine 3 (.running sC ⟨I :: I :: O :: I :: I :: I :: w, O, zeros (k + 1)⟩)
      = .running sC ⟨I :: I :: I :: w, O, O :: O :: I :: zeros (k + 1)⟩ :=
    leftJump 0 (O :: I :: I :: I :: w) _
  have j2 : run machine 3 (.running sC ⟨I :: I :: I :: w, O, O :: O :: I :: zeros (k + 1)⟩)
      = .running sC ⟨w, I, O :: O :: I :: O :: O :: I :: zeros (k + 1)⟩ :=
    leftJump 0 (I :: w) _
  have j3 : run machine 4 (.running sC ⟨w, I, O :: O :: I :: O :: O :: I :: zeros (k + 1)⟩)
      = .running sC ⟨I :: I :: I :: O :: w, O, O :: I :: zeros (k + 1)⟩ :=
    rightJump 2 w (O :: O :: I :: zeros (k + 1))
  have j4 : run machine 3 (.running sC ⟨I :: I :: I :: O :: w, O, O :: I :: zeros (k + 1)⟩)
      = .running sC ⟨O :: w, I, O :: O :: I :: O :: I :: zeros (k + 1)⟩ :=
    leftJump 0 (I :: O :: w) _
  have j5 : run machine 4 (.running sC ⟨O :: w, I, O :: O :: I :: O :: I :: zeros (k + 1)⟩)
      = .running sC ⟨I :: I :: I :: O :: O :: w, O, I :: zeros (k + 1)⟩ :=
    rightJump 2 (O :: w) (O :: I :: zeros (k + 1))
  have j6 : run machine 3 (.running sC ⟨I :: I :: I :: O :: O :: w, O, I :: zeros (k + 1)⟩)
      = .running sC ⟨O :: O :: w, I, O :: O :: I :: I :: zeros (k + 1)⟩ :=
    leftJump 0 (I :: O :: O :: w) _
  have j7 : run machine 4 (.running sC ⟨O :: O :: w, I, O :: O :: I :: I :: zeros (k + 1)⟩)
      = .running sC ⟨I :: I :: I :: O :: O :: O :: w, I, zeros (k + 1)⟩ :=
    rightJump 2 (O :: O :: w) (I :: zeros (k + 1))
  have j8 : run machine 1 (.running sC ⟨I :: I :: I :: O :: O :: O :: w, I, zeros (k + 1)⟩)
      = .running sD ⟨O :: I :: I :: I :: O :: O :: O :: w, O, zeros k⟩ := by
    rw [run_succ, step_C1]
    rfl
  refine ⟨3 + 3 + 4 + 3 + 4 + 3 + 4 + 1, ?_⟩
  rw [Utmost.run_add, Utmost.run_add, Utmost.run_add, Utmost.run_add, Utmost.run_add,
    Utmost.run_add, Utmost.run_add, j1, j2, j3, j4, j5, j6, j7, j8]
  exact glider_settled _ _

end Decidability.M4N2.Extend.Kind2
