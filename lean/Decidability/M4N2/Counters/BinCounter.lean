import Utmost.Exempt
import Utmost.Cell

/-!
# `---0LB_1RC1LC_1RD1LA_1LB0RD`: a binary counter, decided

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 70,573,111), group N of
`decidability/data/4x2-nt-exempt.tsv`. `A`: 0 halts, 1 → 0LB. `B`: 0 → 1RC, 1 → 1LC.
`C`: 0 → 1RD, 1 → 1LA. `D`: 0 → 1LB, 1 → 0RD. The notes are
`decidability/targets/4x2-bincounter.md`.

**The certificate.** The closed set is the evtc set of seven patterns, the phases of a glider
walking left on blanks. The rank has eleven levels and falls at every step between two
configurations outside the closed set and outside the right frontier `ABCD:.*[0]`. The
definitions from `machine` to `machine_decided_of_exempt` are the output of

```bash
utmost rank '---0LB_1RC1LC_1RD1LA_1LB0RD' --sweep --exempt 'ABCD:.*[0]' --lean machine \
  --closed 'D:1[1]0.*' --closed 'D:10[0].*' --closed 'B:[1]01.*' --closed 'C:11[1].*' \
  --closed 'B:1[0]1.*' --closed 'A:1[1]1.*' --closed 'C:[0]10.*'
```

unchanged. The rest proves that every frontier configuration halts or enters the closed set.
-/

namespace Decidability.M4N2.Counters.BinCounter

/-- Standard-format TM (4, 2): `---0LB_1RC1LC_1RD1LA_1LB0RD` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 5 5
    [0, 1, 2, 3, 4, 4, 4, 4, 4, 4]
    [0, 1, 2, 3, 4, 1, 2, 3, 4, 1]
    0x3e00000007c0000000a8000029400000220000

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `ABCD:.*[0]`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 5 0x401004010040100401004010040100401004010040100401

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 5 5 1 4 0x1 0x1 0x1111111111 0x1111111111 0x44440444404444454540544456444074746000004444033330000005454054445644403333300000555500000011111545405444564440747400000006060999906464644440222226040010101000009b7a08686011111a7a0008080554706465000000,
  .ofPacked 4 2 5 5 2 1 0x3 0x1 0x99999f5f13 0x9f999f9d19 0x66660f6f70f6f6506060066f0066f00607000000f676000000000000606002630066f000000000000000000000000000e0e0066900fef0060d00000000000000000a0a00e0f00000000a0000000000000000000000000000000000000002000200000000,
  .ofPacked 4 2 5 5 1 3 0x1 0x1 0x9249249 0x9249249 0x6db0db01b6d86180d801b6030c00000c30000000006180d801b6000000000000000000008200100048000000000000000030c0608000004000000000000000000000000000003003000000,
  .ofPacked 4 2 5 5 2 1 0x3 0x1 0xf59b99b9f3 0x171137d159 0x44c000002000000030000aa2000000000000000000000000000000006200062500000000000000000000000000000000000000000000000000000000000000702000000000000000000000000000000000000000000000000000002000000000000,
  .ofPacked 4 2 5 5 1 2 0x1 0x1 0x55555 0x55555 0xaa2a0aac88080a82200022000000c8180e000000000000000000000000000000002080000000000000000000000002020000,
  .ofPacked 4 2 5 5 2 1 0x3 0x1 0x5559999959 0xf7d515f199 0x79550f5500f55f009070005000565005050000000907000000000000005000500006000000000000000000000000000000000000000000000000000000000000000007009000000000000000000000000000000000000000000000000006000500000000,
  .ofPacked 4 2 5 5 1 3 0x1 0x1 0x9249249 0x9249249 0x4914d019640208008009801080000041000000000008008001000000000000000000000000000000000000000000000000040200000000000000000000000000000000000001001000000,
  .ofPacked 4 2 5 5 2 2 0x6 0x1 0x56155615414115415641 0x41411556824156414141 0x41821500002a0000000082002a00001500560000002a0000002a850000002a0000000000000000004100150000000000000000000000000000560000002a0000000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000560000000000000000,
  .ofPacked 4 2 5 5 2 1 0x3 0x1 0x7b5b99b9b3 0x99dd599999 0x11100100004030070600050001b000100000000030200000000000000500040000a000000000000000000000000000000000000000000000000000000000000000006002000000000000000000000000000000000000000000000000002000700000000,
  .ofPacked 4 2 5 5 1 4 0x1 0x1 0x1111111111 0x1111111111 0x7560040000202007060000000380001000000000706000000000000006000200008000000000000000000000000000000000000000000000000000000000000000001008000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 5 5 3 1 0x1 0x1 0x20f0783c1e0f0783c1e0f31 0x29349a4d269349a4d269391 0x28140a05029048241209048241209048205028140a06209048241208140a05028188241209048200000000000028140a05029048241209048241209048205028140a06209048241208140a05028188241209048200000000000028140a05029048241209048241209048205028140a06209048241208140a05028188241209048200000000000028140a05029048241209048241209048205028140a06209048241208140a05028188241209048200000000000028140a05029209048241208241209048205028140a06209048241208140a05028188241209048200000000000]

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

/-- The head of a half-tape, blank beyond its end. -/
def hd0 (l : List (Fin 2)) : Fin 2 := l.headD 0

/-- `machine` gets from `c` to `c'`. -/
abbrev Rch (c c' : Config 4 2) : Prop := Utmost.Reaches machine c c'

theorem rch_trans {a b c : Config 4 2} (h₁ : Rch a b) (h₂ : Rch b c) : Rch a c :=
  Utmost.Reaches.trans h₁ h₂

theorem rch_run {c c' : Config 4 2} (k : Nat) (h : run machine k c = c') : Rch c c' := ⟨k, h⟩

/-- The decider's stopping set: halted, or in the closed set. -/
abbrev Settles (c : Config 4 2) : Prop := Rank.Reaches machine (Rank.settled machineClosed) c

theorem settles_of_rch {c c' : Config 4 2} (h : Rch c c') (h' : Settles c') : Settles c :=
  Rank.reaches_of_reaches h h'

theorem settles_of_halts {c : Config 4 2} (h : Halts machine c) : Settles c :=
  Rank.reaches_settled_of_halts machineClosed machine c h

/-! ## Steps -/

theorem step_A0 (l r : List (Fin 2)) :
    step machine (.running sA ⟨l, O, r⟩) = .halted ⟨l, O, r⟩ := rfl

theorem step_A1 (l r : List (Fin 2)) :
    step machine (.running sA ⟨l, I, r⟩) = .running sB ⟨l.tail, hd0 l, O :: r⟩ := by
  cases l <;> rfl

theorem step_B0 (l r : List (Fin 2)) :
    step machine (.running sB ⟨l, O, r⟩) = .running sC ⟨I :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_B1 (l r : List (Fin 2)) :
    step machine (.running sB ⟨l, I, r⟩) = .running sC ⟨l.tail, hd0 l, I :: r⟩ := by
  cases l <;> rfl

theorem step_C0 (l r : List (Fin 2)) :
    step machine (.running sC ⟨l, O, r⟩) = .running sD ⟨I :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_C1 (l r : List (Fin 2)) :
    step machine (.running sC ⟨l, I, r⟩) = .running sA ⟨l.tail, hd0 l, I :: r⟩ := by
  cases l <;> rfl

theorem step_D0 (l r : List (Fin 2)) :
    step machine (.running sD ⟨l, O, r⟩) = .running sB ⟨l.tail, hd0 l, I :: r⟩ := by
  cases l <;> rfl

theorem step_D1 (l r : List (Fin 2)) :
    step machine (.running sD ⟨l, I, r⟩) = .running sD ⟨O :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

/-! ## Words

Half-tapes are written outward from the head. `rp u m` is `u` repeated `m` times. A trail is
a word over two pieces, `a = 1` (`false`) and `b = 110` (`true`); `flat` spells it out, and
`sw` is what the D-sweep leaves of it on its left (every `b` kept, every `a` erased). -/

def rp (u : List (Fin 2)) : Nat → List (Fin 2)
  | 0 => []
  | m + 1 => u ++ rp u m

def flat : List Bool → List (Fin 2)
  | [] => []
  | false :: ps => I :: flat ps
  | true :: ps => I :: I :: O :: flat ps

def sw : List Bool → List (Fin 2) → List (Fin 2)
  | [], l => l
  | false :: ps, l => sw ps (O :: l)
  | true :: ps, l => sw ps (O :: I :: I :: l)

theorem rp_succ' (u : List (Fin 2)) : ∀ m, rp u (m + 1) = rp u m ++ u
  | 0 => by simp [rp]
  | m + 1 => by
    show u ++ rp u (m + 1) = (u ++ rp u m) ++ u
    rw [rp_succ' u m, List.append_assoc]

theorem flat_append (ps qs : List Bool) : flat (ps ++ qs) = flat ps ++ flat qs := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [flat, ih]

theorem sw_append (ps qs : List Bool) (l : List (Fin 2)) : sw (ps ++ qs) l = sw qs (sw ps l) := by
  induction ps generalizing l with
  | nil => rfl
  | cons p ps ih => cases p <;> exact ih _

theorem flat_trues (m : Nat) : flat (List.replicate m true) = rp [I, I, O] m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, flat, rp, ih]; rfl

theorem sw_trues (m : Nat) (l : List (Fin 2)) :
    sw (List.replicate m true) l = rp [O, I, I] m ++ l := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ]
    show sw (List.replicate m true) (O :: I :: I :: l) = _
    rw [ih, rp_succ', List.append_assoc]
    rfl

theorem sw_falses (k : Nat) (l : List (Fin 2)) : sw (List.replicate k false) l = zeros k ++ l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    show sw (List.replicate k false) (O :: l) = List.replicate (k + 1) O ++ l
    rw [ih, List.replicate_succ', List.append_assoc]
    rfl

/-- `(101)^m 10 = 10 (110)^m`. -/
theorem rp_IOI (m : Nat) (Z : List (Fin 2)) :
    rp [I, O, I] m ++ I :: O :: Z = I :: O :: (rp [I, I, O] m ++ Z) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show I :: O :: I :: (rp [I, O, I] m ++ I :: O :: Z) = I :: O :: (I :: I :: O :: (rp [I, I, O] m ++ Z))
    rw [ih]

/-- `(011)^(j+1) u = 0 (110)^j 11 u`. -/
theorem rp_OII (j : Nat) (u : List (Fin 2)) :
    rp [O, I, I] (j + 1) ++ u = O :: (rp [I, I, O] j ++ I :: I :: u) := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih =>
    rw [rp_succ', List.append_assoc, ih]
    show O :: (rp [I, I, O] j ++ I :: I :: ([O, I, I] ++ u)) = O :: (rp [I, I, O] (j + 1) ++ I :: I :: u)
    rw [rp_succ', List.append_assoc]
    rfl

theorem ones_mul3 (m : Nat) (u : List (Fin 2)) :
    ones (3 * (m + 1)) ++ u = I :: I :: I :: (ones (3 * m) ++ u) := by
  rw [Nat.mul_succ]
  rfl

theorem ones_snoc (n : Nat) (u : List (Fin 2)) : ones (n + 1) ++ u = ones n ++ I :: u := by
  show List.replicate (n + 1) I ++ u = _
  rw [List.replicate_succ', List.append_assoc]
  rfl

theorem zeros_snoc (n : Nat) (u : List (Fin 2)) : zeros (n + 1) ++ u = zeros n ++ O :: u := by
  show List.replicate (n + 1) O ++ u = _
  rw [List.replicate_succ', List.append_assoc]
  rfl

theorem ones_add (a b : Nat) (u : List (Fin 2)) : ones (a + b) ++ u = ones a ++ (ones b ++ u) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add]; simp [List.replicate_succ, ih]

theorem zeros_add (a b : Nat) (u : List (Fin 2)) : zeros (a + b) ++ u = zeros a ++ (zeros b ++ u) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add]; simp [List.replicate_succ, ih]

/-! ## Configurations -/

/-- `C` reading `w` (outward from the head), with `R` to its right. -/
def Cr (w R : List (Fin 2)) : Config 4 2 := .running sC ⟨w.tail, hd0 w, R⟩

/-- `A` reading `w`, with `R` to its right. -/
def Ar (w R : List (Fin 2)) : Config 4 2 := .running sA ⟨w.tail, hd0 w, R⟩

/-- The glider: `C` reading `w`, with `1 0` and then the trail `Y` to its right. -/
def G (w Y : List (Fin 2)) : Config 4 2 := Cr w (I :: O :: Y)

/-- `D` reading `v` (outward to the right), with `l` to its left. -/
def Dc (l v : List (Fin 2)) : Config 4 2 := .running sD ⟨l, hd0 v, v.tail⟩

/-! ## Short moves -/

/-- The glider crosses a blank: `x [0] 1 0 Y → [x] 1 0 1 Y`. -/
theorem glide (u Y : List (Fin 2)) : Rch (.running sC ⟨u, O, I :: O :: Y⟩) (G u (I :: Y)) :=
  rch_run 7 (by cases u <;> rfl)

theorem walkC3 (u R : List (Fin 2)) :
    Rch (.running sC ⟨I :: I :: u, I, R⟩) (Cr u (I :: O :: I :: R)) :=
  rch_run 3 (by cases u <;> rfl)

theorem walkA3 (u R : List (Fin 2)) :
    Rch (.running sA ⟨I :: I :: u, I, R⟩) (Ar u (I :: I :: O :: R)) :=
  rch_run 3 (by cases u <;> rfl)

/-- `C` on the last `1` of a run with a blank before it halts: `C` writes, `A` reads the blank. -/
theorem haltC (u R : List (Fin 2)) (h : hd0 u = O) :
    Halts machine (.running sC ⟨u, I, R⟩) := by
  refine ⟨2, ?_⟩
  cases u with
  | nil => rfl
  | cons x u =>
    have hx : x = O := h
    subst hx
    rfl

theorem haltA (u R : List (Fin 2)) (h : hd0 u = O) : Halts machine (Ar u R) := by
  refine ⟨1, ?_⟩
  show (step machine (.running sA ⟨u.tail, hd0 u, R⟩)).isHalted = true
  rw [h]
  rfl

/-- The end of a bounce: the left walk leaves a run of `3j + 2` in `B` on the blank before it,
    which turns into the D-sweep. -/
theorem bounceEnd (u R : List (Fin 2)) (h : hd0 u = O) :
    Rch (.running sC ⟨I :: u, I, R⟩) (.running sD ⟨I :: I :: u.tail, I, R⟩) :=
  rch_run 4 (by
    cases u with
    | nil => rfl
    | cons x u =>
      have hx : x = O := h
      subst hx
      rfl)

/-- The sweep keeps a `110`. -/
theorem sweepB (l v : List (Fin 2)) : Rch (Dc l (I :: I :: O :: v)) (Dc (O :: I :: I :: l) v) :=
  rch_run 9 (by cases v <;> rfl)

/-- The sweep erases a `1`. -/
theorem sweepA (l v : List (Fin 2)) : Rch (Dc l (I :: v)) (Dc (O :: l) v) :=
  rch_run 1 (by cases v <;> rfl)

/-- `D` on a blank with blanks two cells back writes `1 1` there. -/
theorem rewrite00 (l r : List (Fin 2)) :
    Rch (.running sD ⟨O :: O :: l, O, r⟩) (.running sD ⟨O :: I :: I :: l, hd0 r, r.tail⟩) :=
  rch_run 7 (by cases r <;> rfl)

/-- `D` on a blank after `1 0` turns into the glider. -/
theorem turn10 (l r : List (Fin 2)) : Rch (.running sD ⟨O :: I :: l, O, r⟩) (G l (I :: r)) :=
  rch_run 5 (by cases l <;> rfl)

/-- `D` on a blank after `0 1`. -/
theorem turn01 (l r : List (Fin 2)) :
    Rch (.running sD ⟨I :: O :: l, O, r⟩) (.running sD ⟨O :: O :: I :: l, hd0 r, r.tail⟩) :=
  rch_run 5 (by cases r <;> rfl)

/-- `D` on a blank after `1 1` turns into a walk in `A`. -/
theorem turn11 (l r : List (Fin 2)) : Rch (.running sD ⟨I :: I :: l, O, r⟩) (Ar l (I :: I :: I :: r)) :=
  rch_run 3 (by cases l <;> rfl)

/-- A walk in `A` leaving a run of `3m + 1`. -/
theorem exitA1 (u R : List (Fin 2)) (h : hd0 u = O) :
    Rch (.running sA ⟨u, I, R⟩) (Dc (I :: I :: u.tail) R) :=
  rch_run 3 (by
    cases u with
    | nil => cases R <;> rfl
    | cons x u =>
      have hx : x = O := h
      subst hx
      cases R <;> rfl)

/-- A walk in `A` leaving a run of `3m + 2` is a glider. -/
theorem exitA2 (u R : List (Fin 2)) : Rch (.running sA ⟨I :: u, I, R⟩) (Cr u (I :: O :: R)) :=
  rch_run 2 (by cases u <;> rfl)

/-! ## Walks, the glider, the sweep -/

/-- The left walk in `C` over `3m` ones: `C, A, B` in turn, `A` zeroing every third cell. -/
theorem walkC (m : Nat) (u R : List (Fin 2)) :
    Rch (Cr (ones (3 * m) ++ u) R) (Cr u (rp [I, O, I] m ++ R)) := by
  induction m generalizing R with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    rw [ones_mul3]
    refine rch_trans (walkC3 _ R) ?_
    rw [rp_succ', List.append_assoc]
    exact ih _

/-- The walk in `A` over `3m` ones. -/
theorem walkA (m : Nat) (u R : List (Fin 2)) :
    Rch (Ar (ones (3 * m) ++ u) R) (Ar u (rp [I, I, O] m ++ R)) := by
  induction m generalizing R with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    rw [ones_mul3]
    refine rch_trans (walkA3 _ R) ?_
    rw [rp_succ', List.append_assoc]
    exact ih _

/-- The glider crosses `k` blanks, adding `a^k` to its trail. -/
theorem cross (k : Nat) (u : List (Fin 2)) (Y : List Bool) :
    Rch (G (zeros k ++ u) (flat Y)) (G u (flat (List.replicate k false ++ Y))) := by
  induction k generalizing Y with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    refine rch_trans (glide (zeros k ++ u) (flat Y)) ?_
    refine rch_trans (ih (false :: Y)) ?_
    rw [List.replicate_succ', List.append_assoc]
    exact ⟨0, rfl⟩

/-- The glider passes a run of `3m` and the blank before it, adding `a b^m`. -/
theorem pass (m : Nat) (u : List (Fin 2)) (Y : List Bool) (h : hd0 u = O) :
    Rch (G (ones (3 * m) ++ u) (flat Y)) (G u.tail (flat (false :: (List.replicate m true ++ Y)))) := by
  refine rch_trans (walkC m u _) ?_
  rw [rp_IOI]
  show Rch (.running sC ⟨u.tail, hd0 u, _⟩) _
  rw [h]
  refine rch_trans (glide _ _) ?_
  show Rch _ (G u.tail (I :: flat (List.replicate m true ++ Y)))
  rw [flat_append, flat_trues]
  exact ⟨0, rfl⟩

/-- A run of `3m + 1` halts the glider. -/
theorem haltRun (m : Nat) (u : List (Fin 2)) (R : List (Fin 2)) (h : hd0 u = O) :
    Halts machine (Cr (ones (3 * m + 1) ++ u) R) := by
  rw [ones_snoc]
  exact (walkC m (I :: u) R).halts_of (haltC u _ h)

/-- A run of `3j + 2` bounces the glider into the D-sweep, which reads the bounce's
    `(110)^(j+1)` and then the trail. -/
theorem bounce (j : Nat) (u : List (Fin 2)) (Y : List Bool) (h : hd0 u = O) :
    Rch (G (ones (3 * j + 2) ++ u) (flat Y))
      (Dc (I :: I :: u.tail) (flat (List.replicate (j + 1) true ++ Y))) := by
  rw [show 3 * j + 2 = 3 * j + 1 + 1 from rfl, ones_snoc, ones_snoc]
  refine rch_trans (walkC j (I :: I :: u) _) ?_
  refine rch_trans (bounceEnd u _ h) ?_
  rw [rp_IOI]
  show Rch _ (Dc _ (I :: I :: O :: flat (List.replicate j true ++ Y)))
  rw [flat_append, flat_trues]
  exact ⟨0, rfl⟩

/-- The sweep over a trail. -/
theorem sweep (ps : List Bool) (l v : List (Fin 2)) : Rch (Dc l (flat ps ++ v)) (Dc (sw ps l) v) := by
  induction ps generalizing l with
  | nil => exact ⟨0, rfl⟩
  | cons p ps ih =>
    cases p with
    | false => exact rch_trans (sweepA l _) (ih _)
    | true => exact rch_trans (sweepB l _) (ih _)

/-- At the right blank, with blanks two cells back: the rewrite and the turn give the next
    glider, on the first of the two cells. -/
theorem endTurn (l : List (Fin 2)) : Rch (Dc (O :: O :: l) []) (G (I :: l) [I]) :=
  rch_trans (rewrite00 l []) (turn10 (I :: l) [])

/-! ## The closed set -/

theorem classL_zeros (k : Nat) : machineClosed.classL (zeros k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show machineClosed.dL (machineClosed.classL (zeros k)) 0 = 0
    rw [ih]
    rfl

/-- The glider with only blanks to its left is in the closed set (`C:[0]10.*`). -/
theorem glider_settles (k : Nat) (Y : List (Fin 2)) : Settles (G (zeros k) Y) := by
  refine ⟨0, ?_⟩
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hr : machineClosed.classR Y < 5 := machineClosed.classR_lt hR hdR Y
  have key : ∀ b : Fin 5,
      machineClosed.nonhalt 0 2 0 (machineClosed.dR (machineClosed.dR b.val 0) 1) = true := by
    decide +kernel
  have hk : hd0 (zeros k) = O := by cases k <;> rfl
  show machineClosed.nonhalt (machineClosed.classL (zeros k).tail) 2 (hd0 (zeros k)).val
    (machineClosed.dR (machineClosed.dR (machineClosed.classR Y) 0) 1) = true
  rw [hk, show (zeros k).tail = zeros (k - 1) by cases k <;> rfl, classL_zeros]
  exact key ⟨_, hr⟩

/-! ## Passing a list of runs -/

/-- Runs of `3m` with `g` blanks after each (outward), as pairs `(m, g)`. -/
def wrd3 : List (Nat × Nat) → List (Fin 2)
  | [] => []
  | (m, g) :: ps => ones (3 * m) ++ (zeros g ++ wrd3 ps)

theorem wrd3_cons_append (m g : Nat) (ps : List (Nat × Nat)) (v : List (Fin 2)) :
    wrd3 ((m, g) :: ps) ++ v = ones (3 * m) ++ (zeros g ++ (wrd3 ps ++ v)) := by
  simp only [wrd3, List.append_assoc]

/-- The trail after passing them. -/
def tr : List (Nat × Nat) → List Bool → List Bool
  | [], Y => Y
  | (m, g) :: ps, Y => tr ps (List.replicate g false ++ (List.replicate m true ++ Y))

/-- What the sweep leaves of their part of the trail. -/
def swo : List (Nat × Nat) → List (Fin 2) → List (Fin 2)
  | [], l => l
  | (m, g) :: ps, l => rp [O, I, I] m ++ (zeros g ++ swo ps l)

theorem sw_tr (ps : List (Nat × Nat)) (Y : List Bool) (l : List (Fin 2)) :
    sw (tr ps Y) l = sw Y (swo ps l) := by
  induction ps generalizing Y with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨m, g⟩ := p
    show sw (tr ps _) l = _
    rw [ih, sw_append, sw_append, sw_falses, sw_trues]
    rfl

theorem glidePass (ps : List (Nat × Nat)) (hps : ∀ p ∈ ps, 1 ≤ p.2) (v : List (Fin 2))
    (Y : List Bool) : Rch (G (wrd3 ps ++ v) (flat Y)) (G v (flat (tr ps Y))) := by
  induction ps generalizing Y with
  | nil => exact ⟨0, rfl⟩
  | cons p ps ih =>
    obtain ⟨m, g⟩ := p
    have hg : 1 ≤ g := hps _ (List.mem_cons_self ..)
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have e : wrd3 ((m, g + 1) :: ps) ++ v = ones (3 * m) ++ (O :: (zeros g ++ (wrd3 ps ++ v))) := by
      show (ones (3 * m) ++ (zeros (g + 1) ++ wrd3 ps)) ++ v = _
      rw [List.append_assoc, List.append_assoc]
      rfl
    rw [e]
    refine rch_trans (pass m _ Y rfl) ?_
    refine rch_trans (cross g _ _) ?_
    have e2 : List.replicate g false ++ (false :: (List.replicate m true ++ Y))
        = List.replicate (g + 1) false ++ (List.replicate m true ++ Y) := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [e2]
    exact ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) _

/-- One cycle: pass runs, bounce on a `3j + 2`, sweep back to the right blank. -/
theorem cycle (ps : List (Nat × Nat)) (hps : ∀ p ∈ ps, 1 ≤ p.2) (j : Nat) (u : List (Fin 2))
    (hu : hd0 u = O) (Y : List Bool) :
    Rch (G (wrd3 ps ++ (ones (3 * j + 2) ++ u)) (flat Y))
      (Dc (sw Y (swo ps (rp [O, I, I] (j + 1) ++ I :: I :: u.tail))) []) := by
  refine rch_trans (glidePass ps hps _ Y) ?_
  refine rch_trans (bounce j u _ hu) ?_
  have := sweep (List.replicate (j + 1) true ++ tr ps Y) (I :: I :: u.tail) []
  rw [List.append_nil, sw_append, sw_trues, sw_tr] at this
  exact this

theorem cycleHalt (ps : List (Nat × Nat)) (hps : ∀ p ∈ ps, 1 ≤ p.2) (j : Nat) (u : List (Fin 2))
    (hu : hd0 u = O) (Y : List Bool) :
    Halts machine (G (wrd3 ps ++ (ones (3 * j + 1) ++ u)) (flat Y)) :=
  (glidePass ps hps _ Y).halts_of (haltRun j u _ hu)

theorem cycleClosed (ps : List (Nat × Nat)) (hps : ∀ p ∈ ps, 1 ≤ p.2) (m z : Nat) (Y : List Bool) :
    Settles (G (wrd3 ps ++ (ones (3 * m) ++ zeros z)) (flat Y)) := by
  refine settles_of_rch (glidePass ps hps _ Y) ?_
  refine settles_of_rch (pass m (zeros z) _ (by cases z <;> rfl)) ?_
  rw [show (zeros z).tail = zeros (z - 1) by cases z <;> rfl]
  exact glider_settles _ _

/-- The standard cycle: the accumulator `111`, `a ≥ 1` blanks, runs of `3m`, a bounce. The
    trail's first two pieces are `a b`, so the sweep ends on `0 0` and the next glider is
    standard again. -/
theorem stdCycle (a : Nat) (ha : 1 ≤ a) (ps : List (Nat × Nat)) (hps : ∀ p ∈ ps, 1 ≤ p.2)
    (j : Nat) (u : List (Fin 2)) (hu : hd0 u = O) :
    Rch (G (ones 3 ++ (zeros a ++ (wrd3 ps ++ (ones (3 * j + 2) ++ u)))) [I])
      (G (ones 3 ++ (zeros a ++ swo ps (rp [O, I, I] (j + 1) ++ I :: I :: u.tail))) [I]) := by
  have hps' : ∀ p ∈ (1, a) :: ps, 1 ≤ p.2 := by
    intro p hp
    cases hp with
    | head => exact ha
    | tail _ hp => exact hps p hp
  have := cycle ((1, a) :: ps) hps' j u hu [false]
  rw [wrd3_cons_append] at this
  exact rch_trans this (endTurn (I :: I :: (zeros a ++ swo ps _)))

theorem stdHalt (a : Nat) (ha : 1 ≤ a) (ps : List (Nat × Nat)) (hps : ∀ p ∈ ps, 1 ≤ p.2)
    (j : Nat) (u : List (Fin 2)) (hu : hd0 u = O) :
    Halts machine (G (ones 3 ++ (zeros a ++ (wrd3 ps ++ (ones (3 * j + 1) ++ u)))) [I]) := by
  have hps' : ∀ p ∈ (1, a) :: ps, 1 ≤ p.2 := by
    intro p hp
    cases hp with
    | head => exact ha
    | tail _ hp => exact hps p hp
  have := cycleHalt ((1, a) :: ps) hps' j u hu [false]
  rw [wrd3_cons_append] at this
  exact this

theorem stdClosed (a : Nat) (ha : 1 ≤ a) (ps : List (Nat × Nat)) (hps : ∀ p ∈ ps, 1 ≤ p.2)
    (m z : Nat) : Settles (G (ones 3 ++ (zeros a ++ (wrd3 ps ++ (ones (3 * m) ++ zeros z)))) [I]) := by
  have hps' : ∀ p ∈ (1, a) :: ps, 1 ≤ p.2 := by
    intro p hp
    cases hp with
    | head => exact ha
    | tail _ hp => exact hps p hp
  have := cycleClosed ((1, a) :: ps) hps' m z [false]
  rw [wrd3_cons_append] at this
  exact this

/-! ## The abstract machine

Read leftward from the accumulator, a standard glider's tape is a region of tokens, an
optional lone `2` (`L`), the top and the prefix as runs (`TP`, each run with the blanks to
its left), and `z` explicit blanks at the far end. The tokens, each with the blanks to its
left: `z` = `11011` (a digit 0), `o` = `111111` (a digit 1), `w` = `11` (a lone 2 after at
least two blanks), `b` = `1111` (a blocker). -/

inductive Tok
  | z | o | w | b
  deriving DecidableEq

def tokW : Tok → List (Fin 2)
  | .z => [I, I, O, I, I]
  | .o => ones 6
  | .w => [I, I]
  | .b => ones 4

/-- Tokens, nearest first, each followed (outward) by its blanks, then `l`. -/
def encR : List (Tok × Nat) → List (Fin 2) → List (Fin 2)
  | [], l => l
  | (k, g) :: R, l => tokW k ++ (zeros g ++ encR R l)

/-- Runs `(r, g)`, nearest first, each followed (outward) by its `g` blanks, then `l`. -/
def wrdT : List (Nat × Nat) → List (Fin 2) → List (Fin 2)
  | [], l => l
  | (r, g) :: rs, l => ones r ++ (zeros g ++ wrdT rs l)

/-- `L`: a lone `2` one cell before the top. -/
def lp : Bool → List (Fin 2) → List (Fin 2)
  | true, l => I :: I :: O :: l
  | false, l => l

structure St where
  a : Nat
  R : List (Tok × Nat)
  L : Bool
  TP : List (Nat × Nat)
  z : Nat

/-- The glider's tape, read leftward from the glider. -/
def realW (S : St) : List (Fin 2) :=
  ones 3 ++ (zeros S.a ++ encR S.R (lp S.L (wrdT S.TP (zeros S.z))))

/-- The runs of `TP`: positive, each but the last with a blank after it, the last with none. -/
def Canon : List (Nat × Nat) → Prop
  | [] => False
  | [(r, g)] => 1 ≤ r ∧ g = 0
  | (r, g) :: p :: rest => 1 ≤ r ∧ 1 ≤ g ∧ Canon (p :: rest)

structure WF (S : St) : Prop where
  ha : 1 ≤ S.a
  hR : ∀ t ∈ S.R, 1 ≤ t.2 ∧ (t.1 = .w → 2 ≤ t.2)
  hTP : Canon S.TP

/-! ### Words of the abstract machine -/

theorem encR_append (R₁ R₂ : List (Tok × Nat)) (l : List (Fin 2)) :
    encR (R₁ ++ R₂) l = encR R₁ (encR R₂ l) := by
  induction R₁ with
  | nil => rfl
  | cons t R₁ ih => obtain ⟨k, g⟩ := t; simp only [List.cons_append, encR, ih]

theorem wrdT_append (P₁ P₂ : List (Nat × Nat)) (l : List (Fin 2)) :
    wrdT (P₁ ++ P₂) l = wrdT P₁ (wrdT P₂ l) := by
  induction P₁ with
  | nil => rfl
  | cons t P₁ ih => obtain ⟨r, g⟩ := t; simp only [List.cons_append, wrdT, ih]

theorem wrd3_append (ps qs : List (Nat × Nat)) (l : List (Fin 2)) :
    wrd3 (ps ++ qs) ++ l = wrd3 ps ++ (wrd3 qs ++ l) := by
  induction ps with
  | nil => rfl
  | cons t ps ih => obtain ⟨m, g⟩ := t; simp only [List.cons_append, wrd3_cons_append, ih]

/-- A region of `o`s is a list of runs of `6` for the glider to pass. -/
def opairs (R : List (Tok × Nat)) : List (Nat × Nat) := R.map (fun t => (2, t.2))

theorem encR_os (R : List (Tok × Nat)) (h : ∀ t ∈ R, t.1 = .o) (l : List (Fin 2)) :
    encR R l = wrd3 (opairs R) ++ l := by
  induction R with
  | nil => rfl
  | cons t R ih =>
    obtain ⟨k, g⟩ := t
    have hk : k = .o := h _ (List.mem_cons_self ..)
    subst hk
    show ones 6 ++ (zeros g ++ encR R l) = wrd3 ((2, g) :: opairs R) ++ l
    rw [wrd3_cons_append, ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

/-- Runs of `3m`, as the glider passes them. -/
def tpairs (P : List (Nat × Nat)) : List (Nat × Nat) := P.map (fun p => (p.1 / 3, p.2))

theorem wrdT_passed (P : List (Nat × Nat)) (h : ∀ p ∈ P, p.1 % 3 = 0) (l : List (Fin 2)) :
    wrdT P l = wrd3 (tpairs P) ++ l := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    obtain ⟨r, g⟩ := p
    have hr : r % 3 = 0 := h _ (List.mem_cons_self ..)
    show ones r ++ (zeros g ++ wrdT P l) = wrd3 ((r / 3, g) :: tpairs P) ++ l
    rw [wrd3_cons_append, ih (fun t ht => h t (List.mem_cons_of_mem _ ht)),
      show 3 * (r / 3) = r by omega]

/-- The tokens a passed run of `3m` leaves, nearest first: `0` digits, then a `0` digit or
    a lone `2` with the run's blanks and one more. -/
def blockTok : Nat → Nat → List (Tok × Nat)
  | 0, _ => []
  | 1, g => [(.w, g + 1)]
  | 2, g => [(.z, g + 1)]
  | m + 3, g => (.z, 1) :: blockTok (m + 1) g

def blocks : List (Nat × Nat) → List (Tok × Nat)
  | [] => []
  | (m, g) :: ps => blockTok m g ++ blocks ps

theorem blockShift : ∀ (m : Nat), 1 ≤ m → ∀ (g : Nat) (l : List (Fin 2)),
    rp [O, I, I] m ++ (zeros g ++ (O :: l)) = O :: encR (blockTok m g) l
  | 1, _, g, l => by
    show O :: I :: I :: (zeros g ++ O :: l) = O :: I :: I :: (zeros (g + 1) ++ l)
    rw [zeros_snoc]
  | 2, _, g, l => by
    show O :: I :: I :: O :: I :: I :: (zeros g ++ O :: l)
      = O :: I :: I :: O :: I :: I :: (zeros (g + 1) ++ l)
    rw [zeros_snoc]
  | m + 3, _, g, l => by
    have ih := blockShift (m + 1) (by omega) g l
    show O :: I :: I :: (rp [O, I, I] (m + 2) ++ (zeros g ++ (O :: l)))
      = O :: I :: I :: O :: I :: I :: (zeros 1 ++ encR (blockTok (m + 1) g) l)
    rw [show m + 2 = (m + 1) + 1 from rfl]
    show O :: I :: I :: ((O :: I :: I :: rp [O, I, I] (m + 1)) ++ (zeros g ++ (O :: l))) = _
    rw [List.cons_append, List.cons_append, List.cons_append, ih]
    rfl

theorem swoShift (ps : List (Nat × Nat)) (h : ∀ p ∈ ps, 1 ≤ p.1) (l : List (Fin 2)) :
    swo ps (O :: l) = O :: encR (blocks ps) l := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨m, g⟩ := p
    show rp [O, I, I] m ++ (zeros g ++ swo ps (O :: l)) = O :: encR (blockTok m g ++ blocks ps) l
    rw [ih (fun q hq => h q (List.mem_cons_of_mem _ hq)), encR_append,
      blockShift m (h _ (List.mem_cons_self ..))]

theorem blocks_opairs (R : List (Tok × Nat)) :
    blocks (opairs R) = R.map (fun t => (Tok.z, t.2 + 1)) := by
  induction R with
  | nil => rfl
  | cons t R ih => show blockTok 2 t.2 ++ blocks (opairs R) = _; rw [ih]; rfl

theorem blocks_append (ps qs : List (Nat × Nat)) : blocks (ps ++ qs) = blocks ps ++ blocks qs := by
  induction ps with
  | nil => rfl
  | cons p ps ih => obtain ⟨m, g⟩ := p; simp only [List.cons_append, blocks, ih, List.append_assoc]

/-- The `j` 2s the bounce leaves next to the new top: `0` digits, and `L` if `j` is odd. -/
theorem jblock (i : Nat) (Y : List (Fin 2)) :
    rp [I, I, O] (2 * i) ++ Y = encR (List.replicate i (.z, 1)) Y ∧
    rp [I, I, O] (2 * i + 1) ++ Y = encR (List.replicate i (.z, 1)) (I :: I :: O :: Y) := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    refine ⟨?_, ?_⟩
    · rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
      show [I, I, O] ++ ([I, I, O] ++ rp [I, I, O] (2 * i)) ++ Y
        = [I, I, O, I, I] ++ (zeros 1 ++ encR (List.replicate i (.z, 1)) Y)
      rw [← ih.1]
      simp only [List.cons_append, List.nil_append]
      rfl
    · rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by omega]
      show [I, I, O] ++ ([I, I, O] ++ rp [I, I, O] (2 * i + 1)) ++ Y
        = [I, I, O, I, I] ++ (zeros 1 ++ encR (List.replicate i (.z, 1)) (I :: I :: O :: Y))
      rw [← ih.2]
      simp only [List.cons_append, List.nil_append]
      rfl

/-! ### The measure -/

/-- `κ` when the top is the first run. -/
def phi (T : Nat) : Bool → Nat
  | true => if T % 3 = 1 then 2 + 2 * ((T + 2) / 3 % 2) else 1
  | false => if T % 3 = 2 then 1 + 2 * ((T - 2) / 3 % 2) else 0

def kapL (L : Bool) : List (Nat × Nat) → Nat
  | [] => 0
  | [(T, _)] => phi T L
  | (_, g) :: _ :: _ => 2 * g + (if L then 1 else 0)

/-- The complement digit of a token: `1` for the digits `0` (`z`, `w`), `0` for `o`, `b`. -/
def cd : Tok → Nat
  | .z => 1
  | .w => 1
  | .o => 0
  | .b => 0

/-- The counter's complement, least significant digit first. -/
def comp : List (Tok × Nat) → Nat
  | [] => 0
  | (k, _) :: R => cd k + 2 * comp R

def mu (S : St) : Nat × Nat × Nat := (S.TP.length, kapL S.L S.TP, comp S.R)

def Lt3 (x y : Nat × Nat × Nat) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧ x.2.2 < y.2.2)))

theorem lexInd {α : Type} (μ : α → Nat × Nat × Nat) (P : α → Prop)
    (h : ∀ x, (∀ y, Lt3 (μ y) (μ x) → P y) → P x) (x : α) : P x := by
  suffices key : ∀ n₁ n₂ n₃ x, μ x = (n₁, n₂, n₃) → P x from key _ _ _ x rfl
  intro n₁
  induction n₁ using Nat.strongRecOn with
  | _ n₁ ih₁ =>
    intro n₂
    induction n₂ using Nat.strongRecOn with
    | _ n₂ ih₂ =>
      intro n₃
      induction n₃ using Nat.strongRecOn with
      | _ n₃ ih₃ =>
        intro x hx
        apply h x
        intro y hy
        rw [hx] at hy
        generalize hμ : μ y = t at hy
        obtain ⟨m₁, m₂, m₃⟩ := t
        rcases hy with h₁ | ⟨h₁, h₂ | ⟨h₂, h₃⟩⟩
        · exact ih₁ m₁ h₁ m₂ m₃ y hμ
        · simp only at h₁ h₂
          subst h₁
          exact ih₂ m₂ h₂ m₃ y hμ
        · simp only at h₁ h₂ h₃
          subst h₁ h₂
          exact ih₃ m₃ h₃ y hμ

/-- The `o`s right of the carry's stop become `z`s: the complement falls if it falls at the
    stop. -/
theorem comp_carry (os : List (Tok × Nat)) (hos : ∀ t ∈ os, t.1 = .o) (X X' : List (Tok × Nat))
    (h : comp X' < comp X) : comp (os.map (fun t => (Tok.z, t.2 + 1)) ++ X') < comp (os ++ X) := by
  induction os with
  | nil => exact h
  | cons t os ih =>
    obtain ⟨k, g⟩ := t
    have hk : k = .o := hos _ (List.mem_cons_self ..)
    subst hk
    have := ih (fun t ht => hos t (List.mem_cons_of_mem _ ht))
    show cd .z + 2 * comp (os.map (fun t => (Tok.z, t.2 + 1)) ++ X') < cd .o + 2 * comp (os ++ X)
    simp only [cd]
    omega

/-! ### Splitting the region and the top -/

theorem splitR : ∀ R : List (Tok × Nat), (∀ t ∈ R, t.1 = .o) ∨
    ∃ os k g R', R = os ++ (k, g) :: R' ∧ (∀ t ∈ os, t.1 = .o) ∧ k ≠ .o
  | [] => .inl (fun _ h => nomatch h)
  | (k, g) :: R => by
    by_cases hk : k = .o
    · rcases splitR R with h | ⟨os, k', g', R', e, hos, hk'⟩
      · left
        intro t ht
        cases ht with
        | head => exact hk
        | tail _ ht => exact h t ht
      · right
        refine ⟨(k, g) :: os, k', g', R', by rw [e]; rfl, ?_, hk'⟩
        intro t ht
        cases ht with
        | head => exact hk
        | tail _ ht => exact hos t ht
    · refine .inr ⟨[], k, g, R, rfl, ?_, hk⟩
      intro t ht
      cases ht

theorem splitTP : ∀ P : List (Nat × Nat), (∀ p ∈ P, p.1 % 3 = 0) ∨
    ∃ ps r g rest, P = ps ++ (r, g) :: rest ∧ (∀ p ∈ ps, p.1 % 3 = 0) ∧ r % 3 ≠ 0
  | [] => .inl (fun _ h => nomatch h)
  | (r, g) :: P => by
    by_cases hr : r % 3 = 0
    · rcases splitTP P with h | ⟨ps, r', g', rest, e, hps, hr'⟩
      · left
        intro t ht
        cases ht with
        | head => exact hr
        | tail _ ht => exact h t ht
      · right
        refine ⟨(r, g) :: ps, r', g', rest, by rw [e]; rfl, ?_, hr'⟩
        intro t ht
        cases ht with
        | head => exact hr
        | tail _ ht => exact hps t ht
    · refine .inr ⟨[], r, g, P, rfl, ?_, hr⟩
      intro t ht
      cases ht

/-! ### The three transitions -/

/-- The induction hypothesis: every state of lower measure settles. -/
def IH (S : St) : Prop := ∀ S', WF S' → Lt3 (mu S') (mu S) → Settles (G (realW S') [I])

theorem mem_opairs {R : List (Tok × Nat)} (h : ∀ t ∈ R, 1 ≤ t.2) : ∀ p ∈ opairs R, 1 ≤ p.2 := by
  intro p hp
  simp only [opairs, List.mem_map] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  exact h t ht

theorem mem_opairs_m {R : List (Tok × Nat)} : ∀ p ∈ opairs R, 1 ≤ p.1 := by
  intro p hp
  simp only [opairs, List.mem_map] at hp
  obtain ⟨t, _, rfl⟩ := hp
  show 1 ≤ 2
  omega

theorem settle_next {S : St} {w : List (Fin 2)} (S' : St) (h : Rch (G (realW S) [I]) (G w [I]))
    (hw : w = realW S') (hS' : WF S') (hlt : Lt3 (mu S') (mu S)) (ih : IH S) :
    Settles (G (realW S) [I]) := by
  subst hw
  exact settles_of_rch h (ih S' hS' hlt)

theorem zeros_tail (g : Nat) (Y : List (Fin 2)) (hg : 1 ≤ g) :
    (zeros g ++ Y).tail = zeros (g - 1) ++ Y := by
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  rfl

theorem hd0_zeros (g : Nat) (Y : List (Fin 2)) (hg : 1 ≤ g) : hd0 (zeros g ++ Y) = O := by
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  rfl

/-- Transition 1, a region step: the rightmost token that is not an `o`. -/
theorem regionStep (S : St) (hS : WF S) (os : List (Tok × Nat)) (k : Tok) (g : Nat)
    (R' : List (Tok × Nat)) (e : S.R = os ++ (k, g) :: R') (hos : ∀ t ∈ os, t.1 = .o)
    (hk : k ≠ .o) (ih : IH S) : Settles (G (realW S) [I]) := by
  have hR := hS.hR
  rw [e] at hR
  have hkg := hR (k, g) (List.mem_append_right _ (List.mem_cons_self ..))
  have hg : 1 ≤ g := hkg.1
  have hosg : ∀ t ∈ os, 1 ≤ t.2 := fun t ht => (hR t (List.mem_append_left _ ht)).1
  have hR' : ∀ t ∈ R', 1 ≤ t.2 ∧ (t.1 = .w → 2 ≤ t.2) :=
    fun t ht => hR t (List.mem_append_right _ (List.mem_cons_of_mem _ ht))
  have hps := mem_opairs hosg
  have eW : realW S = ones 3 ++ (zeros S.a ++ (wrd3 (opairs os) ++
      encR ((k, g) :: R') (lp S.L (wrdT S.TP (zeros S.z))))) := by
    rw [realW, e, encR_append, encR_os os hos]
  let zs := os.map (fun t => (Tok.z, t.2 + 1))
  have hzs : ∀ t ∈ zs, 1 ≤ t.2 ∧ (t.1 = .w → 2 ≤ t.2) := by
    intro t ht
    simp only [zs, List.mem_map] at ht
    obtain ⟨t', _, rfl⟩ := ht
    exact ⟨by omega, fun h => nomatch h⟩
  -- the new tape, in terms of the token the carry stops at
  have shift : ∀ (k' : Tok) (g' : Nat),
      ones 3 ++ (zeros S.a ++ swo (opairs os)
        (O :: encR ((k', g') :: R') (lp S.L (wrdT S.TP (zeros S.z)))))
        = realW { S with a := S.a + 1, R := zs ++ (k', g') :: R' } := by
    intro k' g'
    show _ = ones 3 ++ (zeros (S.a + 1) ++ encR (zs ++ (k', g') :: R') (lp S.L (wrdT S.TP (zeros S.z))))
    rw [swoShift _ mem_opairs_m, blocks_opairs, zeros_snoc, encR_append]
  have wf' : ∀ (k' : Tok) (g' : Nat), 1 ≤ g' → (k' = .w → 2 ≤ g') →
      WF { S with a := S.a + 1, R := zs ++ (k', g') :: R' } := by
    intro k' g' h1 h2
    refine ⟨by show 1 ≤ S.a + 1; omega, ?_, hS.hTP⟩
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact hzs t ht
    · cases ht with
      | head => exact ⟨h1, h2⟩
      | tail _ ht => exact hR' t ht
  have lt' : ∀ (k' : Tok) (g' : Nat), cd k' < cd k →
      Lt3 (mu { S with a := S.a + 1, R := zs ++ (k', g') :: R' }) (mu S) := by
    intro k' g' hc
    refine .inr ⟨rfl, .inr ⟨rfl, ?_⟩⟩
    show comp (zs ++ (k', g') :: R') < comp S.R
    rw [e]
    refine comp_carry os hos _ _ ?_
    show cd k' + 2 * comp R' < cd k + 2 * comp R'
    omega
  cases k with
  | o => exact absurd rfl hk
  | b =>
    rw [eW]
    exact settles_of_halts (stdHalt S.a hS.ha (opairs os) hps 1 (zeros g ++ _) (hd0_zeros g _ hg))
  | z =>
    have hc : Rch (G (realW S) [I]) (G (ones 3 ++ (zeros S.a ++ swo (opairs os)
        (O :: encR ((.o, g) :: R') (lp S.L (wrdT S.TP (zeros S.z)))))) [I]) := by
      rw [eW]
      exact stdCycle S.a hS.ha (opairs os) hps 0
        (O :: I :: I :: (zeros g ++ encR R' (lp S.L (wrdT S.TP (zeros S.z))))) rfl
    exact settle_next _ hc (shift .o g) (wf' .o g hg (fun h => nomatch h)) (lt' .o g (by decide)) ih
  | w =>
    have hg2 : 2 ≤ g := hkg.2 rfl
    have hc : Rch (G (realW S) [I]) (G (ones 3 ++ (zeros S.a ++ swo (opairs os)
        (O :: encR ((.b, g - 1) :: R') (lp S.L (wrdT S.TP (zeros S.z)))))) [I]) := by
      rw [eW]
      have := stdCycle S.a hS.ha (opairs os) hps 0
        (zeros g ++ encR R' (lp S.L (wrdT S.TP (zeros S.z)))) (hd0_zeros g _ hg)
      rw [zeros_tail g _ hg] at this
      exact this
    exact settle_next _ hc (shift .b (g - 1)) (wf' .b (g - 1) (by omega) (fun h => nomatch h))
      (lt' .b (g - 1) (by decide)) ih

theorem ones_four (T : Nat) (Y : List (Fin 2)) : I :: I :: I :: I :: (ones T ++ Y) = ones (T + 4) ++ Y := by
  rw [Nat.add_comm, ones_add]
  rfl

theorem canon_cons_add (r g k : Nat) (rest : List (Nat × Nat)) (h : Canon ((r, g) :: rest)) :
    Canon ((r + k, g) :: rest) := by
  cases rest with
  | nil => exact ⟨by have := h.1; omega, h.2⟩
  | cons p rest => exact ⟨by have := h.1; omega, h.2.1, h.2.2⟩

/-- Transition 2: the region is all `o`, and the lone `2` merges into the top. -/
theorem lStep (S : St) (hS : WF S) (hR : ∀ t ∈ S.R, t.1 = .o) (hL : S.L = true) (ih : IH S) :
    Settles (G (realW S) [I]) := by
  obtain ⟨T, gT, P, eTP⟩ : ∃ T gT P, S.TP = (T, gT) :: P := by
    have h := hS.hTP
    cases e : S.TP with
    | nil => rw [e] at h; exact absurd h id
    | cons p P => exact ⟨p.1, p.2, P, rfl⟩
  have hRg : ∀ t ∈ S.R, 1 ≤ t.2 := fun t ht => (hS.hR t ht).1
  let zs := S.R.map (fun t => (Tok.z, t.2 + 1))
  let S' : St := { a := S.a + 1, R := zs, L := false, TP := (T + 4, gT) :: P, z := S.z }
  have eW : realW S = ones 3 ++ (zeros S.a ++ (wrd3 (opairs S.R) ++ (ones (3 * 0 + 2) ++
      (O :: wrdT ((T, gT) :: P) (zeros S.z))))) := by
    rw [realW, encR_os S.R hR, hL, eTP]
    rfl
  have hc : Rch (G (realW S) [I]) (G (ones 3 ++ (zeros S.a ++ swo (opairs S.R)
      (O :: wrdT ((T + 4, gT) :: P) (zeros S.z)))) [I]) := by
    rw [eW]
    have := stdCycle S.a hS.ha (opairs S.R) (mem_opairs hRg) 0
      (O :: wrdT ((T, gT) :: P) (zeros S.z)) rfl
    have e2 : rp [O, I, I] (0 + 1) ++ I :: I :: (O :: wrdT ((T, gT) :: P) (zeros S.z)).tail
        = O :: wrdT ((T + 4, gT) :: P) (zeros S.z) := by
      show O :: I :: I :: I :: I :: (ones T ++ _) = O :: (ones (T + 4) ++ _)
      rw [ones_four]
    rw [e2] at this
    exact this
  have hw : ones 3 ++ (zeros S.a ++ swo (opairs S.R) (O :: wrdT ((T + 4, gT) :: P) (zeros S.z)))
      = realW S' := by
    show _ = ones 3 ++ (zeros (S.a + 1) ++ encR zs (wrdT ((T + 4, gT) :: P) (zeros S.z)))
    rw [swoShift _ mem_opairs_m, blocks_opairs, zeros_snoc]
  have hwf : WF S' := by
    refine ⟨by show 1 ≤ S.a + 1; omega, ?_, ?_⟩
    · intro t ht
      simp only [S', zs, List.mem_map] at ht
      obtain ⟨t', _, rfl⟩ := ht
      exact ⟨by omega, fun h => nomatch h⟩
    · have h := hS.hTP
      rw [eTP] at h
      exact canon_cons_add T gT 4 P h
  have hlt : Lt3 (mu S') (mu S) := by
    refine .inr ⟨by simp [mu, S', eTP], .inl ?_⟩
    show kapL false ((T + 4, gT) :: P) < kapL S.L S.TP
    rw [hL, eTP]
    cases P with
    | nil =>
      show phi (T + 4) false < phi T true
      simp only [phi]
      split <;> split <;> omega
    | cons p P => show 2 * gT + 0 < 2 * gT + 1; omega
  exact settle_next S' hc hw hwf hlt ih

/-! ### The carry into the top and the prefix -/

theorem canon_last : ∀ P : List (Nat × Nat), Canon P →
    ∃ init r, P = init ++ [(r, 0)] ∧ ∀ p ∈ init, 1 ≤ p.2
  | [], h => absurd h id
  | [(r, g)], h => ⟨[], r, by rw [h.2]; rfl, fun _ hp => nomatch hp⟩
  | (r, g) :: q :: rest, h => by
    obtain ⟨init, r', e, hi⟩ := canon_last (q :: rest) h.2.2
    refine ⟨(r, g) :: init, r', by rw [e]; rfl, ?_⟩
    intro p hp
    cases hp with
    | head => exact h.2.1
    | tail _ hp => exact hi p hp

theorem canon_split : ∀ (ps : List (Nat × Nat)) (r g : Nat) (rest : List (Nat × Nat)),
    Canon (ps ++ (r, g) :: rest) →
    (∀ p ∈ ps, 1 ≤ p.1 ∧ 1 ≤ p.2) ∧ 1 ≤ r ∧ ((rest = [] ∧ g = 0) ∨ (1 ≤ g ∧ Canon rest))
  | [], r, g, [], h => by
    have h' : 1 ≤ r ∧ g = 0 := h
    exact ⟨(fun _ hp => nomatch hp), h'.1, Or.inl ⟨rfl, h'.2⟩⟩
  | [], r, g, q :: rest, h => by
    have h' : 1 ≤ r ∧ 1 ≤ g ∧ Canon (q :: rest) := h
    exact ⟨(fun _ hp => nomatch hp), h'.1, Or.inr ⟨h'.2.1, h'.2.2⟩⟩
  | (r₀, g₀) :: ps, r, g, rest, h => by
    cases ps with
    | nil =>
      have h' : 1 ≤ r₀ ∧ 1 ≤ g₀ ∧ Canon ((r, g) :: rest) := h
      obtain ⟨a, b, c⟩ := canon_split [] r g rest h'.2.2
      refine ⟨?_, b, c⟩
      intro p hp
      cases hp with
      | head => exact ⟨h'.1, h'.2.1⟩
      | tail _ hp => exact a p hp
    | cons q ps =>
      have h' : 1 ≤ r₀ ∧ 1 ≤ g₀ ∧ Canon (q :: ps ++ (r, g) :: rest) := h
      obtain ⟨a, b, c⟩ := canon_split (q :: ps) r g rest h'.2.2
      refine ⟨?_, b, c⟩
      intro p hp
      cases hp with
      | head => exact ⟨h'.1, h'.2.1⟩
      | tail _ hp => exact a p hp

theorem blockTok_wf : ∀ (m g : Nat), 1 ≤ g → ∀ t ∈ blockTok m g, 1 ≤ t.2 ∧ (t.1 = .w → 2 ≤ t.2)
  | 0, _, _, _, ht => nomatch ht
  | 1, g, _, t, ht => by
    cases ht with
    | head => exact ⟨by omega, fun _ => by omega⟩
    | tail _ ht => nomatch ht
  | 2, g, _, t, ht => by
    cases ht with
    | head => exact ⟨by omega, fun h => nomatch h⟩
    | tail _ ht => nomatch ht
  | m + 3, g, hg, t, ht => by
    cases ht with
    | head => exact ⟨by omega, fun h => nomatch h⟩
    | tail _ ht => exact blockTok_wf (m + 1) g hg t ht

theorem blocks_wf : ∀ ps : List (Nat × Nat), (∀ p ∈ ps, 1 ≤ p.2) →
    ∀ t ∈ blocks ps, 1 ≤ t.2 ∧ (t.1 = .w → 2 ≤ t.2)
  | [], _, _, ht => nomatch ht
  | (m, g) :: ps, h, t, ht => by
    rcases List.mem_append.1 ht with ht | ht
    · exact blockTok_wf m g (h _ (List.mem_cons_self ..)) t ht
    · exact blocks_wf ps (fun p hp => h p (List.mem_cons_of_mem _ hp)) t ht

theorem jblock' (j : Nat) (Y : List (Fin 2)) :
    rp [I, I, O] j ++ Y = encR (List.replicate (j / 2) (.z, 1)) (lp (j % 2 == 1) Y) := by
  obtain ⟨i, rfl | rfl⟩ : ∃ i, j = 2 * i ∨ j = 2 * i + 1 := ⟨j / 2, by omega⟩
  · rw [show 2 * i / 2 = i by omega, show (2 * i % 2 == 1) = false by
      rw [show 2 * i % 2 = 0 by omega]; rfl]
    exact (jblock i Y).1
  · rw [show (2 * i + 1) / 2 = i by omega, show ((2 * i + 1) % 2 == 1) = true by
      rw [show (2 * i + 1) % 2 = 1 by omega]; rfl]
    exact (jblock i Y).2

theorem carryFinish (S : St) (ih : IH S) (A : List (Tok × Nat)) (L' : Bool)
    (TP' : List (Nat × Nat)) (z' : Nat)
    (hc : Rch (G (realW S) [I])
      (G (ones 3 ++ (zeros S.a ++ O :: encR A (lp L' (wrdT TP' (zeros z'))))) [I]))
    (hwf : WF ⟨S.a + 1, A, L', TP', z'⟩) (hlt : Lt3 (mu ⟨S.a + 1, A, L', TP', z'⟩) (mu S)) :
    Settles (G (realW S) [I]) :=
  settle_next _ hc (by show _ = ones 3 ++ (zeros (S.a + 1) ++ _); rw [zeros_snoc]) hwf hlt ih

theorem mem_tpairs {P : List (Nat × Nat)} (h3 : ∀ p ∈ P, p.1 % 3 = 0)
    (h : ∀ p ∈ P, 1 ≤ p.1 ∧ 1 ≤ p.2) : ∀ p ∈ tpairs P, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
  intro p hp
  simp only [tpairs, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have h1 := h q hq
  have h2 := h3 q hq
  exact ⟨by show 1 ≤ q.1 / 3; omega, h1.2⟩

theorem mem_tpairs_m {P : List (Nat × Nat)} (h3 : ∀ p ∈ P, p.1 % 3 = 0)
    (h : ∀ p ∈ P, 1 ≤ p.1 ∧ 1 ≤ p.2) : ∀ p ∈ tpairs P, 1 ≤ p.1 :=
  fun p hp => (mem_tpairs h3 h p hp).1

theorem zeros_tail' (z : Nat) : (zeros z).tail = zeros (z - 1) := by cases z <;> rfl

/-- Transition 3: the region is all `o`, no lone `2`; the carry runs into the top and the
    prefix. -/
theorem carryStep (S : St) (hS : WF S) (hR : ∀ t ∈ S.R, t.1 = .o) (hL : S.L = false)
    (ih : IH S) : Settles (G (realW S) [I]) := by
  have hRg : ∀ t ∈ S.R, 1 ≤ t.2 := fun t ht => (hS.hR t ht).1
  have hop := mem_opairs hRg
  have eW : realW S = ones 3 ++ (zeros S.a ++ (wrd3 (opairs S.R) ++ wrdT S.TP (zeros S.z))) := by
    rw [realW, encR_os S.R hR, hL]
    rfl
  rw [eW]
  rcases splitTP S.TP with h3 | ⟨ps, r, g, rest, eTP, hps3, hr⟩
  · -- every run is a multiple of three: the glider leaves for good
    obtain ⟨init, r, e, hi⟩ := canon_last S.TP hS.hTP
    have hall : ∀ p ∈ init, p.1 % 3 = 0 := fun p hp => h3 p (by rw [e]; exact List.mem_append_left _ hp)
    have hr3 : r % 3 = 0 := h3 (r, 0) (by rw [e]; exact List.mem_append_right _ (List.mem_cons_self ..))
    have hw : wrd3 (opairs S.R) ++ wrdT S.TP (zeros S.z)
        = wrd3 (opairs S.R ++ tpairs init) ++ (ones (3 * (r / 3)) ++ zeros S.z) := by
      rw [e, wrdT_append, wrdT_passed init hall, wrd3_append, show 3 * (r / 3) = r by omega]
      rfl
    rw [hw]
    refine stdClosed S.a hS.ha _ ?_ _ _
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hop p hp
    · simp only [tpairs, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact hi q hq
  · obtain ⟨hpsc, hr1, hrest⟩ := canon_split ps r g rest (eTP ▸ hS.hTP)
    let qs := opairs S.R ++ tpairs ps
    have hqs : ∀ p ∈ qs, 1 ≤ p.2 := by
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hop p hp
      · exact (mem_tpairs hps3 hpsc p hp).2
    have hqs1 : ∀ p ∈ qs, 1 ≤ p.1 := by
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact mem_opairs_m p hp
      · exact mem_tpairs_m hps3 hpsc p hp
    let u := zeros g ++ wrdT rest (zeros S.z)
    have hu : hd0 u = O := by
      rcases hrest with ⟨rfl, rfl⟩ | ⟨hg, _⟩
      · show hd0 (zeros S.z) = O
        cases S.z <;> rfl
      · exact hd0_zeros g _ hg
    have hw : ∀ j, r = 3 * j + 1 ∨ r = 3 * j + 2 →
        wrd3 (opairs S.R) ++ wrdT S.TP (zeros S.z) = wrd3 qs ++ (ones r ++ u) := by
      intro j _
      rw [eTP, wrdT_append, wrdT_passed ps hps3, wrd3_append]
      rfl
    obtain ⟨j, hj | hj⟩ : ∃ j, r = 3 * j + 1 ∨ r = 3 * j + 2 := ⟨r / 3, by omega⟩
    · -- a run of `3j+1`: the glider halts in it
      rw [hw j (.inl hj), hj]
      exact settles_of_halts (stdHalt S.a hS.ha qs hqs j u hu)
    · rw [hw j (.inr hj), hj]
      have hc := stdCycle S.a hS.ha qs hqs j u hu
      rw [rp_OII, swoShift qs hqs1, jblock', blocks_append, blocks_opairs] at hc
      let zs := S.R.map (fun t => (Tok.z, t.2 + 1))
      have hA : ∀ t ∈ zs ++ blocks (tpairs ps) ++ List.replicate (j / 2) (Tok.z, 1),
          1 ≤ t.2 ∧ (t.1 = .w → 2 ≤ t.2) := by
        intro t ht
        rcases List.mem_append.1 ht with ht | ht
        · rcases List.mem_append.1 ht with ht | ht
          · simp only [zs, List.mem_map] at ht
            obtain ⟨t', _, rfl⟩ := ht
            exact ⟨by omega, fun h => nomatch h⟩
          · exact blocks_wf _ (fun p hp => (mem_tpairs hps3 hpsc p hp).2) t ht
        · rw [List.mem_replicate] at ht
          rw [ht.2]
          exact ⟨by omega, fun h => nomatch h⟩
      have hlen : rest.length + 1 ≤ S.TP.length := by
        rw [eTP, List.length_append, List.length_cons]
        omega
      -- the step lands on the state with the new top `TP'` and far blanks `z'`
      have land : ∀ (TP' : List (Nat × Nat)) (z' : Nat),
          I :: I :: I :: I :: u.tail = wrdT TP' (zeros z') → Canon TP' →
          Lt3 (TP'.length, kapL (j % 2 == 1) TP',
              comp (zs ++ blocks (tpairs ps) ++ List.replicate (j / 2) (Tok.z, 1))) (mu S) →
          Settles (G (ones 3 ++ (zeros S.a ++ (wrd3 qs ++ (ones (3 * j + 2) ++ u)))) [I]) := by
        intro TP' z' e4 hc' hlt
        let S' : St := ⟨S.a + 1, zs ++ blocks (tpairs ps) ++ List.replicate (j / 2) (Tok.z, 1),
          j % 2 == 1, TP', z'⟩
        have hw' : ones 3 ++ (zeros S.a ++ O :: encR (zs ++ blocks (tpairs ps))
            (encR (List.replicate (j / 2) (Tok.z, 1))
              (lp (j % 2 == 1) (I :: I :: I :: I :: u.tail)))) = realW S' := by
          show _ = ones 3 ++ (zeros (S.a + 1) ++ encR (zs ++ blocks (tpairs ps) ++
            List.replicate (j / 2) (Tok.z, 1)) (lp (j % 2 == 1) (wrdT TP' (zeros z'))))
          rw [zeros_snoc, encR_append, encR_append, encR_append, ← e4]
        refine settles_of_rch (c' := G (realW S') [I]) ?_
          (ih S' ⟨by show 1 ≤ S.a + 1; omega, hA, hc'⟩ hlt)
        rw [← hw']
        exact hc
      have kap2 : kapL false ((r, g) :: rest) = phi r false ∨ rest ≠ [] := by
        cases rest with
        | nil => exact .inl rfl
        | cons _ _ => exact .inr (fun h => nomatch h)
      rcases hrest with ⟨rfl, rfl⟩ | ⟨hg, hcr⟩
      · -- the top was the last run: it becomes `1111`, a cell further out
        refine land [(4, 0)] (S.z - 1) ?_ ⟨by omega, rfl⟩ ?_
        · show I :: I :: I :: I :: (zeros S.z).tail = ones 4 ++ (zeros 0 ++ zeros (S.z - 1))
          rw [zeros_tail']
          rfl
        · rcases ps with _ | ⟨p0, ps⟩
          · refine .inr ⟨by rw [mu, eTP]; rfl, .inl ?_⟩
            show phi 4 (j % 2 == 1) < kapL S.L S.TP
            rw [hL, eTP]
            show phi 4 (j % 2 == 1) < phi r false
            have hk : phi r false = 1 + 2 * (j % 2) := by
              simp only [phi]
              rw [if_pos (by omega), show (r - 2) / 3 = j by omega]
            rw [hk]
            rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
            · rw [h0]; decide
            · rw [h1]; decide
          · refine .inl ?_
            show 1 < S.TP.length
            rw [eTP]
            simp only [List.cons_append, List.length_cons, List.length_append]
            omega
      · obtain ⟨⟨r', g'⟩, rest', rfl⟩ : ∃ q rest', rest = q :: rest' := by
          cases rest with
          | nil => exact absurd hcr id
          | cons q rest' => exact ⟨q, rest', rfl⟩
        by_cases hg1 : g = 1
        · -- one blank: the top merges with the next run
          subst hg1
          refine land ((r' + 4, g') :: rest') S.z ?_ (canon_cons_add r' g' 4 rest' hcr) ?_
          · exact ones_four r' _
          · refine .inl ?_
            show rest'.length + 1 < S.TP.length
            have : rest'.length + 1 + 1 ≤ S.TP.length := hlen
            omega
        · -- more blanks: a new top `1111` one cell further out
          refine land ((4, g - 1) :: (r', g') :: rest') S.z ?_ ⟨by omega, by omega, hcr⟩ ?_
          · show I :: I :: I :: I :: (zeros g ++ wrdT ((r', g') :: rest') (zeros S.z)).tail = _
            rw [zeros_tail g _ hg]
            rfl
          · rcases ps with _ | ⟨p0, ps⟩
            · refine .inr ⟨by rw [mu, eTP]; rfl, .inl ?_⟩
              show kapL (j % 2 == 1) ((4, g - 1) :: (r', g') :: rest') < kapL S.L S.TP
              rw [hL, eTP]
              show 2 * (g - 1) + (if (j % 2 == 1) = true then 1 else 0) < 2 * g + 0
              split <;> omega
            · refine .inl ?_
              show rest'.length + 1 + 1 < S.TP.length
              rw [eTP]
              simp only [List.cons_append, List.length_cons, List.length_append]
              omega

/-! ### Every well-formed state settles -/

theorem main (S : St) (hS : WF S) : Settles (G (realW S) [I]) := by
  refine lexInd mu (fun S => WF S → Settles (G (realW S) [I])) ?_ S hS
  intro S ih hS
  have ih' : IH S := fun S' hS' hlt => ih S' hlt hS'
  rcases splitR S.R with hR | ⟨os, k, g, R', e, hos, hk⟩
  · cases hL : S.L
    · exact carryStep S hS hR hL ih'
    · exact lStep S hS hR hL ih'
  · exact regionStep S hS os k g R' e hos hk ih'

/-- Any tape is blanks, then runs (each but the last followed by blanks), then blanks. -/
theorem decomp : ∀ v : List (Fin 2), (∃ z, v = zeros z) ∨
    ∃ a TP z, v = zeros a ++ wrdT TP (zeros z) ∧ Canon TP
  | [] => .inl ⟨0, rfl⟩
  | x :: v => by
    rcases decomp v with ⟨z, rfl⟩ | ⟨a, TP, z, rfl, hc⟩
    · match x with
      | ⟨0, _⟩ => exact .inl ⟨z + 1, rfl⟩
      | ⟨1, _⟩ => exact .inr ⟨0, [(1, 0)], z, rfl, ⟨by omega, rfl⟩⟩
    · match x with
      | ⟨0, _⟩ => exact .inr ⟨a + 1, TP, z, rfl, hc⟩
      | ⟨1, _⟩ =>
        cases a with
        | zero =>
          obtain ⟨⟨r, g⟩, rest, rfl⟩ : ∃ q rest, TP = q :: rest := by
            cases TP with
            | nil => exact absurd hc id
            | cons q rest => exact ⟨q, rest, rfl⟩
          exact .inr ⟨0, (r + 1, g) :: rest, z, rfl, canon_cons_add r g 1 rest hc⟩
        | succ a =>
          obtain ⟨q, rest, rfl⟩ : ∃ q rest, TP = q :: rest := by
            cases TP with
            | nil => exact absurd hc id
            | cons q rest => exact ⟨q, rest, rfl⟩
          exact .inr ⟨0, (1, a + 1) :: q :: rest, z, rfl, ⟨by omega, by omega, hc⟩⟩

/-- A glider in standard form, the accumulator `111` next to it, settles. -/
theorem stdSettles (v : List (Fin 2)) (hv : hd0 v = O) : Settles (G (ones 3 ++ v) [I]) := by
  rcases decomp v with ⟨z, rfl⟩ | ⟨a, TP, z, rfl, hc⟩
  · exact cycleClosed [] (fun _ h => nomatch h) 1 z [false]
  · cases a with
    | zero =>
      obtain ⟨⟨r, g⟩, rest, rfl⟩ : ∃ q rest, TP = q :: rest := by
        cases TP with
        | nil => exact absurd hc id
        | cons q rest => exact ⟨q, rest, rfl⟩
      have hr : 1 ≤ r := by cases rest <;> exact hc.1
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      exact absurd hv (fun h => nomatch h)
    | succ a =>
      exact main ⟨a + 1, [], false, TP, z⟩ ⟨by show 1 ≤ a + 1; omega, (fun _ h => nomatch h), hc⟩

/-! ## From the frontier to the standard form -/

theorem settles_congr {c c' : Config 4 2} (h : Config.Same c c') : Settles c ↔ Settles c' :=
  Rank.reaches_settled_congr (Mitm.wellFormed_of_check machineClosed_check) machine h

/-- Blanks at the far end of the trail change nothing. -/
theorem settles_G_zeros (w Y : List (Fin 2)) (j : Nat) (h : Settles (G w Y)) :
    Settles (G w (Y ++ zeros j)) := by
  refine (settles_congr (c' := G w Y) ?_).2 h
  show sC = sC ∧ Tape.Same ⟨w.tail, hd0 w, I :: O :: (Y ++ zeros j)⟩ ⟨w.tail, hd0 w, I :: O :: Y⟩
  exact ⟨rfl, rfl, SameCells.refl _, sameCells_append_replicate (I :: O :: Y) j⟩

theorem hd0_zeros' (j : Nat) : hd0 (zeros j) = O := by cases j <;> rfl

theorem hd0_sw (Y : List Bool) (l : List (Fin 2)) : hd0 (sw Y (O :: l)) = O := by
  induction Y generalizing l with
  | nil => rfl
  | cons p Y ih => cases p <;> exact ih _

/-- Every half-tape is a run, then a blank or nothing. -/
theorem runSplit : ∀ w : List (Fin 2), ∃ r u, w = ones r ++ u ∧ hd0 u = O
  | [] => ⟨0, [], rfl, rfl⟩
  | x :: w => by
    match x with
    | ⟨0, _⟩ => exact ⟨0, _, rfl, rfl⟩
    | ⟨1, _⟩ =>
      obtain ⟨r, u, rfl, hu⟩ := runSplit w
      exact ⟨r + 1, u, rfl, hu⟩

/-- A glider whose trail ends in `x a` settles. On its bounce the sweep ends on `0 0` and the
    next glider is on `1 1 1` (`x = b`: standard) or on a lone `1` (`x = a`: it halts). -/
theorem trailSettles (x : Bool) : ∀ (n : Nat) (w : List (Fin 2)) (Y : List Bool),
    w.length = n → Settles (G w (flat (Y ++ [x, false]))) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro w Y hn
  obtain ⟨r, u, rfl, hu⟩ := runSplit w
  have hlen : (ones r ++ u).length = r + u.length := by simp
  cases r with
  | zero =>
    cases u with
    | nil => exact glider_settles 0 _
    | cons y u =>
      have hy : y = O := hu
      subst hy
      refine settles_of_rch (cross 1 u _) ?_
      have : u.length < n := by rw [← hn]; simp
      exact ih u.length this u (false :: Y) rfl
  | succ r =>
    obtain ⟨m, hm | hm | hm⟩ : ∃ m, r + 1 = 3 * m ∨ r + 1 = 3 * m + 1 ∨ r + 1 = 3 * m + 2 :=
      ⟨(r + 1) / 3, by omega⟩
    · rw [hm]
      refine settles_of_rch (pass m u _ hu) ?_
      rw [show false :: (List.replicate m true ++ (Y ++ [x, false]))
          = (false :: (List.replicate m true ++ Y)) ++ [x, false] by simp]
      have : u.tail.length < n := by simp [List.length_tail]; omega
      exact ih _ this _ _ rfl
    · rw [hm]
      exact settles_of_halts (haltRun m u _ hu)
    · rw [hm]
      refine settles_of_rch (bounce m u _ hu) ?_
      have := sweep (List.replicate (m + 1) true ++ (Y ++ [x, false])) (I :: I :: u.tail) []
      rw [List.append_nil, sw_append, sw_append, sw_trues] at this
      refine settles_of_rch this ?_
      cases x
      · refine settles_of_rch (endTurn _) ?_
        exact settles_of_halts (haltC _ _ (hd0_sw Y _))
      · refine settles_of_rch (endTurn (I :: I :: _)) ?_
        exact stdSettles _ (hd0_sw Y _)

/-- A fresh glider (trail `a`) bounces on a `3j + 2`. -/
theorem freshBounce (j : Nat) (u : List (Fin 2)) (hu : hd0 u = O) :
    Rch (G (ones (3 * j + 2) ++ u) [I])
      (G (I :: I :: I :: (rp [O, I, I] j ++ I :: I :: u.tail)) [I]) := by
  refine rch_trans (bounce j u [false] hu) ?_
  have := sweep (List.replicate (j + 1) true ++ [false]) (I :: I :: u.tail) []
  rw [List.append_nil, sw_append, sw_trues] at this
  exact rch_trans this (endTurn (I :: I :: (rp [O, I, I] j ++ I :: I :: u.tail)))

/-- A fresh glider whose first run is `r ≥ 1`, not `2`, settles. -/
theorem firstRun (r : Nat) (u : List (Fin 2)) (hu : hd0 u = O) (hr : 1 ≤ r) (h2 : r ≠ 2) :
    Settles (G (ones r ++ u) [I]) := by
  obtain ⟨m, hm | hm | hm⟩ : ∃ m, r = 3 * m ∨ r = 3 * m + 1 ∨ r = 3 * m + 2 := ⟨r / 3, by omega⟩
  · subst hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine settles_of_rch (pass (m + 1) u [false] hu) ?_
    rw [show false :: (List.replicate (m + 1) true ++ [false])
        = (false :: List.replicate m true) ++ [true, false] by simp [List.replicate_succ']]
    exact trailSettles true _ _ _ rfl
  · subst hm
    exact settles_of_halts (haltRun m u _ hu)
  · subst hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact settles_of_rch (freshBounce (m + 1) u hu) (stdSettles _ rfl)

/-- Every fresh glider settles. -/
theorem freshSettles (w : List (Fin 2)) : Settles (G w [I]) := by
  obtain ⟨r, u, rfl, hu⟩ := runSplit w
  cases r with
  | zero =>
    cases u with
    | nil => exact glider_settles 0 _
    | cons y u =>
      have hy : y = O := hu
      subst hy
      exact settles_of_rch (cross 1 u [false]) (trailSettles false _ u [] rfl)
  | succ r =>
    by_cases h2 : r + 1 = 2
    · obtain rfl : r = 1 := by omega
      refine settles_of_rch (freshBounce 0 u hu) ?_
      obtain ⟨r', u', e, hu'⟩ := runSplit u.tail
      have e2 : I :: I :: I :: (rp [O, I, I] 0 ++ I :: I :: u.tail) = ones (5 + r') ++ u' := by
        rw [e, ones_add]
        rfl
      rw [e2]
      exact firstRun (5 + r') u' hu' (by omega) (by omega)
    · exact firstRun (r + 1) u hu (by omega) h2

/-- `D` on the right blank with blanks two cells back: the rewrite and the turn. -/
theorem endTurnZ (l : List (Fin 2)) (j : Nat) :
    Rch (Dc (O :: O :: l) (zeros j)) (G (I :: l) (I :: zeros (j - 1 - 1))) := by
  show Rch (.running sD ⟨O :: O :: l, hd0 (zeros j), (zeros j).tail⟩) _
  rw [hd0_zeros', zeros_tail']
  refine rch_trans (rewrite00 l _) ?_
  rw [hd0_zeros', zeros_tail']
  exact turn10 (I :: l) _

/-- A walk in `A` from a turn on `1 1`, with `111` and blanks to its right, settles. -/
theorem aWalk (w : List (Fin 2)) (j : Nat) : Settles (Ar w (I :: I :: I :: zeros j)) := by
  obtain ⟨r, u, rfl, hu⟩ := runSplit w
  obtain ⟨m, hm | hm | hm⟩ : ∃ m, r = 3 * m ∨ r = 3 * m + 1 ∨ r = 3 * m + 2 := ⟨r / 3, by omega⟩
  · subst hm
    exact settles_of_rch (walkA m u _) (settles_of_halts (haltA u _ hu))
  · subst hm
    rw [ones_snoc]
    refine settles_of_rch (walkA m (I :: u) _) ?_
    refine settles_of_rch (exitA1 u _ hu) ?_
    have := sweep (List.replicate m true ++ [false, false, false]) (I :: I :: u.tail) (zeros j)
    rw [flat_append, flat_trues, List.append_assoc, sw_append, sw_trues] at this
    refine settles_of_rch this ?_
    refine settles_of_rch (endTurnZ (O :: (rp [O, I, I] m ++ I :: I :: u.tail)) j) ?_
    exact settles_of_halts (haltC _ _ rfl)
  · subst hm
    rw [show 3 * m + 2 = 3 * m + 1 + 1 from rfl, ones_snoc, ones_snoc]
    refine settles_of_rch (walkA m (I :: I :: u) _) ?_
    refine settles_of_rch (exitA2 u _) ?_
    have e : rp [I, I, O] m ++ I :: I :: I :: zeros j
        = flat ((List.replicate m true ++ [false]) ++ [false, false]) ++ zeros j := by
      rw [flat_append, flat_append, flat_trues, List.append_assoc, List.append_assoc]
      rfl
    show Settles (G u (rp [I, I, O] m ++ I :: I :: I :: zeros j))
    rw [e]
    exact settles_G_zeros _ _ _ (trailSettles false _ _ _ rfl)

/-- Every configuration on a blank with only blanks to its right and two cells `x y` known to
    its left settles. -/
theorem frontier2 (q : Fin 4) (x y : Fin 2) (l : List (Fin 2)) (k : Nat) :
    Settles (.running q ⟨x :: y :: l, O, zeros k⟩) := by
  match q with
  | ⟨0, _⟩ => exact settles_of_halts ⟨1, rfl⟩
  | ⟨1, _⟩ =>
    -- `B` writes `1 1` and turns on them into a walk in `A`
    have h : Rch (.running sB ⟨x :: y :: l, O, zeros k⟩)
        (.running sD ⟨I :: I :: x :: y :: l, O, zeros (k - 1 - 1)⟩) :=
      rch_run 2 (by rcases k with _ | _ | k <;> rfl)
    exact settles_of_rch h (settles_of_rch (turn11 _ _) (aWalk _ _))
  | ⟨2, _⟩ =>
    have h : Rch (.running sC ⟨x :: y :: l, O, zeros k⟩)
        (.running sD ⟨I :: x :: y :: l, O, zeros (k - 1)⟩) :=
      rch_run 1 (by rcases k with _ | k <;> rfl)
    refine settles_of_rch h ?_
    match x with
    | ⟨1, _⟩ => exact settles_of_rch (turn11 _ _) (aWalk _ _)
    | ⟨0, _⟩ =>
      refine settles_of_rch (turn01 (y :: l) _) ?_
      refine settles_of_rch (endTurnZ (I :: y :: l) (k - 1)) ?_
      exact settles_G_zeros _ [I] _ (freshSettles _)
  | ⟨3, _⟩ =>
    match x, y with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      refine settles_of_rch (endTurnZ l (k + 1)) ?_
      exact settles_G_zeros _ [I] _ (freshSettles _)
    | ⟨1, _⟩, ⟨0, _⟩ =>
      refine settles_of_rch (turn01 l _) ?_
      refine settles_of_rch (endTurnZ (I :: l) k) ?_
      exact settles_G_zeros _ [I] _ (freshSettles _)
    | ⟨0, _⟩, ⟨1, _⟩ =>
      refine settles_of_rch (turn10 l _) ?_
      exact settles_G_zeros _ [I] _ (freshSettles _)
    | ⟨1, _⟩, ⟨1, _⟩ => exact settles_of_rch (turn11 _ _) (aWalk _ _)

/-- Every configuration on a blank with only blanks to its right settles. -/
theorem frontier (q : Fin 4) (l : List (Fin 2)) (k : Nat) :
    Settles (.running q ⟨l, O, zeros k⟩) := by
  have hs : Config.Same (.running q ⟨l, O, zeros k⟩ : Config 4 2)
      (.running q ⟨l ++ zeros 2, O, zeros k⟩) :=
    ⟨rfl, rfl, (sameCells_append_replicate l 2).symm, SameCells.refl _⟩
  refine (settles_congr hs).2 ?_
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · exact frontier2 q O O [] k
  · exact frontier2 q x O [O] k
  · exact frontier2 q x y (l ++ zeros 2) k

/-! ## The decider -/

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

/-- The classes `machineExempt` marks: a blank under the head, the right half-tape of
    class 0. -/
theorem machineExempt_spec : ∀ (a : Fin 5) (q : Fin 4) (s : Fin 2) (b : Fin 5),
    machineExempt a.val q.val s.val b.val = true → s = O ∧ b.val = 0 := by
  decide +kernel

/-- Every configuration in a class of `machineExempt` halts or enters the closed set. -/
theorem exempt_settles (q : Fin 4) (t : Tape 2)
    (hin : (machineClosed.mark machineExempt).inN q t = true) :
    Rank.Reaches machine (Rank.settled machineClosed) (.running q t) := by
  rw [Mitm.mark_inN] at hin
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨hL, hR, hdL, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hl : machineClosed.classL t.left < 5 := machineClosed.classL_lt hL hdL t.left
  have hr : machineClosed.classR t.right < 5 := machineClosed.classR_lt hR hdR t.right
  obtain ⟨hs, hb⟩ := machineExempt_spec ⟨_, hl⟩ q t.head ⟨_, hr⟩ hin
  cases t with
  | mk l hd r =>
    have hs' : hd = O := hs
    subst hs'
    have e : (⟨l, O, r⟩ : Tape 2) = ⟨l, O, zeros r.length⟩ :=
      congrArg (Tape.mk l O) (blank_of_classR r hb)
    rw [e]
    exact frontier q l r.length

/-- Run `machine` until it halts or enters the closed set. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check exempt_settles)

/-- `---0LB_1RC1LC_1RD1LA_1LB0RD` halts from a configuration exactly when `decider` says so. -/
theorem decided_table : MachineDecidedBy machine decider :=
  machine_decided_of_exempt exempt_settles

/-- `machine` is the table of code 70,573,111, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 70573111 := by decide +kernel

/-- The same theorem for the machine of the hole's code. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 70573111) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Counters.BinCounter
