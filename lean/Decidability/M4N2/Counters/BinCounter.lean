import Utmost.Exempt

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
