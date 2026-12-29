import Utmost.Exempt
import Utmost.Blanks
import Utmost.Cell

/-!
# `---1LB_1LA0LC_1LA0RD_1RC1RD`: halting from every configuration

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 254,451,766), the halters lane's H6
(`decidability/targets/4x2-h6.md`). `A`: 0 halts, 1 → 1LB. `B`: 0 → 1LA, 1 → 0LC.
`C`: 0 → 1LA, 1 → 0RD. `D`: 0 → 1RC, 1 → 1RD.

**The reduction.** With the configurations `D:.*01[0]` exempt (`D` on a blank with only blanks
to its right and `0 1` to its left), the rank search finds a rank of eight levels, and the closed
set is empty. The definitions from `machine` to `machine_decided_of_exempt` are the output of

```bash
cargo run --release -- rank '---1LB_1LA0LC_1LA0RD_1RC1RD' --exempt 'D:.*01[0]' --lean machine
```

unchanged. The rest proves that the exempt configurations halt (`frontierHalts`).

**Runs.** Read the tape left of a *D-visit* (`D` on the blank right of the support) as runs of
`1`s, each with the blank on its left, nearest first. The nearest run is a *token* `1`, then
come *spent* runs of length 1 or 2, then a run of length `c` (`turnRun`). If `c = 0` the machine
halts (`halt_empty`); if `c ≥ 3`, the next D-visit has the run `c - 3` in its place, then a run
`1`, and each spent run is rewritten on its own: in tape order, `W 0 1^c H 0 1 [D]` becomes
`W 0 1^(c-3) 0 1 0 h(H) 1 1 0 1 [D]` with `h(01) = 11` and `h(011) = 110`.

**Counters.** The spent runs between the token and the run `c`, read outward from the token's
side as a word in `{1, 2}`, are coded by the lengths `k_r, ..., k_0` of the blocks of `1`s
between their `2`s (`KW`, the far block first: `(k_0, [k_1, ..., k_r])`). One turn of `c`
replaces them by the runs `2k + 2`, one per block, and these are worked off nearest first: a run
`2k + 2` turns `jj k = (2k+2)/3` times, each turn a turn of the block word inside it, and leaves
`rr k = (2k+2) % 3` behind, which halts if it is 0 (`k = 2 mod 3`, a *wall*), extends the far
block if it is 1 and opens a new block if it is 2. So a turn is a recursive call (`TauRel`).

**Termination.** The measure `mu` is twice the total number of turns, `zs = Σ jj k`, of a word
without walls, and `2 zp - 1` for one with a wall, where `zp` counts the turns from the nearest
end through the nearest wall. Every inner call has a smaller measure (`group`, `proc`), and the
invariant that carries this (`Inv`) tracks the far block's residue mod 3: a block of residue 1
turns an odd number of times, so its far block ends on residue 1 and becomes a wall when the
leftover 1 extends it, which pays for the extra turn it gains. Every word is `Good`
(`good`): its turns halt, or one turn leads to another word with the bound `Out`.
-/

namespace Decidability.M4N2.Halters.H6

open Utmost

/-- Standard-format TM (4, 2): `---1LB_1LA0LC_1LA0RD_1RC1RD` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 3 2
    [0, 1, 0, 2, 0, 2]
    [0, 1, 1, 1]
    0x0

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `D:.*01[0]`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 2 0x10000000

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 3 2 1 3 0x1 0x1 0x9249 0x249 0x4924924d34c04904925134c04124c94c94c0,
  .ofPacked 4 2 3 2 2 1 0x1 0x3 0x133191 0xd1f9 0x131313171010100013101313101010001013300010001000,
  .ofPacked 4 2 3 2 2 1 0x1 0x3 0xb13131 0x1fd5 0x1131131130301000113013143010100050352000b0001000,
  .ofPacked 4 2 3 2 1 2 0x1 0x1 0x555 0x55 0x404000006044003004040,
  .ofPacked 4 2 3 2 2 1 0x1 0x3 0x9bbbb1 0xd915 0x312120512050300031202050205050003020200050005000,
  .ofPacked 4 2 3 2 1 3 0x1 0x1 0x9249 0x249 0xb03603600600ac0600400000600200000000,
  .ofPacked 4 2 3 2 2 1 0x1 0x3 0xb31119 0xd1d5 0x530045000400002002000000000006000000000000000,
  .ofPacked 4 2 3 2 1 2 0x1 0x1 0x555 0x55 0x10000402000000000000000]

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

abbrev Sym := Fin 2

/-- The head of a half-tape, blank beyond its end. -/
def hd0 (l : List Sym) : Sym := l.headD 0

theorem sym_cases (x : Sym) : x = 0 ∨ x = 1 := by
  revert x; decide

/-! ## Steps -/

theorem step_A1 (l r : List Sym) :
    step machine (.running 0 ⟨l, 1, r⟩) = .running 1 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem step_B0 (l r : List Sym) :
    step machine (.running 1 ⟨l, 0, r⟩) = .running 0 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem step_B1 (l r : List Sym) :
    step machine (.running 1 ⟨l, 1, r⟩) = .running 2 ⟨l.tail, hd0 l, 0 :: r⟩ := by
  cases l <;> rfl

theorem step_C0 (l r : List Sym) :
    step machine (.running 2 ⟨l, 0, r⟩) = .running 0 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem step_C1 (l r : List Sym) :
    step machine (.running 2 ⟨l, 1, r⟩) = .running 3 ⟨0 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_D0 (l r : List Sym) :
    step machine (.running 3 ⟨l, 0, r⟩) = .running 2 ⟨1 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_D1 (l r : List Sym) :
    step machine (.running 3 ⟨l, 1, r⟩) = .running 3 ⟨1 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

/-- One step back: a configuration halts if its successor does. -/
theorem hs {q q' : Fin 4} {t t' : Tape 2} (hst : step machine (.running q t) = .running q' t')
    (h : HaltsFrom machine q' t') : HaltsFrom machine q t := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + 1, ?_⟩
  show (run machine k (step machine (.running q t))).isHalted = true
  rw [hst]
  exact hk

theorem halts_A0 (l r : List Sym) : HaltsFrom machine 0 ⟨l, 0, r⟩ := ⟨1, rfl⟩

/-! ## Lists -/

theorem rep_snoc (n : Nat) (a : Sym) (L : List Sym) :
    List.replicate n a ++ a :: L = a :: (List.replicate n a ++ L) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

theorem sameCells_append_left (A : List Sym) {l l' : List Sym} (h : SameCells l l') :
    SameCells (A ++ l) (A ++ l') := by
  induction A with
  | nil => exact h
  | cons x A ih => exact ih.cons x

/-- A half-tape of tapes that hold the same cells. -/
theorem halts_left {q : Fin 4} {l l' : List Sym} (h : SameCells l l') (s : Sym) (r : List Sym)
    (hh : HaltsFrom machine q ⟨l', s, r⟩) : HaltsFrom machine q ⟨l, s, r⟩ :=
  (haltsFrom_congr machine q (t := ⟨l, s, r⟩) (t' := ⟨l', s, r⟩)
    ⟨rfl, h, SameCells.refl r⟩).2 hh

theorem halts_right {q : Fin 4} (l : List Sym) (s : Sym) {r r' : List Sym} (h : SameCells r r')
    (hh : HaltsFrom machine q ⟨l, s, r'⟩) : HaltsFrom machine q ⟨l, s, r⟩ :=
  (haltsFrom_congr machine q (t := ⟨l, s, r⟩) (t' := ⟨l, s, r'⟩)
    ⟨rfl, SameCells.refl l, h⟩).2 hh

/-! ## Passes

`Ar u r`: `A` on the first cell of `u` (nearest first), `r` to its right. `Dr l r`: `D` on the
first cell of `r`, `l` to its left. -/

def Ar (u r : List Sym) : Prop := HaltsFrom machine 0 ⟨u.tail, hd0 u, r⟩

def Dr (l r : List Sym) : Prop := HaltsFrom machine 3 ⟨l, hd0 r, r.tail⟩

theorem ar_zero (T r : List Sym) : Ar (0 :: T) r := halts_A0 T r

/-- The left pass over a run `1` with its blank. -/
theorem lp10 (u r : List Sym) (h : Ar u (1 :: 1 :: r)) : Ar (1 :: 0 :: u) r :=
  hs (step_A1 (0 :: u) r) (hs (step_B0 u (1 :: r)) h)

/-- The left pass over a run `1 1` with its blank. -/
theorem lp110 (u r : List Sym) (h : Ar u (1 :: 0 :: 1 :: r)) : Ar (1 :: 1 :: 0 :: u) r :=
  hs (step_A1 (1 :: 0 :: u) r) (hs (step_B1 (0 :: u) (1 :: r)) (hs (step_C0 u (0 :: 1 :: r)) h))

/-- The turn on three `1`s. -/
theorem turn (u r : List Sym) (h : Dr (0 :: 1 :: 0 :: u) r) : Ar (1 :: 1 :: 1 :: u) r :=
  hs (step_A1 (1 :: 1 :: u) r) (hs (step_B1 (1 :: u) (1 :: r))
    (hs (step_C1 u (0 :: 1 :: r)) (hs (step_D0 (0 :: u) (1 :: r))
      (hs (step_C1 (1 :: 0 :: u) r) h))))

theorem rp1 (l r : List Sym) (h : Dr (1 :: l) r) : Dr l (1 :: r) :=
  hs (step_D1 l r) h

theorem rp01 (l r : List Sym) (h : Dr (0 :: 1 :: l) r) : Dr l (0 :: 1 :: r) :=
  hs (step_D0 l (1 :: r)) (hs (step_C1 (1 :: l) r) h)

/-- `(1 0)^k`, nearest first. -/
def r10 : Nat → List Sym
  | 0 => []
  | k + 1 => 1 :: 0 :: r10 k

theorem r10_snoc : ∀ k : Nat, r10 k ++ [1, 0] = r10 (k + 1)
  | 0 => rfl
  | k + 1 => by
    show 1 :: 0 :: (r10 k ++ [1, 0]) = 1 :: 0 :: r10 (k + 1)
    rw [r10_snoc k]

theorem rep2 (k : Nat) (r : List Sym) :
    List.replicate (2 * k) (1 : Sym) ++ 1 :: 1 :: r = List.replicate (2 * (k + 1)) 1 ++ r := by
  rw [rep_snoc, rep_snoc]
  rfl

theorem lp_r10 : ∀ (k : Nat) (u r : List Sym), Ar u (List.replicate (2 * k) 1 ++ r) →
    Ar (r10 k ++ u) r
  | 0, _, _, h => h
  | k + 1, u, r, h => by
    apply lp10
    apply lp_r10 k u (1 :: 1 :: r)
    rw [rep2]
    exact h

theorem rp_rep : ∀ (n : Nat) (l r : List Sym), Dr (List.replicate n 1 ++ l) r →
    Dr l (List.replicate n 1 ++ r)
  | 0, _, _, h => h
  | n + 1, l, r, h => by
    apply rp1
    apply rp_rep n (1 :: l) r
    rw [rep_snoc]
    exact h

/-! ## Block words on the tape -/

/-- The blocks right of the far one, nearest last: each is `(1 0)^k` and the run `1 1` that
    opens it. -/
def encG : List Nat → List Sym
  | [] => []
  | k :: ks => encG ks ++ (r10 k ++ [1, 1, 0])

/-- A block word `(k_0, [k_1, ..., k_r])` as its spent runs, nearest first. -/
def enc (Q : Nat × List Nat) : List Sym := encG Q.2 ++ r10 Q.1

/-- What the left pass leaves on the right of the blocks `encG`. -/
def pushG : List Nat → List Sym → List Sym
  | [], r => r
  | k :: ks, r => 1 :: 0 :: 1 :: (List.replicate (2 * k) 1 ++ pushG ks r)

/-- What the right pass leaves of `pushG`. -/
def hG : List Nat → List Sym
  | [] => []
  | k :: ks => hG ks ++ (List.replicate (2 * k) 1 ++ [0, 1, 1])

theorem lp_encG : ∀ (t : List Nat) (u r : List Sym), Ar u (pushG t r) → Ar (encG t ++ u) r
  | [], _, _, h => h
  | k :: ks, u, r, h => by
    show Ar ((encG ks ++ (r10 k ++ [1, 1, 0])) ++ u) r
    rw [List.append_assoc]
    apply lp_encG ks
    rw [List.append_assoc]
    apply lp_r10 k
    exact lp110 u _ h

theorem rp_pushG : ∀ (t : List Nat) (l r : List Sym), Dr (hG t ++ l) r → Dr l (pushG t r)
  | [], _, _, h => h
  | k :: ks, l, r, h => by
    apply rp1
    apply rp01
    apply rp_rep
    apply rp_pushG ks
    have e : (hG ks ++ (List.replicate (2 * k) 1 ++ [0, 1, 1])) ++ l =
        hG ks ++ (List.replicate (2 * k) 1 ++ 0 :: 1 :: 1 :: l) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [← e]
    exact h

theorem lp_enc (Q : Nat × List Nat) (u r : List Sym)
    (h : Ar u (List.replicate (2 * Q.1) 1 ++ pushG Q.2 r)) : Ar (enc Q ++ u) r := by
  unfold enc
  rw [List.append_assoc]
  exact lp_encG Q.2 _ r (lp_r10 Q.1 u _ h)

/-- A D-visit, the token `1` and its blank, then `enc Q`, then `T`. -/
def DvH (Q : Nat × List Nat) (T : List Sym) : Prop :=
  HaltsFrom machine 3 ⟨1 :: 0 :: (enc Q ++ T), 0, []⟩

/-- A D-visit with the run `y` after the spent runs `enc Q`. -/
def Cfg (Q : Nat × List Nat) (y : Nat) (L : List Sym) : Prop :=
  DvH Q (List.replicate y 1 ++ 0 :: L)

theorem dv_start (X : List Sym) (h : Ar X [1, 0, 1, 1]) :
    HaltsFrom machine 3 ⟨1 :: 0 :: X, 0, []⟩ :=
  hs (step_D0 (1 :: 0 :: X) []) (hs (step_C0 (1 :: 1 :: 0 :: X) [])
    (hs (step_A1 (1 :: 0 :: X) [1]) (hs (step_B1 (0 :: X) [1, 1]) (hs (step_C0 X [0, 1, 1]) h))))

/-- An empty run after the spent runs halts. -/
theorem halt_empty (Q : Nat × List Nat) (T : List Sym) : DvH Q (0 :: T) :=
  dv_start _ (lp_enc Q (0 :: T) _ (ar_zero T _))

theorem dvh_same (Q : Nat × List Nat) {T T' : List Sym} (h : SameCells T T') (hh : DvH Q T') :
    DvH Q T :=
  halts_left (((sameCells_append_left (enc Q) h).cons 0).cons 1) 0 [] hh

theorem enc_inc (Q : Nat × List Nat) : enc (Q.1 + 1, Q.2) = enc Q ++ [1, 0] := by
  unfold enc
  rw [List.append_assoc, r10_snoc]

theorem enc_pre2 (Q : Nat × List Nat) : enc (0, Q.1 :: Q.2) = enc Q ++ [1, 1, 0] := by
  show (encG Q.2 ++ (r10 Q.1 ++ [1, 1, 0])) ++ [] = (encG Q.2 ++ r10 Q.1) ++ [1, 1, 0]
  rw [List.append_nil, List.append_assoc]

theorem dvh_inc (Q : Nat × List Nat) (T : List Sym) (h : DvH (Q.1 + 1, Q.2) T) :
    DvH Q (1 :: 0 :: T) := by
  unfold DvH at h ⊢
  rw [enc_inc, List.append_assoc] at h
  exact h

theorem dvh_pre2 (Q : Nat × List Nat) (T : List Sym) (h : DvH (0, Q.1 :: Q.2) T) :
    DvH Q (1 :: 1 :: 0 :: T) := by
  unfold DvH at h ⊢
  rw [enc_pre2, List.append_assoc] at h
  exact h

/-- Runs `2k + 2`, one per block, the far block's last (nearest first). -/
def nR : List Nat → List Sym
  | [] => []
  | k :: ks => nR ks ++ (List.replicate (2 * k + 2) 1 ++ [0])

theorem nR_append : ∀ (a b : List Nat), nR (a ++ b) = nR b ++ nR a
  | [], b => (List.append_nil _).symm
  | k :: a, b => by
    show nR (a ++ b) ++ _ = nR b ++ (nR a ++ _)
    rw [nR_append a b, List.append_assoc]

theorem hG_nR : ∀ (t : List Nat) (Y : List Sym), 1 :: 1 :: (hG t ++ Y) = nR t ++ 1 :: 1 :: Y
  | [], _ => rfl
  | k :: ks, Y => by
    show 1 :: 1 :: ((hG ks ++ (List.replicate (2 * k) 1 ++ [0, 1, 1])) ++ Y) =
      (nR ks ++ (List.replicate (2 * k + 2) 1 ++ [0])) ++ 1 :: 1 :: Y
    rw [List.append_assoc, hG_nR ks]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl

/-- One turn of the run after the spent runs: `enc Q` becomes the runs `nR`, followed by a run
    `1` and the run three shorter. -/
theorem turnRun (Q : Nat × List Nat) (y : Nat) (L : List Sym)
    (h : DvH (0, []) (nR (Q.1 :: Q.2) ++ 1 :: 0 :: (List.replicate y 1 ++ 0 :: L))) :
    Cfg Q (y + 3) L := by
  apply dv_start
  apply lp_enc
  show Ar (1 :: 1 :: 1 :: (List.replicate y 1 ++ 0 :: L)) _
  apply turn
  apply rp_rep
  apply rp_pushG
  apply rp1
  apply rp01
  apply rp1
  have e : 1 :: 0 :: 1 :: 1 :: (hG Q.2 ++ (List.replicate (2 * Q.1) 1 ++
        0 :: 1 :: 0 :: (List.replicate y 1 ++ 0 :: L))) =
      1 :: 0 :: (enc (0, []) ++ (nR (Q.1 :: Q.2) ++ 1 :: 0 :: (List.replicate y 1 ++ 0 :: L))) := by
    rw [hG_nR]
    show 1 :: 0 :: (nR Q.2 ++ 1 :: 1 :: (List.replicate (2 * Q.1) 1 ++
        0 :: 1 :: 0 :: (List.replicate y 1 ++ 0 :: L))) =
      1 :: 0 :: ([] ++ ((nR Q.2 ++ (List.replicate (2 * Q.1 + 2) 1 ++ [0])) ++
        1 :: 0 :: (List.replicate y 1 ++ 0 :: L)))
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  show HaltsFrom machine 3 ⟨_, 0, []⟩
  rw [e]
  exact h

/-! ## Turns and walls -/

def jj (k : Nat) : Nat := (2 * k + 2) / 3

def rr (k : Nat) : Nat := (2 * k + 2) % 3

/-- No block is a wall. -/
def wfB : List Nat → Bool
  | [] => true
  | k :: ks => if k % 3 = 2 then false else wfB ks

def zs : List Nat → Nat
  | [] => 0
  | k :: ks => jj k + zs ks

/-- The turns from the near end through the nearest wall. -/
def zp : List Nat → Nat
  | [] => 0
  | k :: ks => if wfB ks = true then jj k + zs ks else zp ks

abbrev KW := Nat × List Nat

def mu (Q : KW) : Nat :=
  if wfB Q.2 = true then
    (if Q.1 % 3 = 2 then 2 * (jj Q.1 + zs Q.2) - 1 else 2 * (jj Q.1 + zs Q.2))
  else 2 * zp Q.2 - 1

theorem wfB_cons_of (k : Nat) (ks : List Nat) (hk : k % 3 ≠ 2) (h : wfB ks = true) :
    wfB (k :: ks) = true := by
  simp only [wfB, hk, if_false, h]

theorem wfB_cons_false (k : Nat) (ks : List Nat) (h : wfB ks = false) : wfB (k :: ks) = false := by
  simp only [wfB, h]
  split <;> rfl

theorem wfB_cons_wall (k : Nat) (ks : List Nat) (hk : k % 3 = 2) : wfB (k :: ks) = false := by
  simp only [wfB, hk, if_true]

theorem zp_cons_false (k : Nat) (ks : List Nat) (h : wfB ks = false) : zp (k :: ks) = zp ks := by
  simp only [zp, h]
  rfl

theorem zp_cons_true (k : Nat) (ks : List Nat) (h : wfB ks = true) :
    zp (k :: ks) = jj k + zs ks := by
  simp only [zp, h, if_true]

/-- A word without walls, with at most `B` turns. -/
def WFz (Q : KW) (B : Nat) : Prop := Q.1 % 3 ≠ 2 ∧ wfB Q.2 = true ∧ jj Q.1 + zs Q.2 ≤ B

/-- A wall in a block other than the far one, with at most `B` turns through the nearest. -/
def DT (Q : KW) (B : Nat) : Prop := wfB Q.2 = false ∧ zp Q.2 ≤ B

/-- The far block is the only wall, with at most `B` turns. -/
def DH (Q : KW) (B : Nat) : Prop := Q.1 % 3 = 2 ∧ wfB Q.2 = true ∧ jj Q.1 + zs Q.2 ≤ B

theorem mu_WFz {Q : KW} {B : Nat} (h : WFz Q B) : mu Q ≤ 2 * B := by
  obtain ⟨hk, hw, hz⟩ := h
  unfold mu
  rw [if_pos hw, if_neg hk]
  omega

theorem mu_DT {Q : KW} {B : Nat} (h : DT Q B) : mu Q ≤ 2 * B - 1 := by
  obtain ⟨hw, hz⟩ := h
  unfold mu
  rw [if_neg (by rw [hw]; decide)]
  omega

theorem mu_DH {Q : KW} {B : Nat} (h : DH Q B) : mu Q ≤ 2 * B - 1 := by
  obtain ⟨hk, hw, hz⟩ := h
  unfold mu
  rw [if_pos hw, if_pos hk]
  omega

/-! ## Good words -/

/-- Every turn of a run after `K` halts. -/
def HaltAll (K : KW) : Prop := ∀ y L, Cfg K (y + 3) L

/-- One turn of a run after `K` leads to the run three shorter after `K'`. -/
def TauRel (K K' : KW) : Prop := ∀ y L, Cfg K' y L → Cfg K (y + 3) L

/-- What a turn makes of a word without walls: at most one turn more, and the far block's
    residue mod 3 flips between 0 and 1, or a wall in a near block. -/
def Out (K K' : KW) : Prop :=
  (WFz K' (jj K.1 + zs K.2 + 1) ∧ (K.1 % 3 = 0 → K'.1 % 3 = 1) ∧ (K.1 % 3 = 1 → K'.1 % 3 = 0)) ∨
    DT K' (jj K.1 + zs K.2 + 1)

def Good (K : KW) : Prop :=
  HaltAll K ∨ (K.1 % 3 ≠ 2 ∧ wfB K.2 = true ∧ ∃ K', Out K K' ∧ TauRel K K')

/-- The words that can follow the runs worked off so far, `Z` turns in all, the last of
    which left `r`. -/
def Inv (Q : KW) (Z r : Nat) : Prop :=
  (r = 2 ∧ ((WFz Q Z ∧ Q.1 % 3 = 0) ∨ DT Q (Z + 1))) ∨ (r = 1 ∧ (DH Q (Z + 1) ∨ DT Q (Z + 1)))

theorem good_doomed {Q : KW} (hg : Good Q) (h : ¬ (Q.1 % 3 ≠ 2 ∧ wfB Q.2 = true)) : HaltAll Q := by
  rcases hg with hg | ⟨hk, hw, _⟩
  · exact hg
  · exact absurd ⟨hk, hw⟩ h

/-- A word during the turns of one run: `i` turns done, at most `B` turns in the word. -/
def IP (Q : KW) (B i : Nat) : Prop := (WFz Q B ∧ Q.1 % 3 = i % 2) ∨ DT Q B

theorem iter (M : Nat) (IH : ∀ Q, mu Q < M → Good Q) (ρ : Nat) :
    ∀ (n B i : Nat) (Q : KW), 2 * (B + n) ≤ M + 1 → IP Q B i →
      (∀ T, Cfg Q (ρ + 3 * n) T) ∨
      ∃ Q', IP Q' (B + n) (i + n) ∧ ∀ T, Cfg Q' ρ T → Cfg Q (ρ + 3 * n) T
  | 0, _, _, Q, _, hQ => Or.inr ⟨Q, hQ, fun _ h => h⟩
  | n + 1, B, i, Q, hb, hQ => by
    have e : ρ + 3 * (n + 1) = (ρ + 3 * n) + 3 := by omega
    have hmu : mu Q < M := by
      rcases hQ with ⟨h, _⟩ | h
      · have := mu_WFz h; omega
      · have := mu_DT h; omega
    rcases IH Q hmu with hall | ⟨hk, hw, Q', hout, htau⟩
    · left
      intro T
      rw [e]
      exact hall _ T
    · have hQ' : IP Q' (B + 1) (i + 1) := by
        rcases hQ with ⟨⟨_, _, hz⟩, hi⟩ | ⟨hw', _⟩
        · rcases hout with ⟨⟨hk', hw'', hz'⟩, h0, h1⟩ | ⟨hd, hz'⟩
          · refine Or.inl ⟨⟨hk', hw'', by omega⟩, ?_⟩
            rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2
            · have := h0 (by omega); omega
            · have := h1 (by omega); omega
          · exact Or.inr ⟨hd, by omega⟩
        · rw [hw] at hw'; exact absurd hw' (by decide)
      rcases iter M IH ρ n (B + 1) (i + 1) Q' (by omega) hQ' with hall | ⟨Q'', hQ'', hch⟩
      · left
        intro T
        rw [e]
        exact htau _ T (hall T)
      · right
        refine ⟨Q'', ?_, fun T h => ?_⟩
        · have e1 : B + 1 + n = B + (n + 1) := by omega
          have e2 : i + 1 + n = i + (n + 1) := by omega
          rw [e1, e2] at hQ''
          exact hQ''
        · rw [e]
          exact htau _ T (hch T h)

theorem jj_rr (k : Nat) : 2 * k + 2 = rr k + 3 * jj k := by
  unfold rr jj; omega

theorem mod3_cases (k : Nat) : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
  have h := Nat.mod_lt k (show 3 > 0 by decide)
  match k % 3, h with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr rfl)
  | n + 3, h => exact absurd h (by omega)

/-- What a run `2k + 2` leaves, and the parity of its number of turns. -/
theorem res_cases (k : Nat) :
    (k % 3 = 2 ∧ rr k = 0) ∨ (k % 3 = 1 ∧ rr k = 1 ∧ jj k % 2 = 1) ∨
      (k % 3 = 0 ∧ rr k = 2 ∧ jj k % 2 = 0) := by
  rcases mod3_cases k with h | h | h
  · exact Or.inr (Or.inr ⟨h, by unfold rr; omega, by unfold jj; omega⟩)
  · exact Or.inr (Or.inl ⟨h, by unfold rr; omega, by unfold jj; omega⟩)
  · exact Or.inl ⟨h, by unfold rr; omega⟩

/-- Working off one run `2k + 2`. -/
theorem group (M : Nat) (IH : ∀ Q, mu Q < M → Good Q) (k : Nat) (Q : KW) (Z r : Nat)
    (hinv : Inv Q Z r) (hb : 2 * (Z + jj k) ≤ M ∨ (k % 3 = 2 ∧ 2 * (Z + jj k) ≤ M + 1)) :
    (∀ T, Cfg Q (2 * k + 2) T) ∨
      ∃ Q', Inv Q' (Z + jj k) (rr k) ∧ ∀ T, DvH Q' T → Cfg Q (2 * k + 2) T := by
  have hb' : 2 * (Z + jj k) ≤ M + 1 := by omega
  -- The doomed starts.
  have doomed : (DT Q (Z + 1) ∨ DH Q (Z + 1)) →
      (∀ T, Cfg Q (2 * k + 2) T) ∨
        ∃ Q', Inv Q' (Z + jj k) (rr k) ∧ ∀ T, DvH Q' T → Cfg Q (2 * k + 2) T := by
    intro hd
    have hnot : ¬ (Q.1 % 3 ≠ 2 ∧ wfB Q.2 = true) := by
      rcases hd with ⟨hw, _⟩ | ⟨hk, _, _⟩
      · intro ⟨_, h⟩; rw [hw] at h; exact absurd h (by decide)
      · intro ⟨h, _⟩; exact h hk
    have hmu : mu Q ≤ 2 * (Z + 1) - 1 := by
      rcases hd with h | h
      · exact mu_DT h
      · exact mu_DH h
    rcases Decidable.em (jj k = 0) with hj | hj
    · have hk0 : k = 0 := by unfold jj at hj; omega
      subst hk0
      right
      refine ⟨(0, Q.1 :: Q.2), Or.inl ⟨rfl, Or.inr ?_⟩, fun T h => dvh_pre2 Q T h⟩
      rcases hd with ⟨hw, hz⟩ | ⟨hk, hw, hz⟩
      · exact ⟨wfB_cons_false _ _ hw, by rw [zp_cons_false _ _ hw]; omega⟩
      · exact ⟨wfB_cons_wall _ _ hk, by show zp (Q.1 :: Q.2) ≤ _; rw [zp_cons_true _ _ hw]; omega⟩
    · have hlt : mu Q < M := by
        rcases hb with h | ⟨hw, h⟩
        · omega
        · have : 2 ≤ jj k := by unfold jj; omega
          omega
      have hall := good_doomed (IH Q hlt) hnot
      left
      intro T
      have e : 2 * k + 2 = (2 * k - 1) + 3 := by unfold jj at hj; omega
      rw [e]
      exact hall _ T
  rcases hinv with ⟨hr, (⟨hwf, h0⟩ | hd)⟩ | ⟨hr, (hd | hd)⟩
  · rcases iter M IH (rr k) (jj k) Z 0 Q (by omega) (Or.inl ⟨hwf, by omega⟩) with
      hall | ⟨Q', hQ', hch⟩
    · left
      intro T
      rw [jj_rr k]
      exact hall T
    · rcases res_cases k with ⟨_, h0'⟩ | ⟨_, h1', hodd⟩ | ⟨_, h2', _⟩
      · left
        intro T
        rw [jj_rr k]
        apply hch
        rw [h0']
        exact halt_empty Q' T
      · right
        refine ⟨(Q'.1 + 1, Q'.2), ?_, fun T h => ?_⟩
        · rw [h1']
          refine Or.inr ⟨rfl, ?_⟩
          rcases hQ' with ⟨⟨_, hw, hz⟩, hpar⟩ | ⟨hw, hz⟩
          · refine Or.inl ⟨?_, hw, ?_⟩
            · show (Q'.1 + 1) % 3 = 2; omega
            · show jj (Q'.1 + 1) + zs Q'.2 ≤ _
              have : jj (Q'.1 + 1) = jj Q'.1 + 1 := by unfold jj; omega
              omega
          · exact Or.inr ⟨hw, by show zp Q'.2 ≤ _; omega⟩
        · rw [jj_rr k]
          apply hch
          rw [h1']
          exact dvh_inc Q' T h
      · right
        refine ⟨(0, Q'.1 :: Q'.2), ?_, fun T h => ?_⟩
        · rw [h2']
          refine Or.inl ⟨rfl, ?_⟩
          rcases hQ' with ⟨⟨hk', hw, hz⟩, _⟩ | ⟨hw, hz⟩
          · refine Or.inl ⟨⟨by show 0 % 3 ≠ 2; decide, wfB_cons_of _ _ hk' hw, ?_⟩, rfl⟩
            show jj 0 + (jj Q'.1 + zs Q'.2) ≤ _
            have : jj 0 = 0 := rfl
            omega
          · refine Or.inr ⟨wfB_cons_false _ _ hw, ?_⟩
            show zp (Q'.1 :: Q'.2) ≤ _
            rw [zp_cons_false _ _ hw]
            omega
        · rw [jj_rr k]
          apply hch
          rw [h2']
          exact dvh_pre2 Q' T h
  · exact doomed (Or.inl hd)
  · exact doomed (Or.inr hd)
  · exact doomed (Or.inl hd)

def rlast : List Nat → Nat → Nat
  | [], r => r
  | k :: _, _ => rr k

/-- Working off the runs `nR ks`, nearest first. -/
theorem proc (M : Nat) (IH : ∀ Q, mu Q < M → Good Q) :
    ∀ (ks : List Nat) (Q : KW) (Z r : Nat), wfB ks = true → 2 * (Z + zs ks) ≤ M → Inv Q Z r →
      (∀ T, DvH Q (nR ks ++ T)) ∨
      ∃ Q', Inv Q' (Z + zs ks) (rlast ks r) ∧ ∀ T, DvH Q' T → DvH Q (nR ks ++ T)
  | [], Q, _, _, _, _, hinv => Or.inr ⟨Q, hinv, fun _ h => h⟩
  | k :: ks, Q, Z, r, hwf, hb, hinv => by
    have hk : k % 3 ≠ 2 := by
      intro h; rw [wfB_cons_wall _ _ h] at hwf; exact absurd hwf (by decide)
    have hwf' : wfB ks = true := by
      simp only [wfB, hk, if_false] at hwf; exact hwf
    have hzs : zs (k :: ks) = jj k + zs ks := rfl
    have e : ∀ T : List Sym, nR (k :: ks) ++ T = nR ks ++ (List.replicate (2 * k + 2) 1 ++ 0 :: T) := by
      intro T
      show (nR ks ++ (List.replicate (2 * k + 2) 1 ++ [0])) ++ T = _
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rcases proc M IH ks Q Z r hwf' (by omega) hinv with hall | ⟨Q1, hinv1, hch1⟩
    · left
      intro T
      rw [e]
      exact hall _
    · rcases group M IH k Q1 (Z + zs ks) (rlast ks r) hinv1 (Or.inl (by omega)) with
        hall | ⟨Q2, hinv2, hch2⟩
      · left
        intro T
        rw [e]
        exact hch1 _ (hall T)
      · right
        refine ⟨Q2, ?_, fun T h => ?_⟩
        · have e2 : Z + zs (k :: ks) = Z + zs ks + jj k := by omega
          rw [e2]
          exact hinv2
        · rw [e]
          exact hch1 _ (hch2 T h)

theorem inv0 : Inv (0, []) 0 2 := Or.inl ⟨rfl, Or.inl ⟨⟨by decide, rfl, by decide⟩, by decide⟩⟩

theorem split_wall : ∀ (l : List Nat), wfB l = false →
    ∃ pre w suf, l = pre ++ w :: suf ∧ w % 3 = 2 ∧ wfB suf = true ∧ zp l = jj w + zs suf
  | [], h => absurd h (by decide)
  | k :: ks, h => by
    cases hks : wfB ks with
    | true =>
      have hk : k % 3 = 2 := by
        apply Decidable.byContradiction
        intro hk
        rw [wfB_cons_of k ks hk hks] at h
        exact absurd h (by decide)
      exact ⟨[], k, ks, rfl, hk, hks, zp_cons_true _ _ hks⟩
    | false =>
      obtain ⟨pre, w, suf, he, hw, hs, hz⟩ := split_wall ks hks
      refine ⟨k :: pre, w, suf, by rw [he]; rfl, hw, hs, ?_⟩
      rw [zp_cons_false _ _ hks, hz]

theorem doomed_split (K : KW) (h : ¬ (K.1 % 3 ≠ 2 ∧ wfB K.2 = true)) :
    ∃ pre w suf, K.1 :: K.2 = pre ++ w :: suf ∧ w % 3 = 2 ∧ wfB suf = true ∧
      mu K = 2 * (jj w + zs suf) - 1 := by
  cases hw : wfB K.2 with
  | true =>
    have hk : K.1 % 3 = 2 := by
      apply Decidable.byContradiction
      intro hk
      exact h ⟨hk, hw⟩
    refine ⟨[], K.1, K.2, rfl, hk, hw, ?_⟩
    unfold mu
    rw [if_pos hw, if_pos hk]
  | false =>
    obtain ⟨pre, w, suf, he, hw', hs, hz⟩ := split_wall K.2 hw
    refine ⟨K.1 :: pre, w, suf, by rw [he]; rfl, hw', hs, ?_⟩
    unfold mu
    rw [if_neg (by rw [hw]; decide), hz]

theorem step_good (K : KW) (IH : ∀ Q, mu Q < mu K → Good Q) : Good K := by
  rcases Decidable.em (K.1 % 3 ≠ 2 ∧ wfB K.2 = true) with hK | hK
  · obtain ⟨hk, hw⟩ := hK
    have hmu : mu K = 2 * (jj K.1 + zs K.2) := by
      unfold mu; rw [if_pos hw, if_neg hk]
    rcases proc (mu K) IH (K.1 :: K.2) (0, []) 0 2 (wfB_cons_of _ _ hk hw)
        (by show 2 * (0 + (jj K.1 + zs K.2)) ≤ _; omega) inv0 with hall | ⟨P, hP, hch⟩
    · left
      intro y L
      exact turnRun K y L (hall _)
    · right
      refine ⟨hk, hw, (P.1 + 1, P.2), ?_, fun y L h => turnRun K y L (hch _ (dvh_inc P _ h))⟩
      have hz : 0 + zs (K.1 :: K.2) = jj K.1 + zs K.2 := by show 0 + (jj K.1 + zs K.2) = _; omega
      rw [hz] at hP
      change Inv P _ (rr K.1) at hP
      rcases res_cases K.1 with ⟨hw2, _⟩ | ⟨h1, hr, _⟩ | ⟨h0, hr, _⟩
      · exact absurd hw2 hk
      · rw [hr] at hP
        rcases hP with ⟨h, _⟩ | ⟨_, (⟨hk', hw', hz'⟩ | hd)⟩
        · exact absurd h (by decide)
        · refine Or.inl ⟨⟨?_, hw', ?_⟩, fun h => absurd h (by omega), fun _ => ?_⟩
          · show (P.1 + 1) % 3 ≠ 2; omega
          · show jj (P.1 + 1) + zs P.2 ≤ _
            have : jj (P.1 + 1) = jj P.1 := by unfold jj; omega
            omega
          · show (P.1 + 1) % 3 = 0; omega
        · exact Or.inr hd
      · rw [hr] at hP
        rcases hP with ⟨_, (⟨⟨hk', hw', hz'⟩, hp⟩ | hd)⟩ | ⟨h, _⟩
        · refine Or.inl ⟨⟨?_, hw', ?_⟩, fun _ => ?_, fun h => absurd h (by omega)⟩
          · show (P.1 + 1) % 3 ≠ 2; omega
          · show jj (P.1 + 1) + zs P.2 ≤ _
            have : jj (P.1 + 1) = jj P.1 + 1 := by unfold jj; omega
            omega
          · show (P.1 + 1) % 3 = 1; omega
        · exact Or.inr hd
        · exact absurd h (by decide)
  · obtain ⟨pre, w, suf, hsplit, hw, hs, hmu⟩ := doomed_split K hK
    have hjw : 2 ≤ jj w := by unfold jj; omega
    left
    intro y L
    apply turnRun K y L
    rw [hsplit, nR_append]
    show DvH (0, []) ((nR suf ++ (List.replicate (2 * w + 2) 1 ++ [0])) ++ nR pre ++ _)
    have e : (nR suf ++ (List.replicate (2 * w + 2) 1 ++ [0])) ++ nR pre ++
          1 :: 0 :: (List.replicate y 1 ++ 0 :: L) =
        nR suf ++ (List.replicate (2 * w + 2) 1 ++ 0 ::
          (nR pre ++ 1 :: 0 :: (List.replicate y 1 ++ 0 :: L))) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [e]
    rcases proc (mu K) IH suf (0, []) 0 2 hs (by omega) inv0 with hall | ⟨Q1, hinv1, hch1⟩
    · exact hall _
    · apply hch1
      rcases group (mu K) IH w Q1 (0 + zs suf) _ hinv1 (Or.inr ⟨hw, by omega⟩) with
        hall | ⟨Q2, hinv2, _⟩
      · exact hall _
      · have : rr w = 0 := by
          rcases res_cases w with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · omega
          · omega
        rw [this] at hinv2
        rcases hinv2 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

theorem good_lt : ∀ (n : Nat) (K : KW), mu K < n → Good K
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, K, h => step_good K (fun Q hQ => good_lt n Q (by omega))

/-- Every word is good. -/
theorem good (K : KW) : Good K := good_lt _ K (Nat.lt_succ_self _)

/-! ## Every D-visit halts -/

theorem parse : ∀ (L : List Sym), L = [] ∨
    ∃ c L', SameCells L (List.replicate c 1 ++ 0 :: L') ∧ L'.length < L.length
  | [] => Or.inl rfl
  | x :: L0 => by
    right
    rcases sym_cases x with rfl | rfl
    · exact ⟨0, L0, SameCells.refl _, Nat.lt_succ_self _⟩
    · rcases parse L0 with rfl | ⟨c, L', hs, hl⟩
      · exact ⟨1, [], (sameCells_append_replicate [1] 1).symm, Nat.lt_succ_self _⟩
      · exact ⟨c + 1, L', hs.cons 1, by simp only [List.length_cons]; omega⟩

theorem cfg_aux (L : List Sym) (hL : ∀ Q, DvH Q L) :
    ∀ (m c : Nat) (Q : KW), c < m → Cfg Q c L
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, c, Q, h => by
    match c with
    | 0 => exact halt_empty Q L
    | 1 => exact dvh_inc Q L (hL _)
    | 2 => exact dvh_pre2 Q L (hL _)
    | y + 3 =>
      rcases good Q with hall | ⟨_, _, Q', _, htau⟩
      · exact hall y L
      · exact htau y L (cfg_aux L hL m y Q' (by omega))

theorem dvh_all : ∀ (n : Nat) (Q : KW) (L : List Sym), L.length < n → DvH Q L
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, Q, L, h => by
    rcases parse L with rfl | ⟨c, L', hs, hl⟩
    · exact dvh_same Q (sameCells_append_replicate [] 1).symm (halt_empty Q [])
    · apply dvh_same Q hs
      exact cfg_aux L' (fun Q' => dvh_all n Q' L' (by omega)) (c + 1) c Q (Nat.lt_succ_self _)

/-- The exempt configurations: `D` on a blank with only blanks to its right, `1` and then `0`
    to its left. -/
def FrontierHalts : Prop :=
  ∀ (L : List Sym) (k : Nat), HaltsFrom machine 3 ⟨1 :: 0 :: L, 0, List.replicate k 0⟩

theorem frontierHalts : FrontierHalts := by
  intro L k
  apply halts_right _ 0 (sameCells_append_replicate [] k)
  exact dvh_all _ (0, []) L (Nat.lt_succ_self _)

/-! ## The exempt classes, and the machine -/

theorem left_of_class1 : ∀ l : List Sym, machineClosed.classL l = 1 →
    ∃ L, SameCells l (1 :: 0 :: L)
  | [], h => absurd h (by decide)
  | x :: xs, h => by
    have hwf := Mitm.wellFormed_of_check machineClosed_check
    obtain ⟨hL, _, hdL, _, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have k1 : ∀ (a : Fin 3) (x : Fin 2), machineClosed.dL a.val x.val = 1 → x = 1 ∧ a.val = 0 := by
      decide +kernel
    have k0 : ∀ (a : Fin 3) (x : Fin 2), machineClosed.dL a.val x.val = 0 → x = 0 := by
      decide +kernel
    obtain ⟨rfl, ha⟩ := k1 ⟨_, machineClosed.classL_lt hL hdL xs⟩ x h
    match xs, ha with
    | [], _ => exact ⟨[], (sameCells_append_replicate [1] 1).symm⟩
    | y :: ys, ha =>
      have hy := k0 ⟨_, machineClosed.classL_lt hL hdL ys⟩ y ha
      subst hy
      exact ⟨ys, SameCells.refl _⟩

/-- The right half-tapes of class 0 are the blank ones. -/
theorem blank_of_classR : ∀ R : List Sym, machineClosed.classR R = 0 →
    R = List.replicate R.length 0
  | [], _ => rfl
  | x :: R, h => by
    have hwf := Mitm.wellFormed_of_check machineClosed_check
    obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have hr : machineClosed.classR R < 2 := machineClosed.classR_lt hR hdR R
    have key : ∀ (b : Fin 2) (x : Fin 2), machineClosed.dR b.val x.val = 0 → b.val = 0 ∧ x = 0 := by
      decide +kernel
    obtain ⟨hb, hx⟩ := key ⟨_, hr⟩ x h
    subst hx
    exact congrArg (0 :: ·) (blank_of_classR R hb)

theorem machineExempt_spec : ∀ (a : Fin 3) (q : Fin 4) (s : Fin 2) (b : Fin 2),
    machineExempt a.val q.val s.val b.val = true → a.val = 1 ∧ q = 3 ∧ s = 0 ∧ b.val = 0 := by
  decide +kernel

theorem exempt_halts (q : Fin 4) (t : Tape 2)
    (hin : (machineClosed.mark machineExempt).inN q t = true) : HaltsFrom machine q t := by
  rw [Mitm.mark_inN] at hin
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨hL, hR, hdL, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hl : machineClosed.classL t.left < 3 := machineClosed.classL_lt hL hdL t.left
  have hr : machineClosed.classR t.right < 2 := machineClosed.classR_lt hR hdR t.right
  obtain ⟨ha, hq, hs, hb⟩ := machineExempt_spec ⟨_, hl⟩ q t.head ⟨_, hr⟩ hin
  subst hq
  cases t with
  | mk l hd r =>
    have hs' : hd = 0 := hs
    subst hs'
    obtain ⟨L, hLs⟩ := left_of_class1 l ha
    have e : (⟨l, 0, r⟩ : Tape 2) = ⟨l, 0, List.replicate r.length 0⟩ :=
      congrArg (Tape.mk l 0) (blank_of_classR r hb)
    rw [e]
    exact halts_left hLs 0 _ (frontierHalts L r.length)

/-- The machine halts from every state and every finite tape (the closed set is empty). -/
theorem halts_all (q : Fin 4) (t : Tape 2) : HaltsFrom machine q t := by
  obtain ⟨k, hk⟩ := Rank.reaches_of_check_halting machineClosed_check machineRank_check
    exempt_halts (.running q t)
  refine ⟨k, ?_⟩
  cases hc : run machine k (.running q t) with
  | halted t' => rfl
  | running q' t' =>
    rw [hc] at hk
    have hwf := Mitm.wellFormed_of_check machineClosed_check
    obtain ⟨hL, hR, hdL, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have hl : machineClosed.classL t'.left < 3 := machineClosed.classL_lt hL hdL t'.left
    have hr : machineClosed.classR t'.right < 2 := machineClosed.classR_lt hR hdR t'.right
    have key : ∀ (a : Fin 3) (q : Fin 4) (s : Fin 2) (b : Fin 2),
        machineClosed.nonhalt a.val q.val s.val b.val = false := by decide +kernel
    have hk' : machineClosed.nonhalt (machineClosed.classL t'.left) q'.val t'.head.val
        (machineClosed.classR t'.right) = true := hk
    exact absurd (hk'.symm.trans (key ⟨_, hl⟩ q' t'.head ⟨_, hr⟩)) (by decide)

/-- The decider: every configuration halts. -/
def decider : Fin 4 → Tape 2 → Bool := fun _ _ => true

/-- `---1LB_1LA0LC_1LA0RD_1RC1RD` halts from a configuration exactly when `decider` says so. -/
theorem decided_table : MachineDecidedBy machine decider :=
  fun q t => ⟨fun _ => halts_all q t, fun _ => rfl⟩

/-- `machine` is the table of code 254,451,766, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 254451766 := by decide +kernel

/-- The same theorem for the machine of the hole's code. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 254451766) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Halters.H6
