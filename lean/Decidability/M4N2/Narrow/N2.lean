import Utmost.Exempt
import Utmost.Cell

/-!
# `1LB---_1RC0LD_1LD0RD_1LA0RC`: a left pass over 3-cell blocks, a right sweep, three rounds

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 4,125,080,097), #2 of the narrow
survey (`decidability/targets/4x2-narrow.md` §4, `4x2-easy.md` §1). `A`: 0 → 1LB, 1 halts.
`B`: 0 → 1RC, 1 → 0LD. `C`: 0 → 1LD, 1 → 0RD. `D`: 0 → 1LA, 1 → 0RC.

**The frontier.** `C` on a blank at the right end of the tape, with a word `w` to its left
(nearest first, `F w`). After a short prefix (`F_I`, `F_OI`, `F_OOO`, `F_OOI`) the head is `D`
with `0 Y` to its right (`P'`), and `D` walks left over `w` in 3-cell blocks, nearest first:
`000` and `101` put `111` in front of `Y`, `001` puts `110` (`run_000`, `run_101`, `run_001`).
A block `01·` or `11·` halts, the left end is the cycler that runs off to the left (in the
closed set, `p_nil`), and `100` turns into a right sweep over `Y` (`run_100`).

**The sweep.** `C` and `D` erase `Y` going right, alternating at every cell, so each block
of `Y` is read in the phase the one before left (`ph`, a `Bool`, `true` for `D`). A `111`
block leaves `000`; the `0` of a `110` block bounces once and leaves a mark, two cells back
in phase `D` and three in phase `C` (`sw_step`). Grouped as the next pass reads them, the
erased blocks are `000`, `100` or `010` (`GB`). After the last block, `111`, phase `D`
halts and phase `C` comes back to the frontier as `F (0 0 1 · 000 · gs · 0 1 v)`, `v` the
part of `w` beyond the `100` (`sw_end`, `sweep`).

**Three rounds.** From `F (0 0 1 · gs · 0 1 v)` (`round2`) the pass walks the `000`s,
halts at a `010` or at the closing `0 1`, and at a `100` sweeps a `Y` of `111`s only, which
leaves only `000`s: `F (0 0 1 · 0^(3m) · 0 1 v')` (`round3`), whose pass walks the zeros and
halts at `0 1`. So every frontier configuration halts or enters the closed set after at most
three sweeps, and no measure is needed beyond the length of the word read in round 1
(`pass1`).

**The certificate** is the three-part one of `Utmost/Exempt.lean`:

- `machineClosed`, 6 × 5 side states: evtc's nine patterns, the orbit of the left-end cycler
  `D:[0]0.*` (`decidability/docket4x2/evtc.py`, defaults);
- `machineExempt`: `C:.*[0]` and `D:.*1[0]`;
- `machineRank`, twelve levels that fall at every step between configurations outside both.

The definitions from `machine` to `machine_decided_of_exempt` are the output of

```bash
utmost rank 1LB---_1RC0LD_1LD0RD_1LA0RC --sweep --exempt 'C:.*[0]' --exempt 'D:.*1[0]' \
  --closed @<(python3 decidability/docket4x2/evtc.py 1LB---_1RC0LD_1LD0RD_1LA0RC) --lean machine
```

unchanged. The rest proves that every exempt configuration halts or enters the closed set
(`exempt_settles`).
-/

namespace Decidability.M4N2.Narrow.N2

/-- Standard-format TM (4, 2): `1LB---_1RC0LD_1LD0RD_1LA0RC` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 6 5
    [0, 1, 2, 3, 4, 3, 5, 3, 5, 3, 5, 3]
    [0, 1, 2, 3, 2, 1, 2, 4, 2, 4]
    0x1f0000000000000002e8000000000040000180140082002

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `C:.*[0]`, `D:.*1[0]`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 5 0x10000000001000000040100000000010000000401000000000100000

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 6 5 1 4 0x1 0x1 0x111111111111 0x1111111111 0x44440444444444444440445564496000000447475545044445444440000033333449600000044747554501111044545888704455144960000004464644040002026655622220222204496000000447477637011110443039977044551449600000000111864604404087550444400000040a400000044505,
  .ofPacked 4 2 6 5 2 1 0x3 0x3 0x135f9d151133 0x5191ff95d5 0x113101131111311446101100011000000001101000f00113105579700000000005500000000110100070000000550500000055000550000000055050550a000000000000000000000110000000051010000000000012000000001100011000000000000000300110300000014f5000000200000000012000,
  .ofPacked 4 2 6 5 1 3 0x1 0x1 0x249249249 0x9249249 0x49209289249256048009000000261001009a812480000000090000002610000000012080000480090000002610482000000000000000090000002610000000012000000480090000000000010098000002440000080000002600,
  .ofPacked 4 2 6 5 2 1 0x3 0x3 0xd933991f3913 0x55d5d99995 0x444404440444444440004400084000000004004000100101001131000000000001100000000100100000000000440400000044000440000000040040550b00000000000000000000000000000005001000000000005b00000000110001100000000000000020010000000001100000000200000000010000,
  .ofPacked 4 2 6 5 2 1 0x3 0x3 0x111b13111939 0xd5ff199995 0x1113013109139531300013000110000000010010002001010057070000000000011000000000000000000000001b0d00000013000110000000010030130000000000000000000000013000000001001000000000001000000000130001100000000000000010010000000001300000000100000000010000,
  .ofPacked 4 2 6 5 2 2 0x5 0x1 0x554119455141020121110505 0x41654155114141410241 0x4141114100555522002241411141005555000000aaaa00000055550000000000000000550000550000001600001a0012000045450015000000000000000000000019190000000000000000000000000000000000000000000000414100410000000000006565000000515100000000000000005500005500051500000000000000000000000000000000000000000000000a0200000000000000000a000002000000000000000000000055000000000000000000656500000029210000000000000000000000000000000500000a0000000000000000001a1900000000000000000a0000000000000000000a00000000,
  .ofPacked 4 2 6 5 1 2 0x1 0x1 0x555555 0x55555 0xaa2a3aa280a02800020800110a2000003c00000000000a20000028000208a000000000003c0000000000090000803c00000008200000800020000200,
  .ofPacked 4 2 6 5 2 1 0x3 0x1 0x99911991f133 0x3b1d599999 0xc4440c4400c4440c4000c4000c800000000c0080000000000000000000000000000000000000000000000000004408000000000000000000000c0040000000000000000000000000000000000000000000000000000000000000f00000000000000000000030020000000000400000000200000000000000,
  .ofPacked 4 2 6 5 1 3 0x1 0x1 0x249249249 0x9249249 0x2490490092412002400480000010080000000120800000000000000000000000000090400000000480000010086c00000000000000000000000000000000000200000000000000000000000001c0000000000000140000006000,
  .ofPacked 4 2 6 5 2 1 0x1 0x1 0xff991f999991 0xfffff9f999 0xffff0fff00ffff0ff000ff000ff00000000f00f000000000000000000000000000000000000000000000000000ff0f000000000002100000000f00f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 6 5 2 2 0x1 0x1 0x228541410152414141414101 0x81918182914191414141 0x88888989008989aa000088889999008989000000aaaa00000088880000000000000000890000a9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000888800890000000000000000000000060500000000000000009900002a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 6 5 3 1 0x1 0x1 0x83c1e0f0783c1e0f0783c1e0f31 0x29349a4d269349a4d269391 0x28140a05029048241209040a05028140a41209048241209048241208140a05028180000000000041209048241028140a05029048241209040a05028140a41209048241209048241208140a05028180000000000041209048241028140a05029048241209040a05028140a41209048241209048241208140a05028180000000000041209048241028140a05029048241209040a05028140a41209048241209048241208140a05028180000000000041209048241028140a05029048241209040a05028140a41209048241209048241208140a05028180000000000041209048241028140a05029209048241200a05028140a48241209048209048241208140a05028180000000000048241209048]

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

theorem sym_cases (x : Fin 2) : x = O ∨ x = I := by revert x; decide

/-! ## Settling -/

/-- The run from `c` halts or enters the closed set. -/
abbrev Settles (c : Config 4 2) : Prop := Rank.Reaches machine (Rank.settled machineClosed) c

theorem settles_of_run {c c' : Config 4 2} (k : Nat) (e : run machine k c = c')
    (h : Settles c') : Settles c :=
  Rank.reaches_of_reaches ⟨k, e⟩ h

theorem hwf : machineClosed.wellFormed 2 = true := Mitm.wellFormed_of_check machineClosed_check

/-- Configurations that hold the same cells settle together. -/
theorem settles_same {q : Fin 4} {t t' : Tape 2} (h : t.Same t')
    (h' : Settles (.running q t')) : Settles (.running q t) :=
  (Rank.reaches_settled_congr hwf machine (c := .running q t) (c' := .running q t')
    ⟨rfl, h⟩).2 h'

/-! ## Words -/

/-- The blocks of the right half `Y` during a pass, nearest first: `t = 111`, `s = 110`. -/
inductive YB
  | t
  | s

def flatY : List YB → List (Fin 2)
  | [] => []
  | .t :: ys => I :: I :: I :: flatY ys
  | .s :: ys => I :: I :: O :: flatY ys

/-- The blocks a sweep leaves, grouped as the next pass reads them, nearest first:
    `z = 000`, `a = 100`, `b = 010`. -/
inductive GB
  | z
  | a
  | b

def flatG : List GB → List (Fin 2)
  | [] => []
  | .z :: gs => O :: O :: O :: flatG gs
  | .a :: gs => I :: O :: O :: flatG gs
  | .b :: gs => O :: I :: O :: flatG gs

theorem flatG_append : ∀ (gs hs : List GB) (r : List (Fin 2)),
    flatG (gs ++ hs) ++ r = flatG gs ++ (flatG hs ++ r)
  | [], _, _ => rfl
  | .z :: gs, hs, r => congrArg (fun l => O :: O :: O :: l) (flatG_append gs hs r)
  | .a :: gs, hs, r => congrArg (fun l => I :: O :: O :: l) (flatG_append gs hs r)
  | .b :: gs, hs, r => congrArg (fun l => O :: I :: O :: l) (flatG_append gs hs r)

theorem rep_snoc : ∀ (n : Nat) (g : GB), List.replicate n g ++ [g] = g :: List.replicate n g
  | 0, _ => rfl
  | n + 1, g => congrArg (g :: ·) (rep_snoc n g)

/-- The sweep's phase: `true` is `D`, `false` is `C`. -/
def st : Bool → Fin 4
  | true => sD
  | false => sC

/-- What a block of `Y` leaves, read in a phase. -/
def gOf : YB → Bool → GB
  | .t, _ => .z
  | .s, true => .a
  | .s, false => .b

/-- The phase after a sweep over blocks: every block has three cells and every cell flips it. -/
def phAfter : Bool → List YB → Bool
  | ph, [] => ph
  | ph, _ :: ys => phAfter (!ph) ys

/-- The blocks a sweep over `ys` leaves, nearest the head first. -/
def sweepG : Bool → List YB → List GB
  | _, [] => []
  | ph, b :: ys => sweepG (!ph) ys ++ [gOf b ph]

theorem sweepG_rep : ∀ (n : Nat) (ph : Bool),
    sweepG ph (List.replicate n .t) = List.replicate n .z
  | 0, _ => rfl
  | n + 1, ph => by
    show sweepG (!ph) (List.replicate n .t) ++ [GB.z] = GB.z :: List.replicate n .z
    rw [sweepG_rep n (!ph)]
    exact rep_snoc n .z

/-! ## The configurations -/

/-- `C` on a blank at the right end of the tape, with `w` to its left: the frontier. -/
def F (w : List (Fin 2)) : Prop := Settles (.running sC ⟨w, O, []⟩)

/-- `D` on the first cell of `u`, the rest of `u` to its left, `0 Y` to its right: the pass. -/
def P' (u Y : List (Fin 2)) : Prop := Settles (.running sD ⟨u.tail, u.headD O, O :: Y⟩)

/-- The sweep, in phase `ph`, on the first cell of `Y`, with `0 0 acc` to its left. -/
def SW (ph : Bool) (acc Y : List (Fin 2)) : Prop :=
  Settles (.running (st ph) ⟨O :: O :: acc, Y.headD O, Y.tail⟩)

/-! ## The frontier's prefix -/

theorem F_nil : F [] := ⟨18, rfl⟩
theorem F_O : F [O] := ⟨18, rfl⟩
theorem F_OO : F [O, O] := ⟨18, rfl⟩

/-- `0 1`: `A` reads the 1 and halts. -/
theorem F_OI (u : List (Fin 2)) : F (O :: I :: u) := ⟨3, rfl⟩

/-- `0 0 0`: a short bounce, and `A` halts on the 1 `B` wrote. -/
theorem F_OOO (u : List (Fin 2)) : F (O :: O :: O :: u) := ⟨18, rfl⟩

/-- `0 0 1`: `B` turns the 1 into a 0 and `D` starts the pass, with `0 111` on its right. -/
theorem F_OOI (u : List (Fin 2)) (h : P' u [I, I, I]) : F (O :: O :: I :: u) :=
  settles_of_run 4 (by cases u <;> rfl) h

/-- `1`: back at the frontier eight steps later, with `0 0` in front. -/
theorem F_I (u : List (Fin 2)) (h : F (O :: O :: I :: u)) : F (I :: u) :=
  settles_of_run 8 rfl h

/-! ## The pass -/

/-- `0 0 0`: nine steps, and `Y` gains `111`. -/
theorem run_000 (r Y : List (Fin 2)) :
    run machine 9 (.running sD ⟨O :: O :: r, O, O :: Y⟩) =
      .running sD ⟨r.tail, r.headD O, O :: I :: I :: I :: Y⟩ := by
  cases r <;> rfl

/-- `0 0 1`: three steps, and `Y` gains `110`. -/
theorem run_001 (r Y : List (Fin 2)) :
    run machine 3 (.running sD ⟨O :: I :: r, O, O :: Y⟩) =
      .running sD ⟨r.tail, r.headD O, O :: I :: I :: O :: Y⟩ := by
  cases r <;> rfl

/-- `1 0 1`: five steps, and `Y` gains `111`. -/
theorem run_101 (r Y : List (Fin 2)) :
    run machine 5 (.running sD ⟨O :: I :: r, I, O :: Y⟩) =
      .running sD ⟨r.tail, r.headD O, O :: I :: I :: I :: Y⟩ := by
  cases r <;> rfl

/-- `1 0 0`: eight steps to the start of the sweep, with `0 0 0 1` to its left. -/
theorem run_100 (r Y : List (Fin 2)) :
    run machine 8 (.running sD ⟨O :: O :: r, I, O :: Y⟩) =
      .running sD ⟨O :: O :: O :: I :: r, Y.headD O, Y.tail⟩ := by
  cases Y <;> rfl

/-- The same when the word ends after the `1`. -/
theorem run_100_nil (Y : List (Fin 2)) :
    run machine 8 (.running sD ⟨[], I, O :: Y⟩) =
      .running sD ⟨[O, O, O, I], Y.headD O, Y.tail⟩ := by
  cases Y <;> rfl

theorem run_100_O (Y : List (Fin 2)) :
    run machine 8 (.running sD ⟨[O], I, O :: Y⟩) =
      .running sD ⟨[O, O, O, I], Y.headD O, Y.tail⟩ := by
  cases Y <;> rfl

/-- `0 0` and then the end of the word: a `000` block on blanks. -/
theorem run_00_nil (Y : List (Fin 2)) :
    run machine 9 (.running sD ⟨[O], O, O :: Y⟩) = .running sD ⟨[], O, O :: I :: I :: I :: Y⟩ :=
  rfl

/-- `0 1`: `A` reads the 1 and halts. -/
theorem halt_01 (r Y : List (Fin 2)) : P' (O :: I :: r) Y := ⟨2, rfl⟩

/-- `1 1`: `A` reads the second 1 and halts. -/
theorem halt_11 (r Y : List (Fin 2)) : P' (I :: I :: r) Y := ⟨4, rfl⟩

/-- `D` on a blank at the left end with `0` to its right: the cycler that runs off to the
    left, in the closed set (`D:[0]0.*`) whatever the right half holds. -/
theorem p_nil (Y : List (Fin 2)) : P' [] Y := by
  refine ⟨0, ?_⟩
  obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hr : machineClosed.classR Y < 5 := machineClosed.classR_lt hR hdR Y
  have key : ∀ c : Fin 5, machineClosed.nonhalt 0 3 0 (machineClosed.dR c.val 0) = true := by
    decide +kernel
  exact key ⟨_, hr⟩

/-! ## The sweep -/

/-- A `111` block of `Y` leaves `000`. -/
theorem sw_t (ph : Bool) (acc r : List (Fin 2)) (h : SW (!ph) (O :: O :: O :: acc) r) :
    SW ph acc (I :: I :: I :: r) := by
  cases ph
  · exact settles_of_run 3 (by cases r <;> rfl) h
  · exact settles_of_run 3 (by cases r <;> rfl) h

/-- The `0` of a `110` block bounces once and leaves a mark, two cells back in phase `D`
    (`100`), three in phase `C` (`010`). -/
theorem sw_s (ph : Bool) (acc r : List (Fin 2)) (h : SW (!ph) (flatG [gOf .s ph] ++ acc) r) :
    SW ph acc (I :: I :: O :: r) := by
  cases ph
  · exact settles_of_run 9 (by cases r <;> rfl) h
  · exact settles_of_run 7 (by cases r <;> rfl) h

/-- One block of `Y`. -/
theorem sw_step (b : YB) (ph : Bool) (acc : List (Fin 2)) (ys : List YB)
    (h : SW (!ph) (flatG [gOf b ph] ++ acc) (flatY ys)) : SW ph acc (flatY (b :: ys)) := by
  cases b
  · exact sw_t ph acc (flatY ys) h
  · exact sw_s ph acc (flatY ys) h

/-- The last block, `111`: in phase `D` the head comes to the frontier with `0 0 0` in front,
    which halts; in phase `C` it comes back to the frontier with `0 0 1` in front. -/
theorem sw_end (ph : Bool) (acc : List (Fin 2)) (h : F (O :: O :: I :: O :: O :: O :: acc)) :
    SW ph acc [I, I, I] := by
  cases ph
  · exact settles_of_run 8 rfl h
  · exact settles_of_run 3 rfl (F_OOO (O :: O :: acc))

/-- The sweep over `Y`, block by block. -/
theorem sweep : ∀ (ys : List YB) (ph : Bool) (acc : List (Fin 2)),
    SW (phAfter ph ys) (flatG (sweepG ph ys) ++ acc) [I, I, I] →
      SW ph acc (flatY (ys ++ [.t]))
  | [], _, _, h => h
  | b :: ys, ph, acc, h => by
    have h' : SW (phAfter (!ph) ys) (flatG (sweepG (!ph) ys) ++ (flatG [gOf b ph] ++ acc))
        [I, I, I] := by
      rw [← flatG_append]
      exact h
    exact sw_step b ph acc (ys ++ [.t]) (sweep ys (!ph) _ h')

/-! ## Three rounds -/

/-- A pass over `000` blocks. -/
theorem pass_z : ∀ (m : Nat) (r Y : List (Fin 2)), (∀ Y', P' r Y') →
    P' (flatG (List.replicate m .z) ++ r) Y
  | 0, _, Y, h => h Y
  | m + 1, r, _, h => settles_of_run 9 (run_000 _ _) (pass_z m r _ h)

/-- Round 3: only `000` blocks before the `0 1` that closes the word read in round 1. -/
theorem round3 (m : Nat) (v : List (Fin 2)) :
    F (O :: O :: I :: (flatG (List.replicate m .z) ++ O :: I :: v)) :=
  F_OOI _ (pass_z m _ _ (fun Y => halt_01 v Y))

/-- The pass of round 2, over the blocks a sweep left, with `Y` all `111`s. -/
theorem pass2 : ∀ (gs : List GB) (n : Nat) (v : List (Fin 2)),
    P' (flatG gs ++ O :: I :: v) (flatY (List.replicate n .t ++ [.t]))
  | [], _, v => halt_01 v _
  | .z :: gs, n, v => settles_of_run 9 (run_000 _ _) (pass2 gs (n + 1) v)
  | .b :: gs, _, v => halt_01 _ _
  | .a :: gs, n, v => by
    have hF : F (O :: O :: I :: O :: O :: O ::
        (flatG (sweepG true (List.replicate n .t)) ++ O :: I :: (flatG gs ++ O :: I :: v))) := by
      rw [sweepG_rep]
      exact round3 (n + 1) (flatG gs ++ O :: I :: v)
    exact settles_of_run 8 (run_100 _ _)
      (sweep (List.replicate n .t) true (O :: I :: (flatG gs ++ O :: I :: v)) (sw_end _ _ hF))

/-- Round 2: the frontier after a sweep of round 1. -/
theorem round2 (gs : List GB) (v : List (Fin 2)) :
    F (O :: O :: I :: (flatG gs ++ O :: I :: v)) :=
  F_OOI _ (pass2 gs 0 v)

/-- A `100` block in round 1: the sweep, then round 2. -/
theorem case100 (r : List (Fin 2)) (ys : List YB) :
    SW true (O :: I :: r) (flatY (ys ++ [.t])) :=
  sweep ys true (O :: I :: r) (sw_end _ _ (round2 (.z :: sweepG true ys) r))

/-- Three cells of the pass of round 1, given the rest. -/
theorem step1 (x y z : Fin 2) (r : List (Fin 2)) (ys : List YB)
    (ih : ∀ ys' : List YB, P' r (flatY (ys' ++ [.t]))) :
    P' (x :: y :: z :: r) (flatY (ys ++ [.t])) := by
  rcases sym_cases x with rfl | rfl <;> rcases sym_cases y with rfl | rfl
  · rcases sym_cases z with rfl | rfl
    · exact settles_of_run 9 (run_000 _ _) (ih (.t :: ys))
    · exact settles_of_run 3 (run_001 _ _) (ih (.s :: ys))
  · exact halt_01 _ _
  · rcases sym_cases z with rfl | rfl
    · exact settles_of_run 8 (run_100 _ _) (case100 r ys)
    · exact settles_of_run 5 (run_101 _ _) (ih (.t :: ys))
  · exact halt_11 _ _

/-- A word of one cell. -/
theorem short1 (x : Fin 2) (ys : List YB) : P' [x] (flatY (ys ++ [.t])) := by
  rcases sym_cases x with rfl | rfl
  · exact p_nil _
  · exact settles_of_run 8 (run_100_nil _) (case100 [] ys)

/-- A word of two cells. -/
theorem short2 (x y : Fin 2) (ys : List YB) : P' [x, y] (flatY (ys ++ [.t])) := by
  rcases sym_cases x with rfl | rfl <;> rcases sym_cases y with rfl | rfl
  · exact settles_of_run 9 (run_00_nil _) (p_nil _)
  · exact halt_01 _ _
  · exact settles_of_run 8 (run_100_O _) (case100 [] ys)
  · exact halt_11 _ _

/-- The pass of round 1, over any word. -/
theorem pass1 : ∀ (u : List (Fin 2)) (ys : List YB), P' u (flatY (ys ++ [.t]))
  | [], _ => p_nil _
  | [x], ys => short1 x ys
  | [x, y], ys => short2 x y ys
  | x :: y :: z :: r, ys => step1 x y z r ys (fun ys' => pass1 r ys')

/-- Every frontier configuration halts or enters the closed set. -/
theorem frontier (w : List (Fin 2)) : F w := by
  cases w with
  | nil => exact F_nil
  | cons x w =>
    rcases sym_cases x with rfl | rfl
    · cases w with
      | nil => exact F_O
      | cons y w =>
        rcases sym_cases y with rfl | rfl
        · cases w with
          | nil => exact F_OO
          | cons z u =>
            rcases sym_cases z with rfl | rfl
            · exact F_OOO u
            · exact F_OOI u (pass1 u [])
        · exact F_OI w
    · exact F_I w (F_OOI w (pass1 w []))

/-! ## The exempt classes -/

theorem machineExempt_spec : ∀ (a : Fin 6) (q : Fin 4) (s : Fin 2) (b : Fin 5),
    machineExempt a.val q.val s.val b.val = true →
      s = O ∧ b.val = 0 ∧ (q = sC ∨ (q = sD ∧ (a.val = 1 ∨ a.val = 3))) := by
  decide +kernel

theorem dL_one : ∀ (a : Fin 6) (x : Fin 2),
    (machineClosed.dL a.val x.val = 1 ∨ machineClosed.dL a.val x.val = 3) → x = I := by
  decide +kernel

/-- The left classes `1` and `3` are the words with a 1 nearest the head. -/
theorem left_of_class (l : List (Fin 2)) (h : machineClosed.classL l = 1 ∨ machineClosed.classL l = 3) :
    ∃ l', l = I :: l' := by
  obtain ⟨hL, _, hdL, _, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  cases l with
  | nil => rcases h with h | h <;> exact absurd h (by decide)
  | cons x l =>
    have hl : machineClosed.classL l < 6 := machineClosed.classL_lt hL hdL l
    have hx := dL_one ⟨_, hl⟩ x h
    subst hx
    exact ⟨l, rfl⟩

/-- Right class `0` is the blank half-tape. -/
theorem blank_of_classR : ∀ r : List (Fin 2), machineClosed.classR r = 0 → SameCells r []
  | [], _ => SameCells.refl _
  | x :: r, h => by
    obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have hr : machineClosed.classR r < 5 := machineClosed.classR_lt hR hdR r
    have key : ∀ (b : Fin 5) (x : Fin 2), machineClosed.dR b.val x.val = 0 → b.val = 0 ∧ x = O := by
      decide +kernel
    obtain ⟨hb, hx⟩ := key ⟨_, hr⟩ x h
    subst hx
    exact SameCells.blank_cons (blank_of_classR r hb)

/-- Every configuration in a class of `machineExempt` halts or enters the closed set. -/
theorem exempt_settles (q : Fin 4) (t : Tape 2)
    (h : (machineClosed.mark machineExempt).inN q t = true) : Settles (.running q t) := by
  rw [Mitm.mark_inN] at h
  obtain ⟨hL, hR, hdL, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hl : machineClosed.classL t.left < 6 := machineClosed.classL_lt hL hdL t.left
  have hr : machineClosed.classR t.right < 5 := machineClosed.classR_lt hR hdR t.right
  obtain ⟨hs, hb, hq⟩ := machineExempt_spec ⟨_, hl⟩ q t.head ⟨_, hr⟩ h
  cases t with
  | mk l hd r =>
    have hs' : hd = O := hs
    subst hs'
    have hr' : SameCells r [] := blank_of_classR r hb
    rcases hq with rfl | ⟨rfl, ha⟩
    · exact settles_same (t' := ⟨l, O, []⟩) ⟨rfl, SameCells.refl _, hr'⟩ (frontier l)
    · obtain ⟨l', rfl⟩ := left_of_class l ha
      exact settles_same (t' := ⟨I :: l', O, []⟩) ⟨rfl, SameCells.refl _, hr'⟩ ⟨2, rfl⟩

/-! ## The result -/

/-- Run the machine until it halts or enters `machineClosed`, and say which. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check exempt_settles)

/-- `1LB---_1RC0LD_1LD0RD_1LA0RC` halts from a configuration exactly when `decider` says so. -/
theorem decided_table : MachineDecidedBy machine decider :=
  machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check exempt_settles

/-- `machine` is the table of code 4,125,080,097, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 4125080097 := by decide +kernel

/-- The same theorem for the machine of the hole's code. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 4125080097) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Narrow.N2

#print axioms Decidability.M4N2.Narrow.N2.decided
