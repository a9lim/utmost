import Utmost

/-!
# `1LA2LB0RA_1RA1LA---` is decided

Work in progress: the header is written when the proof is complete.
-/

namespace Decidability.M2N3.Shift1

/-- Standard-format TM (2, 3): `1LA2LB0RA_1RA1LA---` -/
def machine : Utmost.TM 2 3 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨2, by omega⟩ .L ⟨1, by omega⟩
  | 0, 2 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 1, 2 => .halt
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 2 3 4 3
    [0, 0, 1, 1, 2, 3, 3, 1, 3, 3, 3, 3]
    [0, 1, 2, 2, 2, 2, 2, 2, 2]
    0x381c01c7fff

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `A:.*[0]1`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 2 3 3 0x80002000080002

def machineRank : List Utmost.Level := [
  .ofPacked 2 3 4 3 1 2 0x1 0x1 0x555555 0x15555 0x1a69555101a6150120004d4540000000000,
  .ofPacked 2 3 4 3 2 1 0x1 0x3 0x7557b1791999 0x157379115 0x700f0057553550d000100b00131000100000000b00130135000000000000000000000,
  .ofPacked 2 3 4 3 2 1 0x1 0x3 0x9b1975911999 0x557d79bf5 0x10010011215710d00050050096a000100000000200110177000000000000000000000,
  .ofPacked 2 3 4 3 1 2 0x1 0x1 0x555555 0x15555 0x20829aa002082d020000824a00000000000,
  .ofPacked 2 3 4 3 2 1 0x1 0x1 0x9119139f5999 0x93f3d9159 0x300300320335300000300300300000300000000f00f007f0000000000000000000000,
  .ofPacked 2 3 4 3 1 2 0x1 0x1 0x555555 0x15555 0x8140000000000000000100000000000,
  .ofPacked 2 3 4 3 2 1 0x1 0x1 0x9b59b79b3999 0x559999999 0x500000000400500000400100100000600000000100100400000000000000000000000,
  .ofPacked 2 3 4 3 1 2 0x1 0x1 0x555555 0x15555 0x10820800000820000000820800000000000,
  .ofPacked 2 3 4 3 2 1 0x1 0x1 0x911913913999 0xdd9999999 0x200200700100000000200300000000000000200300700000000000000000000000,
  .ofPacked 2 3 4 3 1 2 0x1 0x1 0x555555 0x15555 0x20400000820000000c10000000000000,
  .ofPacked 2 3 4 3 2 1 0x1 0x1 0x997999999999 0x919999999 0x500000000000000000000000000000000000000000000000000000000]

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

/-- The states. -/
abbrev A : Fin 2 := 0
abbrev B : Fin 2 := 1

/-- The symbols. -/
abbrev O : Fin 3 := 0
abbrev I : Fin 3 := 1
abbrev Z : Fin 3 := 2

theorem tA0 : machine.trans A O = .step I .L A := rfl
theorem tA1 : machine.trans A I = .step Z .L B := rfl
theorem tA2 : machine.trans A Z = .step O .R A := rfl
theorem tB0 : machine.trans B O = .step I .R A := rfl
theorem tB1 : machine.trans B I = .step I .L A := rfl
theorem tB2 : machine.trans B Z = .halt := rfl

/-! ## Rounds

Left half-tapes are lists with the nearest cell first. -/

/-- A round start: `A` on a 0 with `l` to its left and a 1 and blanks to its
    right. -/
def RS (l : List (Fin 3)) : Config 2 3 := .running A (Tape.atR l [O, I])

/-- The walk has come to `X` in `A`, leaving `g` and the frontier 1 behind. -/
def WE (X g : List (Fin 3)) : Config 2 3 := .running A (Tape.atL X (g ++ [I]))

/-- The walk has come to `X` in `B`: the cell behind the head is the first 1
    of a pair, written as 2, and then come `g` and the frontier 1. -/
def WO (X g : List (Fin 3)) : Config 2 3 := .running B (Tape.atL X (Z :: (g ++ [I])))

/-- The run back. `A` with a 0 behind it on the first cell of `g`, the
    frontier 1 after `g`: it carries the 0 through to the frontier, where the
    next round starts with `G` nearest the head. -/
def Back (g G : List (Fin 3)) : Prop :=
  ∀ Y, Reaches machine (.running A (Tape.atR (O :: Y) (g ++ [I]))) (RS (G ++ Y))

theorem back_nil : Back [] [I] := by
  intro Y
  have s1 := Reaches.atR_left machine tA1 (O :: Y) []
  have s2 := Reaches.atL_right machine tB0 Y [Z]
  have s3 := Reaches.atR_right machine tA2 (I :: Y) []
  have s4 := Reaches.atR_nil_left machine tA0 (O :: I :: Y)
  exact s1.trans (s2.trans (s3.trans s4))

/-- A 1 moves one cell back. -/
theorem back_one {g G : List (Fin 3)} (h : Back g G) : Back (I :: g) (G ++ [I]) := by
  intro Y
  have s1 := Reaches.atR_left machine tA1 (O :: Y) (g ++ [I])
  have s2 := Reaches.atL_right machine tB0 Y (Z :: (g ++ [I]))
  have s3 := Reaches.atR_right machine tA2 (I :: Y) (g ++ [I])
  have s4 := h (I :: Y)
  rw [List.append_assoc]
  exact s1.trans (s2.trans (s3.trans s4))

/-- A 2 is erased. -/
theorem back_two {g G : List (Fin 3)} (h : Back g G) : Back (Z :: g) (G ++ [O]) := by
  intro Y
  have s1 := Reaches.atR_right machine tA2 (O :: Y) (g ++ [I])
  have s2 := h (O :: Y)
  rw [List.append_assoc]
  exact s1.trans s2

/-! ## The tail

What the rounds have written right of the word they started from. -/

/-- `c` copies of a block. -/
def rep (b : List (Fin 3)) : Nat → List (Fin 3)
  | 0 => []
  | c + 1 => b ++ rep b c

theorem rep_comm (b : List (Fin 3)) (c : Nat) : rep b c ++ b = b ++ rep b c := by
  induction c with
  | zero => simp [rep]
  | succ c ih =>
    show (b ++ rep b c) ++ b = b ++ (b ++ rep b c)
    rw [List.append_assoc, ih]

/-- `(0 1)(1 0 1)^c = (0 1 1)^c (0 1)`. -/
theorem shift_blocks (c : Nat) : O :: I :: rep [I, O, I] c = rep [O, I, I] c ++ [O, I] := by
  induction c with
  | zero => rfl
  | succ c ih =>
    show O :: I :: I :: (O :: I :: rep [I, O, I] c) = O :: I :: I :: (rep [O, I, I] c ++ [O, I])
    rw [ih]

/-- The walk over `(0 1 1)^c` leaves `(1 2 1)^c`. -/
theorem walk_blocks (c : Nat) (X R : List (Fin 3)) :
    Reaches machine (.running A (Tape.atL (rep [O, I, I] c ++ X) R))
      (.running A (Tape.atL X (rep [I, Z, I] c ++ R))) := by
  induction c generalizing R with
  | zero => exact Reaches.refl _ _
  | succ c ih =>
    have s1 := Reaches.atL_left machine tA0 (I :: I :: (rep [O, I, I] c ++ X)) R
    have s2 := Reaches.atL_left machine tA1 (I :: (rep [O, I, I] c ++ X)) (I :: R)
    have s3 := Reaches.atL_left machine tB1 (rep [O, I, I] c ++ X) (Z :: I :: R)
    have s4 := ih (I :: Z :: I :: R)
    have e : rep [I, Z, I] c ++ I :: Z :: I :: R = rep [I, Z, I] (c + 1) ++ R := by
      show rep [I, Z, I] c ++ ([I, Z, I] ++ R) = ([I, Z, I] ++ rep [I, Z, I] c) ++ R
      rw [← List.append_assoc, rep_comm]
    rw [e] at s4
    exact s1.trans (s2.trans (s3.trans s4))

/-- The run back over `(1 2 1)^c` leaves `(1 0 1)^c`. -/
theorem back_marks {g G : List (Fin 3)} (h : Back g G) (c : Nat) :
    Back (rep [I, Z, I] c ++ g) (G ++ rep [I, O, I] c) := by
  induction c with
  | zero => simpa [rep] using h
  | succ c ih =>
    have h3 := back_one (back_two (back_one ih))
    have e : (((G ++ rep [I, O, I] c) ++ [I]) ++ [O]) ++ [I] = G ++ rep [I, O, I] (c + 1) := by
      show _ = G ++ ([I, O, I] ++ rep [I, O, I] c)
      rw [← rep_comm]
      simp [List.append_assoc]
    rw [e] at h3
    exact h3

/-- The forms of the tail at a round start, nearest cell first. In tape order
    they are `(0 1 1)^c 1 1`, `1 0 (0 1 1)^c 1 1` and `0 (0 1 1)^c 1 1`, and
    nothing before the first round. -/
inductive Tail : List (Fin 3) → Prop
  | nil : Tail []
  | even (c : Nat) : Tail (I :: I :: rep [O, I, I] c)
  | odd (c : Nat) : Tail (I :: I :: (rep [O, I, I] c ++ [O, I]))
  | zero (c : Nat) : Tail (I :: I :: (rep [O, I, I] c ++ [O]))

/-- From a round start the walk passes the frontier and `c` blocks. -/
theorem walk_tail (c : Nat) (Y : List (Fin 3)) :
    Reaches machine (RS (I :: I :: (rep [O, I, I] c ++ Y)))
      (.running A (Tape.atL Y ((rep [I, Z, I] c ++ [I, Z, I]) ++ [I]))) := by
  have s1 := Reaches.atR_left machine tA0 (I :: I :: (rep [O, I, I] c ++ Y)) [I]
  have s2 := Reaches.atL_left machine tA1 (I :: (rep [O, I, I] c ++ Y)) [I, I]
  have s3 := Reaches.atL_left machine tB1 (rep [O, I, I] c ++ Y) [Z, I, I]
  have s4 := walk_blocks c Y [I, Z, I, I]
  rw [List.append_assoc]
  exact s1.trans (s2.trans (s3.trans s4))

/-- The run back over what `walk_tail` leaves. -/
theorem back_tail (c : Nat) :
    Back (rep [I, Z, I] c ++ [I, Z, I]) (I :: I :: (rep [O, I, I] c ++ [O, I])) := by
  have h := back_marks (back_one (back_two (back_one back_nil))) c
  have e : ((([I] ++ [I]) ++ [O]) ++ [I]) ++ rep [I, O, I] c =
      I :: I :: (rep [O, I, I] c ++ [O, I]) := by
    show I :: I :: (O :: I :: rep [I, O, I] c) = _
    rw [shift_blocks]
  rw [e] at h
  exact h

theorem tail_next (c : Nat) :
    (I :: I :: (rep [O, I, I] c ++ [O, I])) ++ [I] = I :: I :: rep [O, I, I] (c + 1) := by
  show I :: I :: ((rep [O, I, I] c ++ [O, I]) ++ [I]) = I :: I :: ([O, I, I] ++ rep [O, I, I] c)
  rw [List.append_assoc, ← rep_comm]
  rfl

end Decidability.M2N3.Shift1
