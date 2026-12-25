import Utmost

/-!
# `1LA2LB0RA_1RA1LA---` is decided

One of the machines of `decidability/targets/2x3-docket.md` for which the
search finds a closed set and no rank. `A`: 0 → 1LA, 1 → 2LB, 2 → 0RA. `B`:
0 → 1RA, 1 → 1LA, 2 halts.

**Rounds.** A round starts with `A` on a 0, a 1 and blanks to its right
(`RS`). `A` walks left: it turns a 0 into 1 and goes on; on a 1 it writes 2
and `B` looks at the next cell, where a 1 is kept and the walk goes on in
`A`, a 0 ends the walk and a 2 halts the machine; on a 2 it writes 0 and the
walk ends. The walk ends with `A` on the cell to the right of a 0 and moving
right. With a 0 behind it `A` moves a 1 one cell back and erases a 2 (`Back`),
so the 0 travels to the frontier, where `A` writes a 1 beyond it and the next
round starts.

**The tail.** What the rounds add at the right has three forms
(`Tail`), which follow each other in a cycle, and every walk passes a tail:
in `A` from two of the forms and in `B` from the third (`passes_tail`). So
every walk reaches the word the rounds started from.

**The word.** A cell of the word that holds 0 or 1 lets a walk through unless
it holds 0 and the walk comes in `B`. Then the walk ends there and the cell
holds 1 at the next round, so the next walk to reach it goes through. By
induction on the number of such cells between the tail and a cell further
left, every stretch of them is passed after finitely many rounds (`passes`;
the bound that comes out is exponential in the length, the true number of
rounds is linear by experiment). The walk that passes all of them up to the
nearest 2 halts, in `B`, or erases the 2, in `A`. With no 2 left of the head
the configuration is in the closed set (`settles_frame`).

The machine is decided by the three-part certificate of `Utmost/Exempt.lean`:

- `machineClosed`, a closed set of configurations that never halt; it holds
  every configuration of `A` with no 2 left of the head;
- `machineExempt`, the round starts with any left half-tape, with the proof
  above that each of them halts or enters `machineClosed`
  (`exempt_settles`);
- `machineRank`, a rank that falls at every step between configurations
  outside both, which takes a configuration in mid-round, or one that is in
  no round, to a round start, a halt or the closed set.

`decided` is the result. The definitions from `machine` to
`machine_decided_of_exempt` are the output of

```bash
cargo run --release -- rank '1LA2LB0RA_1RA1LA---' --exempt 'A:.*[0]1' --splits 1 --lean machine
```

unchanged. `Decidability/M2N3/Shift2.lean` is the same proof for
`1LA2LB0RA_1RA2LA---`.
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

/-- The walk over `c` blocks, `1 1 0` in tape order, leaves `1 2 1` for each. -/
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

/-- The run back over `(1 2 1)^c` leaves `(1 0 1)^c`, in tape order. -/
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
    they are `(1 1 0)^c 1 1`, `1 0 (1 1 0)^c 1 1` and `0 (1 1 0)^c 1 1`, and
    nothing before the first round. A walk passes the first and the third in
    `A` and the second in `B`. -/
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

/-! ## Frames

A frame is what stands between the head at a round start and some cell
further left: a tail, and beyond it up to `n` cells of the word that hold 0
or 1. -/

inductive Frame : Nat → List (Fin 3) → Prop
  | tail {n : Nat} {F : List (Fin 3)} : Tail F → Frame n F
  | snocO {n : Nat} {F : List (Fin 3)} : Frame n F → Frame (n + 1) (F ++ [O])
  | snocI {n : Nat} {F : List (Fin 3)} : Frame n F → Frame (n + 1) (F ++ [I])

theorem Frame.succ {n : Nat} {F : List (Fin 3)} (h : Frame n F) : Frame (n + 1) F := by
  induction h with
  | tail t => exact .tail t
  | snocO _ ih => exact .snocO ih
  | snocI _ ih => exact .snocI ih

/-- From `c` a walk gets through to `X`, in `A` or in `B`, and what it leaves
    behind runs back to a frame of at most `n` cells. A walk that arrives in
    `B` has a cell pending: if the first cell of `X` is a 0 the walk ends
    there and that cell is dropped, and if it is a 1 the cell stays, as a
    0. -/
def Passes (c : Config 2 3) (n : Nat) (X : List (Fin 3)) : Prop :=
  (∃ g G, Reaches machine c (WE X g) ∧ Back g G ∧ Frame n G) ∨
  (∃ g G, Reaches machine c (WO X g) ∧ Back g G ∧ Frame n G ∧ Frame n (G ++ [O]))

/-- Every walk passes a tail, and the tail it leaves is the next form. -/
theorem passes_tail {F : List (Fin 3)} (h : Tail F) (n : Nat) (X : List (Fin 3)) :
    Passes (RS (F ++ X)) n X := by
  cases h with
  | nil =>
    exact .inl ⟨[I], [I, I], Reaches.atR_left machine tA0 X [I], back_one back_nil,
      .tail (.even 0)⟩
  | even c =>
    exact .inl ⟨_, _, walk_tail c X, back_tail c, .tail (.odd c)⟩
  | odd c =>
    have e : (I :: I :: (rep [O, I, I] c ++ [O, I])) ++ X =
        I :: I :: (rep [O, I, I] c ++ O :: I :: X) := by simp
    rw [e]
    have s1 := walk_tail c (O :: I :: X)
    have s2 := Reaches.atL_left machine tA0 (I :: X) ((rep [I, Z, I] c ++ [I, Z, I]) ++ [I])
    have s3 := Reaches.atL_left machine tA1 X (I :: ((rep [I, Z, I] c ++ [I, Z, I]) ++ [I]))
    refine .inr ⟨I :: (rep [I, Z, I] c ++ [I, Z, I]), _, s1.trans (s2.trans s3),
      back_one (back_tail c), ?_, ?_⟩
    · rw [tail_next]
      exact .tail (.even (c + 1))
    · rw [tail_next]
      exact .tail (.zero (c + 1))
  | zero c =>
    have e : (I :: I :: (rep [O, I, I] c ++ [O])) ++ X =
        I :: I :: (rep [O, I, I] c ++ O :: X) := by simp
    rw [e]
    have s1 := walk_tail c (O :: X)
    have s2 := Reaches.atL_left machine tA0 X ((rep [I, Z, I] c ++ [I, Z, I]) ++ [I])
    refine .inl ⟨I :: (rep [I, Z, I] c ++ [I, Z, I]), _, s1.trans s2, back_one (back_tail c), ?_⟩
    rw [tail_next]
    exact .tail (.even (c + 1))

/-- A walk that has come to a 1 goes on past it. -/
theorem passes_one {c : Config 2 3} {n : Nat} {X : List (Fin 3)} (h : Passes c n (I :: X)) :
    Passes c (n + 1) X := by
  rcases h with ⟨g, G, hr, hb, hG⟩ | ⟨g, G, hr, hb, _, hGO⟩
  · exact .inr ⟨g, G, hr.trans (Reaches.atL_left machine tA1 X (g ++ [I])), hb, hG.succ,
      .snocO hG⟩
  · exact .inl ⟨I :: Z :: g, _, hr.trans (Reaches.atL_left machine tB1 X (Z :: (g ++ [I]))),
      back_one (back_two hb), .snocI hGO⟩

/-- Every frame is passed after finitely many rounds. A walk that comes to a
    0 in `A` goes on. One that comes to it in `B` ends there, and the 0 is a
    1 at the next round, so the walk that next passes the frame to its right
    goes on. -/
theorem passes : ∀ (n : Nat) (F X : List (Fin 3)), Frame n F → Passes (RS (F ++ X)) n X
  | _, _, X, .tail t => passes_tail t _ X
  | n + 1, _, X, .snocI (F := F) hF => by
    rw [List.append_assoc]
    exact passes_one (passes n F (I :: X) hF)
  | n + 1, _, X, .snocO (F := F) hF => by
    rw [List.append_assoc]
    rcases passes n F (O :: X) hF with ⟨g, G, hr, hb, hG⟩ | ⟨g, G, hr, hb, hG, _⟩
    · exact .inl ⟨I :: g, _, hr.trans (Reaches.atL_left machine tA0 X (g ++ [I])), back_one hb,
        .snocI hG⟩
    · have s1 := Reaches.atL_right machine tB0 X (Z :: (g ++ [I]))
      have s2 := Reaches.atR_right machine tA2 (I :: X) (g ++ [I])
      have s3 := hb (I :: X)
      have hr' := hr.trans (s1.trans (s2.trans s3))
      rcases passes n G (I :: X) hG with ⟨g2, G2, hr2, hb2, hG2⟩ | ⟨g2, G2, hr2, hb2, hG2, hG2O⟩
      · exact passes_one (.inl ⟨g2, G2, hr'.trans hr2, hb2, hG2⟩)
      · exact passes_one (.inr ⟨g2, G2, hr'.trans hr2, hb2, hG2, hG2O⟩)

/-! ## The classes of the certificate -/

abbrev Settles (c : Config 2 3) : Prop := Rank.Reaches machine (Rank.settled machineClosed) c

theorem settles_of_reaches {c c' : Config 2 3} (h : Reaches machine c c') (h' : Settles c') :
    Settles c :=
  Rank.reaches_of_reaches h h'

theorem settles_of_halts {c : Config 2 3} (h : Halts machine c) : Settles c :=
  Rank.reaches_settled_of_halts machineClosed machine c h

theorem symbol_cases (x : Fin 3) : x = O ∨ x = I ∨ x = Z := by revert x; decide

/-- State 0 of the left automaton is "no 2 so far": blocks of 0s and 1s keep
    it. -/
theorem classL_rep (c : Nat) (Y : List (Fin 3)) (h : machineClosed.classL Y = 0) :
    machineClosed.classL (rep [O, I, I] c ++ Y) = 0 := by
  induction c with
  | zero => exact h
  | succ c ih =>
    show machineClosed.dL (machineClosed.dL (machineClosed.dL
      (machineClosed.classL (rep [O, I, I] c ++ Y)) (I : Fin 3).val) (I : Fin 3).val)
      (O : Fin 3).val = 0
    rw [ih]
    rfl

/-- A frame holds no 2: before a half-tape of class 0 it is of class 0. -/
theorem frame_classL {n : Nat} {F : List (Fin 3)} (h : Frame n F) :
    ∀ Y : List (Fin 3), machineClosed.classL Y = 0 → machineClosed.classL (F ++ Y) = 0 := by
  induction h with
  | tail t =>
    intro Y hY
    cases t with
    | nil => exact hY
    | even c =>
      show machineClosed.dL (machineClosed.dL (machineClosed.classL (rep [O, I, I] c ++ Y))
        (I : Fin 3).val) (I : Fin 3).val = 0
      rw [classL_rep c Y hY]
      rfl
    | odd c =>
      have hY' : machineClosed.classL (O :: I :: Y) = 0 := by
        show machineClosed.dL (machineClosed.dL (machineClosed.classL Y) (I : Fin 3).val)
          (O : Fin 3).val = 0
        rw [hY]
        rfl
      show machineClosed.dL (machineClosed.dL
        (machineClosed.classL ((rep [O, I, I] c ++ [O, I]) ++ Y)) (I : Fin 3).val)
        (I : Fin 3).val = 0
      rw [List.append_assoc, classL_rep c ([O, I] ++ Y) hY']
      rfl
    | zero c =>
      have hY' : machineClosed.classL (O :: Y) = 0 := by
        show machineClosed.dL (machineClosed.classL Y) (O : Fin 3).val = 0
        rw [hY]
        rfl
      show machineClosed.dL (machineClosed.dL
        (machineClosed.classL ((rep [O, I, I] c ++ [O]) ++ Y)) (I : Fin 3).val)
        (I : Fin 3).val = 0
      rw [List.append_assoc, classL_rep c ([O] ++ Y) hY']
      rfl
  | snocO _ ih =>
    intro Y hY
    rw [List.append_assoc]
    refine ih _ ?_
    show machineClosed.dL (machineClosed.classL Y) (O : Fin 3).val = 0
    rw [hY]
    rfl
  | snocI _ ih =>
    intro Y hY
    rw [List.append_assoc]
    refine ih _ ?_
    show machineClosed.dL (machineClosed.classL Y) (I : Fin 3).val = 0
    rw [hY]
    rfl

theorem classL_lt (l : List (Fin 3)) : machineClosed.classL l < 4 := by
  induction l with
  | nil => decide
  | cons x xs ih =>
    have hc : machineClosed.classL xs = 0 ∨ machineClosed.classL xs = 1 ∨
        machineClosed.classL xs = 2 ∨ machineClosed.classL xs = 3 := by omega
    show machineClosed.dL (machineClosed.classL xs) x.val < 4
    rcases hc with hc | hc | hc | hc <;> rcases symbol_cases x with rfl | rfl | rfl <;>
      rw [hc] <;> decide

/-- The right automaton has three states: `0` blank, `1` a single 1 next to
    the head and blanks beyond, `2` anything else. -/
theorem classR_spec (r : List (Fin 3)) :
    (machineClosed.classR r = 0 → SameCells r []) ∧
      (machineClosed.classR r = 1 → SameCells r [I]) ∧ machineClosed.classR r < 3 := by
  induction r with
  | nil => exact ⟨fun _ => SameCells.refl _, fun h => absurd h (by decide), by decide⟩
  | cons x xs ih =>
    obtain ⟨h0, _, hlt⟩ := ih
    have hc : machineClosed.classR xs = 0 ∨ machineClosed.classR xs = 1 ∨
        machineClosed.classR xs = 2 := by omega
    show (machineClosed.dR (machineClosed.classR xs) x.val = 0 → _) ∧
      (machineClosed.dR (machineClosed.classR xs) x.val = 1 → _) ∧
      machineClosed.dR (machineClosed.classR xs) x.val < 3
    rcases hc with hc | hc | hc <;> rcases symbol_cases x with rfl | rfl | rfl <;> rw [hc]
    · exact ⟨fun _ => (h0 hc).blank_cons, fun h => absurd h (by decide), by decide⟩
    · exact ⟨fun h => absurd h (by decide), fun _ => (h0 hc).cons I, by decide⟩
    all_goals exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), by decide⟩

/-- The classes `machineExempt` marks: the round starts. -/
theorem machineExempt_spec : ∀ (a : Fin 4) (q : Fin 2) (s : Fin 3) (b : Fin 3),
    machineExempt a.val q.val s.val b.val = true → q = A ∧ s = O ∧ b.val = 1 := by
  decide

/-- The closed set holds the round starts with no 2 left of the head. -/
theorem closed_start : machineClosed.nonhalt 0 (A : Fin 2).val (O : Fin 3).val 1 = true := by
  decide

/-! ## Every round start halts or enters the closed set -/

/-- By induction on the word left of a frame. A 0 or a 1 joins the frame. At
    a 2 the walk that passes the frame halts if it comes in `B`, and erases
    the 2 if it comes in `A`: the next round starts with a frame before the
    rest of the word. With no word left there is no 2 left of the head. -/
theorem settles_frame : ∀ (P : List (Fin 3)) (n : Nat) (F : List (Fin 3)),
    Frame n F → Settles (RS (F ++ P))
  | [], _, F, hF => by
    refine ⟨0, ?_⟩
    show machineClosed.nonhalt (machineClosed.classL (F ++ [])) (A : Fin 2).val (O : Fin 3).val
      (machineClosed.classR [I]) = true
    rw [frame_classL hF [] rfl]
    exact closed_start
  | x :: P, n, F, hF => by
    rcases symbol_cases x with rfl | rfl | rfl
    · have h := settles_frame P (n + 1) (F ++ [O]) (.snocO hF)
      rw [List.append_assoc] at h
      exact h
    · have h := settles_frame P (n + 1) (F ++ [I]) (.snocI hF)
      rw [List.append_assoc] at h
      exact h
    · rcases passes n F (Z :: P) hF with ⟨g, G, hr, hb, hG⟩ | ⟨g, G, hr, _, _, _⟩
      · have s1 := Reaches.atL_right machine tA2 P (g ++ [I])
        exact settles_of_reaches (hr.trans (s1.trans (hb P))) (settles_frame P n G hG)
      · exact settles_of_reaches hr
          (settles_of_halts ⟨1, step_atL_halt machine tB2 P (Z :: (g ++ [I]))⟩)

/-- Every configuration in a class of `machineExempt` is a round start. -/
theorem exempt_settles (q : Fin 2) (t : Tape 3)
    (h : (machineClosed.mark machineExempt).inN q t = true) : Settles (.running q t) := by
  rw [Mitm.mark_inN] at h
  obtain ⟨_, hr1, hrlt⟩ := classR_spec t.right
  obtain ⟨rfl, hs, hb⟩ := machineExempt_spec ⟨machineClosed.classL t.left, classL_lt t.left⟩ q
    t.head ⟨machineClosed.classR t.right, hrlt⟩ h
  have same : t.Same (Tape.atR t.left [O, I]) := ⟨hs, SameCells.refl _, hr1 hb⟩
  refine (Rank.reaches_settled_congr (Mitm.wellFormed_of_check machineClosed_check) machine
    (c := .running A t) (c' := RS t.left) ⟨rfl, same⟩).mpr ?_
  exact settles_frame t.left 0 [] (.tail .nil)

/-- The decider: run the machine until it halts or enters `machineClosed`. -/
def decider : Fin 2 → Tape 3 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check exempt_settles)

/-- `1LA2LB0RA_1RA1LA---` halts from a configuration exactly when `decider`
    says so, from every state and every finite tape. -/
theorem decided : MachineDecidedBy machine decider :=
  machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check exempt_settles

end Decidability.M2N3.Shift1
