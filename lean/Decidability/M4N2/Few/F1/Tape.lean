import Decidability.M4N2.Few.F1.Scan
import Utmost.Exempt
import Utmost.Sweep

/-!
# Realizing the scans of #1

The closed set comes from `decidability/docket4x2/few6/c1.txt`,
using the machine and closed table from
`utmost rank ---0LB_1RC1LC_0RD0LD_1LA1RD --sweep --closed @c1.txt --exempt 'B:[0]011.*' --lean machine`.
Only the closed set is needed here.
-/

namespace Decidability.M4N2.Few.F1

/-- Standard-format TM (4, 2): `---0LB_1RC1LC_0RD0LD_1LA1RD` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 16 25
    [0, 1, 2, 3, 4, 5, 6, 7, 4, 8, 9, 10, 4, 11, 9, 7, 9, 12, 4, 13, 9, 7, 9, 14, 9, 7, 9, 12, 9, 15, 9, 7]
    [0, 1, 2, 3, 4, 5, 6, 7, 4, 8, 9, 10, 4, 11, 12, 13, 14, 15, 4, 16, 17, 7, 18, 15, 4, 19, 20, 13, 4, 21, 22, 7, 23, 10, 4, 11, 4, 24, 18, 15, 4, 19, 9, 10, 4, 11, 4, 16, 23, 10]
    0x7fffffc00000000002a00000000001100000000000006b292a800000400000000002a0000000000112535b54000000000000800000c00000000002a0000000000110000004000000000000000000400000000002a0000000000110000000000000948491800000c00000000002a6b292200001100000040000000000004a4248c00000000002a000000000011000000000000000000380000000000000000200000020000110000014000000000000000000c00000000002a0000000000110000004000000000000000000000000000002a000000000011000000000000000420780000025210400000200000020000110000014000000422102802102c00000000002a00000000001100108140000000000020000000000000000020000002000011000001400000000000021008040000000000aa0000000000110000000000000b1803380000000000000000202100220000110000114000000000000484008c000000000c2a000000000411202000400000040010200000000000000100204000020080110000814000000

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

open Utmost Phase

abbrev Settles (s) := Rank.Reaches machine (Rank.settled machineClosed) s

def enter (l r : Word) : Config 4 2 := .running 3 (Tape.atR l r)

def start : Phase → Word → Word → Config 4 2
  | a, w, r => .running 0 (Tape.atL (I :: w) r)
  | e, w, r => .running 2 (Tape.atL w (I :: O :: r))

def Runs (s : Config 4 2) (p : Phase) (r : Word) : Result → Prop
  | none => Settles s
  | some w => Reaches machine s (start p w r)

def Arrive (s : Config 4 2) (r : Word) : Result → Prop
  | none => Settles s
  | some x => Reaches machine s (enter x r)

def out : Phase → Result → Result
  | a, x => x
  | e, x => push x

variable {s : Config 4 2} {r w x : Word} {u v : Result} {q : Phase}

theorem glider (r) : Settles (start e [I,O,I,I] r) := by
  obtain ⟨_, h, _, d, _⟩ :=
    machineClosed.wellFormed_spec 2 (Mitm.wellFormed_of_check machineClosed_check)
  let f := machineClosed.dR
  have b : ∀ i : Fin 25, machineClosed.nonhalt 0 1 0
      (f (f (f (f (f (f i.val 0) 1) 0) 1) 1) 0) = true := by decide +kernel
  exact ⟨8, b ⟨_, machineClosed.classR_lt h d r⟩⟩

theorem Arrive.one (p : Arrive s (I :: r) u) : Arrive s r (push u) := by
  cases u with
  | none => exact p
  | some => exact Reaches.trans p ⟨1, by cases r <;> rfl⟩

theorem Arrive.again (p : Arrive s (I :: O :: r) u) : Runs s a (I :: r) u := by
  cases u with
  | none => exact p
  | some => exact Reaches.trans p ⟨2, rfl⟩

theorem Arrive.toE (p : Arrive s (I :: I :: O :: r) u) :
    Runs s e (I :: r) u := by
  cases u with
  | none => exact p
  | some x => exact Reaches.trans p ⟨5, by cases x <;> rfl⟩

theorem Scan.sound (p : Scan q u v) (g : Runs s q r u) :
    Arrive s r (out q v) := by
  induction p generalizing r with
  | @skip p => cases p <;> exact g
  | @nil p | @zero p =>
    cases p with
    | a => exact Reaches.trans g ⟨3, by cases r <;> rfl⟩
    | e => exact Reaches.trans g ⟨7, by cases r <;> rfl⟩
  | @next w _ _ ih => exact ih (Reaches.trans g ⟨2, by cases w <;> rfl⟩)
  | one | iz | izz => exact Rank.reaches_of_reaches g ⟨3, rfl⟩
  | glide => exact Rank.reaches_of_reaches g (glider _)
  | short _ _ ih it =>
    have h := ih (r := I :: I :: O :: r) (Reaches.trans g ⟨3, rfl⟩)
    exact (it (Arrive.toE h)).one
  | long _ _ _ ih it ik =>
    have h := ih (r := I :: O :: I :: O :: r) (Reaches.trans g ⟨2, rfl⟩)
    have t := it (Arrive.again h)
    exact (ik (Arrive.toE t)).one

end Decidability.M4N2.Few.F1
