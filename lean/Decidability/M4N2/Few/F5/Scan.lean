import Utmost.Exempt
import Utmost.Sweep
import Decidability.M4N2.Few.F5.Runs

/-!
# Left scans of #5

Start in A. A return in A has written 11101 followed by a word x,
nearest first. If the next right cell is a one it can start a new
scan on 1x. Group these potential returns into a series, stopping at
the first B, C or D. Even a series ending in a stop keeps its first
return, since the right cell might instead be zero.
-/

namespace Decidability.M4N2.Few.F5

/-- Standard-format TM (4, 2): `1LA0LB_1RC0LA_0RD1RA_1RB---` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .halt
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 9 6
    [0, 1, 2, 3, 4, 5, 2, 6, 4, 1, 2, 7, 2, 8, 2, 6, 2, 8]
    [0, 1, 2, 3, 4, 3, 3, 3, 5, 3, 3, 3]
    0x101102100000105102108000101102100100101112300000100102140000101102108000500102140000101112100000100102143f

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

open Utmost Result

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev one (w : Word) := I :: w
abbrev two (w : Word) := one (one w)
abbrev block (w : Word) := I :: O :: I :: w
abbrev zero (w : Word) := O :: w

def start (w r : Word) : Config 4 2 := .running 0 (Tape.atL w r)
def retA (x r : Word) : Config 4 2 := .running 0 (Tape.atR (two (block x)) r)
def retB (x r : Word) : Config 4 2 := .running 1 (Tape.atR (block x) r)
def retC (x r : Word) : Config 4 2 := .running 2 (Tape.atR (one (block x)) r)
def retD (x r : Word) : Config 4 2 := .running 3 (Tape.atR (zero (one x)) r)

abbrev Settles (c) := Rank.Reaches machine (Rank.settled machineClosed) c
abbrev Back (w) (ret : Word → Word → Config 4 2) (x) :=
  ∀ r, Reaches machine (start w r) (ret x r)

inductive Series : Word → Result Word → Prop where
  | stop : (∀ r, Settles (start w r)) → Series w .stop
  | b : Back w retB x → Series w (.b 0 x)
  | c : Back w retC x → Series w (.c 0 x)
  | d : Back w retD x → Series w (.d 0 x)
  | again : Back w retA x → Series (one x) u → Series w u.inc

variable {w x : Word} {u : Result Word}

theorem Series.blank : Series [] .stop := by
  apply Series.stop
  intro r
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨_, hr, _, hd, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have h : ∀ i : Fin 6, machineClosed.nonhalt 0 0 0 i.val = true := by decide +kernel
  exact ⟨0, h ⟨_, machineClosed.classR_lt hr hd r⟩⟩

theorem Series.last : Series [I] (.d 0 []) :=
  .d fun r => ⟨3, by cases r <;> rfl⟩

theorem Series.base (w) : Series (I :: O :: w) (.d 0 w) :=
  .d fun r => ⟨3, by cases r <;> rfl⟩

theorem startTwo (w r) : Reaches machine (start (two w) r) (start w (O :: O :: r)) :=
  ⟨2, by cases w <;> rfl⟩

theorem startZero (w r) : Reaches machine (start (zero w) r) (start w (one r)) :=
  ⟨1, by cases w <;> rfl⟩

theorem Series.pair (h : Series w u) : Series (two w) (u.push block) := by
  induction h with
  | stop s => exact .stop fun r => Rank.reaches_of_reaches (startTwo _ r) (s (O :: O :: r))
  | b b =>
    exact .d fun r => Reaches.trans (startTwo _ r)
      ((b (O :: O :: r)).trans ⟨2, by cases r <;> rfl⟩)
  | c c =>
    exact .b fun r => Reaches.trans (startTwo _ r)
      ((c (O :: O :: r)).trans ⟨2, by cases r <;> rfl⟩)
  | d d =>
    exact .c fun r => Reaches.trans (startTwo _ r)
      ((d (O :: O :: r)).trans ⟨2, by cases r <;> rfl⟩)
  | @again w x u a _ ih =>
    have e : push block u.inc = (push block u).inc := by cases u <;> rfl
    rw [e]
    refine Series.again (x := two x) ?_ ih
    intro r
    exact Reaches.trans (startTwo _ r) ((a (O :: O :: r)).trans ⟨18, by cases r <;> rfl⟩)

/-- The only extra premise when crossing a one. -/
def Need (u s : Result Word) : Prop :=
  match u with
  | .c _ t => Series (one t) s
  | _ => True

theorem Series.turn (h : Series w u) (s) (a : Need u s) :
    Series (zero w) (Result.turn one block u s) := by
  induction h with
  | stop h => exact .stop fun r => Rank.reaches_of_reaches (startZero _ r) (h (one r))
  | b b =>
    exact .b fun r => Reaches.trans (startZero _ r)
      ((b (one r)).trans ⟨5, by cases r <;> rfl⟩)
  | c c =>
    exact .again (fun r => Reaches.trans (startZero _ r)
      ((c (one r)).trans ⟨1, by cases r <;> rfl⟩)) a
  | d d =>
    exact .stop fun r => Rank.reaches_of_reaches
      (Reaches.trans (startZero _ r) (d (one r))) ⟨1, rfl⟩
  | @again w x u ret _ ih =>
    rw [turn_inc]
    have arg : Need u s := by cases u <;> exact a
    have next := (ih arg).pair.pair
    have pre (r) : Reaches machine (start (zero w) r)
        (start (two (two (zero (one x)))) r) :=
      Reaches.trans (startZero _ r) (ret (one r))
    generalize Result.turn one block u s = v at next ⊢
    generalize push block (push block v) = z at next ⊢
    cases next with
    | stop h => exact .stop fun r => Rank.reaches_of_reaches (pre r) (h r)
    | b h => exact .b fun r => (pre r).trans (h r)
    | c h => exact .c fun r => (pre r).trans (h r)
    | d h => exact .d fun r => (pre r).trans (h r)
    | again h g => exact .again (fun r => (pre r).trans (h r)) g

end Decidability.M4N2.Few.F5
