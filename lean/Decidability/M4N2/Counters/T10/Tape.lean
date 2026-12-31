import Utmost.Local
import Utmost.Sweep

/-!
# T10 with a zero on the left

B scans the right word, nearest cell first. H starts with one zero
on the left, and a return leaves 00 on the right, with A reading
the original left context. W starts immediately after a wall of
two ones. The rules below keep the untouched context arbitrary.
-/

namespace Decidability.M4N2.Counters.T10

/-- Standard-format TM (4, 2): `0LA1LB_0RC1RB_1LA0RD_0RB---` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .halt
  | _, _ => .halt

open Utmost

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev P (x : Word) := O :: O :: x
abbrev U (x : Word) := O :: I :: x
abbrev Y (x : Word) := I :: O :: x
abbrev Z (x : Word) := O :: O :: O :: x
abbrev D (x : Word) := O :: I :: O :: x
abbrev J (x : Word) := I :: I :: x
abbrev N (x : Word) := I :: O :: I :: x

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

def A (w l : Word) : Config 4 2 := .running 0 (Tape.atL l w)
def B (w l : Word) : Config 4 2 := .running 1 (Tape.atR l w)
def H (w l : Word) := B w (O :: l)
def W (w l : Word) := B w (J l)

def Ret (w x : Word) := ∀ l, Reaches machine (H w l) (A (P x) l)

theorem skip (w l) : Reaches machine (B (I :: w) l) (B w (I :: l)) :=
  ⟨1, by cases w <;> rfl⟩

theorem skipTwo (w l) : Reaches machine (B (J w) l) (W w l) :=
  ⟨2, by cases w <;> rfl⟩

theorem read (w l) : Reaches machine (B (D w) l) (B w (Z l)) :=
  ⟨3, by cases w <;> rfl⟩

theorem readLast (l) : Reaches machine (B [O,I] l) (B [] (Z l)) := ⟨3, rfl⟩

theorem bump (w l) : Reaches machine (B (P w) l) (A (U w) l) :=
  ⟨3, by cases l <;> rfl⟩

theorem bumpLast (l) : Reaches machine (B [] l) (A [O,I] l) :=
  ⟨3, by cases l <;> rfl⟩

theorem left2 (w l) : Reaches machine (A w (P l)) (A (P w) l) :=
  ⟨2, by cases l <;> rfl⟩

theorem left3 (w l) : Reaches machine (A w (Z l)) (A (Z w) l) :=
  ⟨3, by cases l <;> rfl⟩

theorem restart (w l) : Reaches machine (A w (J l)) (W w l) :=
  ⟨3, by cases w <;> rfl⟩

theorem climb (w l) : Reaches machine (H (I :: P w) l) (H (I :: w) (P l)) :=
  ⟨8, rfl⟩

theorem climbLast (l) : run machine 8 (H [I] l) = H [I] (P l) := by rfl
theorem climbZero (l) : Reaches machine (H [I,O] l) (H [I] (P l)) := ⟨8, rfl⟩

theorem fork (w l) : Reaches machine (H (I :: D w) l) (H w (P (Y l))) :=
  ⟨4, by cases w <;> rfl⟩
theorem forkLast (l) : Reaches machine (H [I,O,I] l) (H [] (P (Y l))) := ⟨4, rfl⟩

theorem join (x l) : Reaches machine (A (P x) (P (Y l))) (A (P (P (Y x))) l) :=
  ⟨12, by cases l <;> rfl⟩

theorem retNil : Ret [] [I] := fun l => ⟨4, by cases l <;> rfl⟩
theorem retZero : Ret [O] [I] := retNil
theorem retPair (w) : Ret (P w) (I :: w) := fun l => ⟨4, by cases l <;> rfl⟩

theorem retLast : Ret [O,I] (Z [I]) := fun l =>
  (readLast (O :: l)).trans ((retNil (Z l)).trans (left3 _ _))

theorem retD {w x} (h : Ret w x) : Ret (D w) (Z x) := fun l =>
  (read w (O :: l)).trans ((h (Z l)).trans (left3 _ _))

theorem retClimb {w x} (h : Ret (I :: w) x) : Ret (I :: P w) (P x) := fun l =>
  (climb _ _).trans ((h (P l)).trans (left2 _ _))

theorem retForkLast : Ret [I,O,I] (P (N [])) := fun l =>
  (forkLast l).trans ((retNil (P (Y l))).trans (join _ _))

theorem retFork {w x} (h : Ret w x) : Ret (I :: D w) (P (Y x)) := fun l =>
  (fork _ _).trans ((h (P (Y l))).trans (join _ _))

end Decidability.M4N2.Counters.T10
