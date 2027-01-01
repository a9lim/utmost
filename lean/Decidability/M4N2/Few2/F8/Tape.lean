import Decidability.M4N2.Few2.F8.Scan
import Utmost.Local
import Utmost.Sweep

/-!
# Realizing the D scan of #8

The only nonhalting stop is D walking into the blank right end.
No assumption about the left half is needed by the scan.
-/

namespace Decidability.M4N2.Few2.F8

open Out Utmost

/-- Standard-format TM (4, 2): `---1LB_1LC0RD_1LA0LC_1RD1RB` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step 1 .L 1
  | 1, 0 => .step 1 .L 2
  | 1, 1 => .step 0 .R 3
  | 2, 0 => .step 1 .L 0
  | 2, 1 => .step 0 .L 2
  | 3, 0 => .step 1 .R 3
  | 3, 1 => .step 1 .R 1
  | _, _ => .halt

def scan (w l : Word) : Config 4 2 := .running 3 (Tape.atR l w)
def left (q : Fin 4) (l w : Word) : Config 4 2 := .running q (Tape.atL l w)

def walk (q : Fin 4) (t : Tape 2) : Bool :=
  match q.val, t.head.val, t.right with
  | 3, 0, [] => true
  | _, _, _ => false

theorem walks (l) : ¬ Halts machine (scan [] l) := by
  rintro ⟨k,h⟩
  induction k generalizing l with
  | zero => cases h
  | succ k ih => exact ih (I :: l) h

theorem walk_sound (q t) : walk q t = true → ¬ HaltsFrom machine q t := by
  obtain ⟨l,i,r⟩ := t
  intro p
  simp only [walk] at p
  split at p
  · have a : q = 3 := Fin.ext (by assumption)
    have b : i = O := Fin.ext (by assumption)
    subst q i
    exact walks l
  · contradiction

abbrev Settles (k) := Rank.Reaches machine (stopAt walk) k

def Exit (l : Word) : Out → Prop
  | stop => True
  | a x => Settles (left 0 l (I :: x))
  | b x => Settles (left 1 l (P x))
  | c x => Settles (left 2 l x)

theorem two_left (r l) : Exit l (pair r) → Exit (O :: I :: l) r := by
  cases r with
  | stop => exact id
  | a => exact fun _ => ⟨1,rfl⟩
  | b | c => exact fun h => Rank.reaches_of_reaches ⟨2,by cases l <;> rfl⟩ h

theorem three_left (r l) : Exit l (again r) → Exit (O :: I :: O :: l) r := by
  cases r with
  | stop => exact id
  | a => exact fun _ => ⟨1,rfl⟩
  | b | c => exact fun h => Rank.reaches_of_reaches ⟨3,by cases l <;> rfl⟩ h

theorem onB {x l} (h : Settles (scan x (O :: I :: O :: l))) :
    Exit (I :: l) (b x) :=
  Rank.reaches_of_reaches ⟨3,by cases x <;> rfl⟩ h

theorem zero (w l) : Reaches machine (scan (O :: w) l) (scan w (I :: l)) :=
  ⟨1,by cases w <;> rfl⟩

theorem two (w l) : Reaches machine (scan (P w) l) (scan w (O :: I :: l)) :=
  ⟨2,by cases w <;> rfl⟩

theorem Eval.sound {w r} (p : Eval w r) (l) : Exit l r → Settles (scan w l) := by
  induction p generalizing l with
  | nil => exact fun _ => ⟨0,rfl⟩
  | one | ten => exact fun h => Rank.reaches_of_reaches ⟨3,by cases l <;> rfl⟩ h
  | two _ ih =>
    exact fun h => Rank.reaches_of_reaches (F8.two _ _) (ih _ (two_left _ _ h))
  | end0 _ ih => exact fun _ => Rank.reaches_of_reaches (zero _ _) (ih _ trivial)
  | onA _ ih | onC _ ih =>
    intro h
    apply Rank.reaches_of_reaches (zero _ _) (ih (I :: l) _)
    exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ h
  | call _ _ ih jh =>
    exact fun h => Rank.reaches_of_reaches (zero _ _) (ih _ (onB (jh _ (three_left _ _ h))))

end Decidability.M4N2.Few2.F8
