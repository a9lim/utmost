import Utmost.Local
import Utmost.Sweep

/-!
# Four rightward scans for T5

F reads in B. G starts in C with a 0 to its left. T starts
in B with 10 to its left and handles a return to the left
frontier. The auxiliary scan A follows the zeros at a B on 1.
The word on the left always starts with the nearest cell.
-/

namespace Decidability.M4N2.Crawlers.T5

/-- Standard-format TM (4, 2): `---0LB_1RC1RD_0RC1RB_1LA0LD` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | _, _ => .halt

open Utmost

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev P (w : Word) := I :: O :: I :: w
abbrev Z (w : Word) := O :: O :: O :: w

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

def mark : Word → Bool
  | 1 :: 0 :: 1 :: _ => true
  | _ => false

def perpetual (q : Fin 4) (t : Tape 2) : Bool :=
  t.right.isEmpty && ((q == 2 && t.head == O) || (q == 1 && t.head == I && mark t.left))

abbrev Settles (s) := Rank.Reaches machine (stopAt perpetual) s

def enter (q : Fin 4) (l w : Word) : Config 4 2 := .running q (Tape.atR l w)
def exit (q : Fin 4) (l w : Word) : Config 4 2 := .running q (Tape.atL l w)

inductive Mode where
  | f | g | t | a

inductive Tag where
  | b | d | z | o

open Mode Tag

def start : Mode → Word → Word → Config 4 2
  | f, w, l => enter 1 l w
  | g, w, l => enter 2 (O :: l) w
  | t, w, l => enter 1 (I :: O :: l) w
  | a, w, l => enter 1 (P l) (I :: w)

def finish : Tag → Word → Word → Config 4 2
  | b, x, l => exit 1 l (O :: I :: x)
  | d, x, l => exit 3 l (O :: O :: x)
  | z, x, l => exit 0 l (I :: O :: x)
  | o, x, l => exit 1 l (O :: I :: x)

def Ends (m w) := ∀ l, Settles (start m w l)
def Pass (m w q x) := ∀ l, Reaches machine (start m w l) (finish q x l)

theorem period (l) : run machine 9 (start a [] l) = start a [] (I :: l) := by rfl

theorem aux_runs (k : Nat) (l) :
    (run machine k (start a [] l)).isHalted = false := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    have h := ih (I :: l)
    cases e : run machine (k+1) (start a [] l) with
    | running => rfl
    | halted =>
      rw [← period, ← run_add, show 9 + k = k + 1 + 8 by omega, run_add, e, run_halted] at h
      contradiction

theorem escape_runs (k : Nat) (l) :
    (run machine k (enter 2 l [])).isHalted = false := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => exact ih (O :: l)

theorem perpetual_sound (q t) (h : perpetual q t = true) : ¬ HaltsFrom machine q t := by
  obtain ⟨l, i, r⟩ := t
  simp only [perpetual, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.isEmpty_iff] at h
  rintro ⟨k, hk⟩
  rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, h⟩⟩
  · exact Bool.false_ne_true ((escape_runs k l).symm.trans hk)
  unfold mark at h
  split at h
  · exact Bool.false_ne_true ((aux_runs k _).symm.trans hk)
  · contradiction

variable {w x y : Word} {m : Mode} {q : Tag}

theorem first01 (w l) :
    Reaches machine (start f (O :: I :: w) l) (start f w (I :: I :: l)) :=
  ⟨2, by cases w <;> rfl⟩

theorem first00 (w l) :
    Reaches machine (start f (O :: O :: w) l) (start g w (I :: l)) :=
  ⟨2, by cases w <;> rfl⟩

theorem firstG0 (w l) : Reaches machine (start g (O :: w) l) (start g w (O :: l)) :=
  ⟨1, by cases w <;> rfl⟩

theorem firstG1 (w l) : Reaches machine (start g (I :: w) l) (start t w l) :=
  ⟨1, by cases w <;> rfl⟩

theorem firstA (w l) : Reaches machine (start a (O :: w) l) (start a w (I :: l)) :=
  ⟨9, rfl⟩

theorem Pass.ten : Pass f (I :: O :: w) b w := fun l => ⟨3, by cases l <;> rfl⟩
theorem Pass.last : Pass f [I] b [] := fun l => ⟨3, by cases l <;> rfl⟩
theorem Pass.eleven : Pass f (I :: I :: w) d w := fun l => ⟨3, by cases l <;> rfl⟩
theorem Pass.auxOne : Pass a (I :: w) b (Z w) := fun l => ⟨6, by cases l <;> rfl⟩

theorem Pass.auxZero (p : Pass a w b x) : Pass a (O :: w) b (I :: x) :=
  fun l => ((firstA _ _).trans (p _)).trans ⟨3, by cases l <;> rfl⟩

theorem Pass.pairB (p : Pass f w b x) : Pass f (O :: I :: w) b (I :: I :: x) :=
  fun l => ((first01 _ _).trans (p _)).trans ⟨6, by cases l <;> rfl⟩

theorem Pass.pairD (p : Pass f w d x) : Pass f (O :: I :: w) d (O :: O :: x) :=
  fun l => ((first01 _ _).trans (p _)).trans ⟨2, by cases l <;> rfl⟩

theorem Pass.zerosZ (p : Pass g w z x) : Pass f (O :: O :: w) b (O :: x) :=
  fun l => ((first00 _ _).trans (p _)).trans ⟨1, by cases l <;> rfl⟩

theorem Pass.zerosO (p : Pass g w o x) : Pass f (O :: O :: w) b (I :: x) :=
  fun l => ((first00 _ _).trans (p _)).trans ⟨3, by cases l <;> rfl⟩

theorem Pass.tD (p : Pass f w d x) : Pass t w z (O :: O :: x) :=
  fun l => (p (I :: O :: l)).trans ⟨2, by cases l <;> rfl⟩

theorem Pass.tB (p : Pass f w b x) (l) : Reaches machine (start t w l) (start a x l) :=
  (p (I :: O :: l)).trans ⟨6, rfl⟩

theorem Pass.gOne (p : Pass t w q x) : Pass g (I :: w) q x :=
  fun l => (firstG1 _ l).trans (p _)

theorem Pass.gStop (p : Pass g w z x) : Ends g (O :: w) :=
  fun l => Rank.reaches_of_reaches ((firstG0 _ l).trans (p _)) ⟨1, rfl⟩

theorem Pass.gZero (p : Pass g w o x) (l) :
    Reaches machine (start g (O :: w) l) (start t x (I :: l)) :=
  ((firstG0 _ _).trans (p _)).trans ⟨3, by cases x <;> rfl⟩

theorem Pass.gAfterZ (p : Pass g w o x) (r : Pass t x z y) :
    Pass g (O :: w) o (O :: y) :=
  fun l => ((p.gZero _).trans (r _)).trans ⟨1, by cases l <;> rfl⟩

theorem Pass.gAfterO (p : Pass g w o x) (r : Pass t x o y) :
    Pass g (O :: w) o (I :: y) :=
  fun l => ((p.gZero _).trans (r _)).trans ⟨3, by cases l <;> rfl⟩

end Decidability.M4N2.Crawlers.T5
