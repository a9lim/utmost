import Utmost.Local
import Utmost.Sweep

/-!
# Right scans of T9

Read the right word starting at the head. The main scan is in C.
The auxiliary scan G on w starts in C on 101w with a 0 waiting
on the left. Its special argument gives the translated cycle of
period 41. No information about the rest of the left tape is needed.
-/

namespace Decidability.M4N2.Gliders.T9

/-- Standard-format TM (4, 2): `0LA1LB_0LC---_1LA0RD_1RC0RC` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .halt
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | _, _ => .halt

open Utmost

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

def key : Word := [O,I,O,I,O,I,O,I,I]

def perpetual (q : Fin 4) (t : Tape 2) : Bool :=
  (q == 0 && t.head == O && t.left.isEmpty) ||
  (q == 2 && t.head == I && t.right == key)

abbrev Settles (s) := Rank.Reaches machine (stopAt perpetual) s

def enter (q : Fin 4) (l w : Word) : Config 4 2 :=
  .running q (Tape.atR l w)

def exit (q : Fin 4) (l w : Word) : Config 4 2 :=
  .running q (Tape.atL l w)

def cycle (l) := enter 2 l (I :: key)

theorem period (l) : run machine 41 (cycle l) = cycle (I :: O :: O :: l) := by rfl

theorem cycle_runs (k : Nat) (l) : (run machine k (cycle l)).isHalted = false := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    have h := ih (I :: O :: O :: l)
    cases e : run machine (k+1) (cycle l) with
    | running => rfl
    | halted =>
      rw [← period, ← run_add, show 41 + k = k + 1 + 40 by omega,
        run_add, e, run_halted] at h
      contradiction

theorem escape_runs (k : Nat) (w) :
    (run machine k (exit 0 [] w)).isHalted = false := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => exact ih (O :: w)

theorem perpetual_sound (q t) (h : perpetual q t = true) : ¬ HaltsFrom machine q t := by
  obtain ⟨l, i, r⟩ := t
  simp only [perpetual, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.isEmpty_iff] at h
  rintro ⟨k, hk⟩
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
  · exact Bool.false_ne_true ((escape_runs k r).symm.trans hk)
  · exact Bool.false_ne_true ((cycle_runs k l).symm.trans hk)

inductive Mode where
  | c | g

inductive Tag where
  | a | b | r

open Mode Tag

def start : Mode → Word → Word → Config 4 2
  | c, w, l => enter 2 l w
  | g, w, l => enter 2 (O :: l) (I :: O :: I :: w)

def finish : Tag → Word → Word → Config 4 2
  | a, x, l | r, x, l => exit 0 l x
  | b, x, l => exit 2 l (O :: I :: x)

def Ends (m w) := ∀ l, Settles (start m w l)
def Pass (m w q x) := ∀ l, Reaches machine (start m w l) (finish q x l)

variable {w x y : Word}

theorem key_stop : Ends g key := fun _ => ⟨2, rfl⟩

theorem blank : Pass c [] a [I] := fun l => ⟨1, by cases l <;> rfl⟩
theorem zero : Pass c (O :: w) a (I :: w) := fun l => ⟨1, by cases l <;> rfl⟩
theorem single : Pass c [I] b [I] := fun l => ⟨5, by cases l <;> rfl⟩
theorem emptyG : Pass g [] r [O,I,O,I,O,O,I] := fun l => ⟨18, by cases l <;> rfl⟩

theorem first10 (w l) :
    Reaches machine (start c (I :: O :: w) l) (start c w (I :: O :: l)) :=
  ⟨2, by cases w <;> rfl⟩

theorem first11 (w l) :
    Reaches machine (start c (I :: I :: w) l) (start c w (O :: O :: l)) :=
  ⟨2, by cases w <;> rfl⟩

theorem firstG0 (w l) :
    Reaches machine (start g (O :: w) l) (start c w (I :: O :: I :: O :: O :: l)) :=
  ⟨4, by cases w <;> rfl⟩

theorem firstG1 (w l) :
    Reaches machine (start g (I :: w) l) (start c w (O :: O :: I :: O :: O :: l)) :=
  ⟨4, by cases w <;> rfl⟩

theorem Pass.tenA (p : Pass c w a x) : Pass c (I :: O :: w) b x :=
  fun l => ((first10 _ _).trans (p _)).trans ⟨2, by cases l <;> rfl⟩

theorem Pass.tenB (p : Pass c w b x) (l) :
    Reaches machine (start c (I :: O :: w) l) (start g x l) :=
  (first10 _ _).trans (p _)

theorem Pass.elevenA (p : Pass c w a x) : Pass c (I :: I :: w) a (O :: O :: x) :=
  fun l => ((first11 _ _).trans (p _)).trans ⟨2, by cases l <;> rfl⟩

theorem Pass.elevenB (p : Pass c w b x) : Pass c (I :: I :: w) a (O :: I :: O :: I :: x) :=
  fun l => ((first11 _ _).trans (p _)).trans ⟨2, by cases l <;> rfl⟩

theorem Pass.gOneA (p : Pass c w a x) : Pass g (I :: w) r (I :: O :: I :: O :: O :: x) :=
  fun l => ((firstG1 _ _).trans (p _)).trans ⟨5, by cases l <;> rfl⟩

theorem Pass.gOneB (p : Pass c w b x) :
    Pass g (I :: w) r (I :: O :: I :: O :: I :: O :: I :: x) :=
  fun l => ((firstG1 _ _).trans (p _)).trans ⟨5, by cases l <;> rfl⟩

theorem Pass.gZeroA (p : Pass c w a x) (l) :
    Reaches machine (start g (O :: w) l) (start g x (O :: l)) :=
  ((firstG0 _ _).trans (p _)).trans ⟨2, rfl⟩

theorem Pass.gZeroB (p : Pass c w b x) (l) :
    Reaches machine (start g (O :: w) l) (start g x (I :: O :: O :: l)) :=
  (firstG0 _ _).trans (p _)

theorem Pass.gAfterA (p : Pass c w a x) (h : Pass g x r y) :
    Pass g (O :: w) r (O :: y) :=
  fun l => ((p.gZeroA _).trans (h _)).trans ⟨1, by cases l <;> rfl⟩

theorem Pass.gAfterB (p : Pass c w b x) (h : Pass g x r y) :
    Pass g (O :: w) r (I :: O :: I :: y) :=
  fun l => ((p.gZeroB _).trans (h _)).trans ⟨3, by cases l <;> rfl⟩

end Decidability.M4N2.Gliders.T9
