import Decidability.M4N2.Few6.F20.Rules
import Utmost.Local
import Utmost.Sweep

/-!
# Realizing the calls and returns of #20

The return crosses to the first unexamined right cell. C leaves
01v on its left, B leaves 101v, and D leaves 1101v. Thus D on
0 at a return boundary already has 01101v on the left including
the scanned cell, exactly E(v).
-/

namespace Decidability.M4N2.Few6.F20

/-- Standard-format TM (4, 2): `---1LB_0RC1RD_1RB0LC_1LA0LD` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | _, _ => .halt

open Utmost Mode Exit

def perpetual (q : Fin 4) (t : Tape 2) : Bool :=
  (q == 1 || q == 2) && t.head == O && t.right.isEmpty

abbrev Settles (s) := Rank.Reaches machine (stopAt perpetual) s

def enter (q : Fin 4) (l r : Word) : Config 4 2 :=
  .running q (Tape.atL l r)

def leave (q : Fin 4) (l r : Word) : Config 4 2 :=
  .running q (Tape.atR l r)

def pending : Mode → Word → Word
  | f, r => r
  | j, r => Y r
  | h, r => X r

abbrev call (m : Mode) (w r : Word) := enter 3 w (pending m r)

def back : Exit → Word → Word → Config 4 2
  | c, v, r => leave 2 (Y v) r
  | b, v, r => leave 1 (X (Y v)) r
  | d, v, r => leave 3 (X (X (Y v))) r

theorem right_runs (n : Nat) (l) :
    (run machine n (leave 1 l [])).isHalted = false ∧
    (run machine n (leave 2 l [])).isHalted = false := by
  induction n generalizing l with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => exact ⟨(ih (O :: l)).2, (ih (I :: l)).1⟩

theorem perpetual_sound (q t) (p : perpetual q t = true) : ¬ HaltsFrom machine q t := by
  obtain ⟨l,i,r⟩ := t
  simp only [perpetual, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.isEmpty_iff] at p
  rintro ⟨n, hn⟩
  rcases p with ⟨⟨rfl | rfl, rfl⟩, rfl⟩
  · exact Bool.false_ne_true ((right_runs n l).1.symm.trans hn)
  · exact Bool.false_ne_true ((right_runs n l).2.symm.trans hn)

theorem base_step (r) : Reaches machine (call f (Y []) r) (back c (X []) r) :=
  ⟨9, by cases r <;> rfl⟩

theorem leaf_step (w r) : Reaches machine (call f (Y (O :: w)) r) (back c (X w) r) :=
  ⟨9, by cases r <;> rfl⟩

namespace Frame

def stack : Frame → Word → Word
  | x, r => O :: r
  | yx, r => O :: Y r
  | wait01, r => Y r
  | wait1, r => X r

theorem start_step (a : Frame) (w r) :
    Reaches machine (call a.mode (a.word w) r) (call f w (a.stack r)) := by
  cases a with
  | x => exact ⟨1, by cases w <;> rfl⟩
  | yx => exact ⟨5, by cases w <;> rfl⟩
  | wait01 | wait1 => exact ⟨0, rfl⟩

theorem c_step (a : Frame) (v r) :
    Reaches machine (back c v (a.stack r)) (back a.cExit (a.cWord v) r) := by
  cases a with
  | x => exact ⟨1, by cases r <;> rfl⟩
  | yx => exact ⟨5, by cases r <;> rfl⟩
  | wait01 => exact ⟨2, by cases r <;> rfl⟩
  | wait1 => exact ⟨3, by cases r <;> rfl⟩

theorem b_step (a : Frame) (v r) :
    Reaches machine (back b v (a.stack r)) (back a.bExit (a.bWord v) r) := by
  cases a with
  | x => exact ⟨1, by cases r <;> rfl⟩
  | yx => exact ⟨3, by cases r <;> rfl⟩
  | wait01 => exact ⟨4, by cases r <;> rfl⟩
  | wait1 => exact ⟨1, by cases r <;> rfl⟩

theorem d_eq (a : Frame) (v r) :
    back d v (a.stack r) = call a.retry (a.input v) r := by
  cases a <;> rfl

end Frame

end Decidability.M4N2.Few6.F20
