import Decidability.M4N2.Few.F11.Scan
import Utmost.Local
import Utmost.Sweep

/-!
# Realizing the scans of #11

Two nonhalting cases suffice. B and C run right across blanks.
On a blank left background, D on 11 drifts left one place in
five steps, leaving an extra zero on the right.
-/

namespace Decidability.M4N2.Few.F11

/-- Standard-format TM (4, 2): `---0LB_1RC0LD_1RB0RC_0LC1LA` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

open Utmost Out

def perpetual (q : Fin 4) (t : Tape 2) : Bool :=
  ((q == 1 || q == 2) && t.head == O && t.right.isEmpty) ||
  (q == 3 && t.head == I && t.left == [I])

abbrev Settles (s) := Rank.Reaches machine (stopAt perpetual) s

def enter (q : Fin 4) (l r : Word) : Config 4 2 :=
  .running q (Tape.atL l r)

def exit (q : Fin 4) (l r : Word) : Config 4 2 :=
  .running q (Tape.atR l r)

abbrev start (w r : Word) := enter 3 (I :: I :: w) r

theorem right_runs (k : Nat) (l) :
    (run machine k (exit 1 l [])).isHalted = false ∧
    (run machine k (exit 2 l [])).isHalted = false := by
  induction k generalizing l with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih => exact ⟨(ih (I :: l)).2, (ih (I :: l)).1⟩

theorem left_runs (k : Nat) (r) :
    (run machine k (start [] r)).isHalted = false := by
  induction k using Nat.strongRecOn generalizing r with
  | _ k prev =>
    match k with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | k+5 => exact prev k (by omega) (O :: r)

theorem perpetual_sound (q t) (h : perpetual q t = true) : ¬ HaltsFrom machine q t := by
  obtain ⟨l, i, r⟩ := t
  simp only [perpetual, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.isEmpty_iff] at h
  rintro ⟨k, hk⟩
  rcases h with ⟨⟨h, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
  · rcases h with rfl | rfl
    · exact Bool.false_ne_true ((right_runs k l).1.symm.trans hk)
    · exact Bool.false_ne_true ((right_runs k l).2.symm.trans hk)
  · exact Bool.false_ne_true ((left_runs k r).symm.trans hk)

def Arrive (s : Config 4 2) (r : Word) : Out Word → Prop
  | stop => Settles s
  | b x => Reaches machine s (exit 1 x r)
  | c x => Reaches machine s (exit 2 x r)

theorem zero_sound {s t r u} (p : Reaches machine s t) (h : Arrive t (O :: r) u) :
    Arrive s r (zero u) := by
  cases u with
  | stop => exact Rank.reaches_of_reaches p h
  | b | c => exact p.trans (Reaches.trans h ⟨1, by cases r <;> rfl⟩)

theorem Scan.sound {w u} (p : Scan w u) (r) : Arrive (start w r) r u := by
  induction p generalizing r with
  | nil => exact ⟨0, rfl⟩
  | one | ten | read => exact ⟨9, by cases r <;> rfl⟩
  | skip _ ih => exact zero_sound ⟨9, rfl⟩ (ih _)
  | z _ ih => exact zero_sound ⟨5, rfl⟩ (ih _)
  | two | halt => exact ⟨5, rfl⟩
  | end3 _ ih =>
    exact Rank.reaches_of_reaches ⟨3, rfl⟩ (ih (O :: O :: I :: r))
  | retC _ ih =>
    exact Reaches.trans ⟨3, rfl⟩ (Reaches.trans (ih (O :: O :: I :: r))
      ⟨3, by cases r <;> rfl⟩)
  | retB _ _ ih jh =>
    exact zero_sound (Reaches.trans ⟨3, rfl⟩ (Reaches.trans (ih (O :: O :: I :: r))
      ⟨3, rfl⟩)) (jh _)

end Decidability.M4N2.Few.F11
