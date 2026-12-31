import Utmost.Local
import Utmost.Sweep
import Decidability.M4N2.Crawlers.T1.Frontier

/-! # Realizing T1's passes and its persistent prefixes on tape -/

namespace Decidability.M4N2.Crawlers.T1

/-- Standard-format TM (4, 2): `---0LB_1LC1RD_1LA1LD_1RB0RB` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

open Utmost

def safe : Word → Bool
  | 1 :: _ => true
  | 0 :: 1 :: 0 :: 1 :: 0 :: 1 :: w => safe w
  | 0 :: 1 :: 1 :: 1 :: 1 :: 0 :: 1 :: w => safe w
  | _ => false

theorem Safe.test {w} (s : Safe w) : safe w = true := by
  induction s with
  | one => rfl
  | left _ ih | right _ ih => exact ih

theorem of_safe (w) (h : safe w = true) : Safe w := by
  fun_induction safe w with
  | case1 => exact .one
  | case2 _ ih => exact .left (ih h)
  | case3 _ ih => exact .right (ih h)
  | case4 => contradiction

def marked : Word → Bool
  | 0 :: 1 :: w => safe w
  | _ => false

def perpetual (q : Fin 4) (t : Tape 2) : Bool :=
  q == 1 && t.head == O && t.right.isEmpty && marked t.left

abbrev Settles (s) := Rank.Reaches machine (stopAt perpetual) s

def b (l r : Word) : Config 4 2 := .running 1 (Tape.atR l r)
def start (w r : Word) := b (P w) (O :: r)
def finish (x r : Word) := b (P x) r

variable {w x : Word}

theorem firstTurn (w r) :
    Reaches machine (step machine (start (P (I :: w)) r)) (start (O :: w) (I :: I :: r)) :=
  ⟨7, rfl⟩

theorem firstTwice (w r) :
    Reaches machine (step machine (start (O :: P w) r)) (start w (O :: I :: I :: r)) :=
  ⟨2, rfl⟩

theorem close (x r) : Reaches machine (finish x (I :: I :: r)) (finish (P x) r) :=
  ⟨2, by cases r <;> rfl⟩

theorem Pass.positive (p : Pass w x) (r) :
    Reaches machine (step machine (start w r)) (finish x r) := by
  induction p generalizing r with
  | one => exact ⟨6, by cases r <;> rfl⟩
  | last | ten => exact ⟨16, by cases r <;> rfl⟩
  | turn _ ih =>
    exact (((firstTurn _ _).trans ⟨1, rfl⟩).trans (ih _)).trans (close _ _)
  | twice _ _ ih ih' =>
    have a := (firstTwice _ r).trans ((Reaches.of_step rfl).trans (ih _))
    exact (a.trans ((Reaches.of_step rfl).trans (ih' _))).trans (close _ _)

theorem Pass.sound (p : Pass w x) (r) : Reaches machine (start w r) (finish x r) :=
  (Reaches.of_step rfl).trans (p.positive _)

theorem Stop.sound (h : Stop w) (r) : Settles (start w r) := by
  induction h generalizing r with
  | nil | zero | pair | triple => exact ⟨6, rfl⟩
  | turn _ ih => exact Rank.reaches_of_reaches ((Reaches.of_step rfl).trans (firstTurn _ _)) (ih _)
  | first _ ih =>
    exact Rank.reaches_of_reaches ((Reaches.of_step rfl).trans (firstTwice _ _)) (ih _)
  | second p _ ih =>
    exact Rank.reaches_of_reaches ((Reaches.of_step rfl).trans
      ((firstTwice _ _).trans (p.sound _))) (ih _)

theorem Safe.runs (k : Nat) (s : Safe w) :
    (run machine k (start w [])).isHalted = false := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    obtain ⟨x, _, p, h, _⟩ := s.two
    obtain ⟨m, hm⟩ := p.positive []
    have a : (run machine k (finish x [])).isHalted = false := ih h
    rw [← hm, ← run_add, Nat.add_comm, run_add] at a
    rw [run]
    cases e : run machine k (step machine (start w [])) with
    | running => rfl
    | halted => rw [e, run_halted] at a; contradiction

theorem perpetual_sound (q t) (h : perpetual q t = true) : ¬ HaltsFrom machine q t := by
  obtain ⟨l, i, r⟩ := t
  simp only [perpetual, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h
  rintro ⟨k, hk⟩
  unfold marked at h
  split at h
  · exact Bool.false_ne_true (((of_safe _ h).runs k).symm.trans hk)
  · contradiction

theorem Done.sound (d : Done w) : Settles (start w []) := by
  induction d with
  | stop s => exact s.sound []
  | safe s => exact ⟨0, s.test⟩
  | next p _ ih => exact Rank.reaches_of_reaches (p.sound []) ih

end Decidability.M4N2.Crawlers.T1
