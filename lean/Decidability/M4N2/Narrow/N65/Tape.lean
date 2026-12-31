import Decidability.M4N2.Narrow.N65.Scan
import Utmost.Local
import Utmost.Sweep

/-!
# Realizing the left scans of #65

Use a stopping predicate for the left escape and two kinds of
right-moving glider. The glider proof is in `Glider.lean`.
-/

namespace Decidability.M4N2.Narrow.N65

/-- Standard-format TM (4, 2): `0LA0LB_1LA0RC_1RD---_1RB0RB` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .halt
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

open Utmost Out

def stripe : Word → Bool
  | 1 :: 1 :: _ => true
  | 0 :: 1 :: 0 :: 0 :: w => stripe w
  | _ => false

def loopWord : Word → Bool
  | 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: _ => true
  | 0 :: 1 :: 0 :: 1 :: 1 :: 0 :: w => stripe w
  | _ => false

def perpetual (q : Fin 4) (t : Tape 2) : Bool :=
  (q == 0 && t.head == O && t.left.isEmpty) ||
  (q == 1 && t.head == O && t.right.isEmpty && loopWord t.left)

abbrev Settles (s) := Rank.Reaches machine (stopAt perpetual) s

def enter (q : Fin 4) (x r : Word) : Config 4 2 :=
  .running q (Tape.atR x r)

def start (w r : Word) : Config 4 2 := .running 0 (Tape.atL w r)

def Arrive (s : Config 4 2) (r : Word) : Out → Prop
  | stop => Settles s
  | b v => Reaches machine s (enter 1 v.word r)
  | c v => Reaches machine s (enter 2 (O :: v.word) r)
  | d x => Reaches machine s (enter 3 (P x) r)

variable {s s' : Config 4 2} {r w x : Word} {u : Out}

theorem escape (r) : Settles (start [] r) := ⟨0, rfl⟩

theorem Arrive.before (p : Arrive s' r u) (h : Reaches machine s s') :
    Arrive s r u := by
  cases u with
  | stop => exact Rank.reaches_of_reaches h p
  | b | c | d => exact h.trans p

theorem Arrive.one (p : Arrive s (I :: r) u) : Arrive s r (N65.one u) := by
  cases u with
  | stop => exact p
  | c => exact Rank.reaches_of_reaches p ⟨1, rfl⟩
  | b | d => exact Reaches.trans p ⟨1, by cases r <;> rfl⟩

theorem start0 (w r) :
    Reaches machine (start (O :: w) r) (start w (O :: r)) :=
  ⟨1, by cases w <;> rfl⟩

theorem startP (w r) :
    Reaches machine (start (P w) r) (start w (P r)) :=
  ⟨2, by cases w <;> rfl⟩

theorem launch (x r) : Reaches machine (enter 1 x (O :: r)) (start x (I :: r)) :=
  ⟨1, by cases x <;> rfl⟩

theorem Scan.sound (p : Scan w u) (r) : Arrive (start w r) r u := by
  induction p generalizing r with
  | nil => exact escape _
  | single => exact Rank.reaches_of_reaches ⟨2, rfl⟩ (escape (P r))
  | zz => exact ⟨3, by cases r <;> rfl⟩
  | end0 _ ih => exact Rank.reaches_of_reaches (start0 _ _) (ih _)
  | d0 _ ih | c0 _ ih =>
    exact (start0 _ _).trans ((ih _).trans ⟨1, by cases r <;> rfl⟩)
  | b0 _ _ ih ig =>
    exact (ig (I :: r)).one.before ((start0 _ _).trans ((ih _).trans (launch _ _)))
  | pend _ ih => exact Rank.reaches_of_reaches (startP _ _) (ih _)
  | pc _ ih =>
    exact Rank.reaches_of_reaches (startP _ _) (Rank.reaches_of_reaches (ih _) ⟨1, rfl⟩)
  | pb _ ih =>
    exact (startP _ _).trans ((ih _).trans ⟨2, by cases r <;> rfl⟩)
  | pd _ _ ih ig =>
    exact (ig (I :: r)).one.before ((startP _ _).trans ((ih _).trans ⟨2, rfl⟩))

end Decidability.M4N2.Narrow.N65
