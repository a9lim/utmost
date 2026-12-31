import Decidability.M4N2.Narrow.N36.Scan
import Utmost.Local
import Utmost.Sweep

/-!
# Realizing the scans of #36

A on 1 with no more cells to its left is a glider. In three
steps it is in the same position relative to the blank half
with one more 1 on the right. All other exits used here are
verified by short runs or by composition.
-/

namespace Decidability.M4N2.Narrow.N36

/-- Standard-format TM (4, 2): `---0LB_1RC1LD_1LA0RD_1RC1RA` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | _, _ => .halt

open Utmost Phase Out

def perpetual (q : Fin 4) (t : Tape 2) : Bool :=
  q == 0 && t.head == I && t.left.isEmpty

abbrev Settles (s) := Rank.Reaches machine (stopAt perpetual) s

def enter (q : Fin 4) (l r : Word) : Config 4 2 :=
  .running q (Tape.atR l r)

def start (w r : Word) : Config 4 2 := .running 0 ⟨w, I, r⟩

theorem glide_runs (k : Nat) (r) : (run machine k (start [] r)).isHalted = false := by
  induction k using Nat.strongRecOn generalizing r with
  | _ k prev =>
    match k with
    | 0 | 1 | 2 => rfl
    | n+3 => exact prev n (by omega) (I :: r)

theorem perpetual_sound (q t) (h : perpetual q t = true) : ¬ HaltsFrom machine q t := by
  obtain ⟨l, i, r⟩ := t
  simp only [perpetual, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
  rintro ⟨k, hk⟩
  exact Bool.false_ne_true ((glide_runs k r).symm.trans hk)

def exit : Phase → Word → Word → Config 4 2
  | c, x, r => enter 2 (P x) r
  | d, x, r => enter 3 (O :: P x) r
  | a, x, r => enter 0 (I :: O :: P x) r

def Arrive (s : Config 4 2) (r : Word) : Out → Prop
  | stop => Settles s
  | ret q x => Reaches machine s (exit q x r)

variable {s s' : Config 4 2} {r w x : Word} {u : Out}

theorem Arrive.before (p : Arrive s' r u) (h : Reaches machine s s') :
    Arrive s r u := by
  cases u with
  | stop => exact Rank.reaches_of_reaches h p
  | ret => exact h.trans p

theorem Arrive.next (p : Arrive s (I :: r) u) : Arrive s r (tick u) := by
  cases u with
  | stop => exact p
  | ret q =>
    cases q with
    | c | d => exact Reaches.trans p ⟨1, by cases r <;> rfl⟩
    | a => exact Reaches.trans p ⟨5, by cases r <;> rfl⟩

theorem lead (w r) : Reaches machine (start (O :: w) r) (start w (I :: r)) :=
  ⟨3, rfl⟩

theorem ones (w r) :
    Reaches machine (start (I :: I :: w) r) (start (I :: w) (O :: r)) :=
  ⟨3, rfl⟩

theorem Scan.sound (p : Scan w u) (r) : Arrive (start (I :: w) r) r u := by
  induction p generalizing r with
  | nil | zero => exact ⟨5, by cases r <;> rfl⟩
  | done _ ih => exact Rank.reaches_of_reaches (ones _ _) (ih _)
  | halt _ ih =>
    exact Rank.reaches_of_reaches (ones _ _) (Rank.reaches_of_reaches (ih _) ⟨1, rfl⟩)
  | back _ ih => exact (ones _ _).trans ((ih _).trans ⟨1, by cases r <;> rfl⟩)
  | nest _ _ ih ig =>
    exact (ig (I :: I :: r)).next.next.before
      ((ones _ _).trans ((ih _).trans ⟨4, rfl⟩))

end Decidability.M4N2.Narrow.N36
