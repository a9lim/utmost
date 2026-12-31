import Decidability.M4N2.Narrow.N31.Scan
import Utmost.Local
import Utmost.Sweep

/-!
# Realizing the right scans of #31

On an all-blank right half the scan in B takes one step to the
right-moving glider. The other nonhalting case needed is A on
an all-blank left half.
-/

namespace Decidability.M4N2.Narrow.N31

/-- Standard-format TM (4, 2): `0LA0RB_1RA0LC_1LD---_1LB0LD` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .halt
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | _, _ => .halt

open Utmost Phase Out

def perpetual (q : Fin 4) (t : Tape 2) : Bool :=
  q == 0 && t.head == O &&
  (t.left.isEmpty || (t.left.head? == some I && t.right.isEmpty))

abbrev Settles (s) := Rank.Reaches machine (stopAt perpetual) s

def enter (q : Fin 4) (l w : Word) : Config 4 2 :=
  .running q (Tape.atR l w)

def exit (q : Fin 4) (l w : Word) : Config 4 2 :=
  .running q (Tape.atL l w)

theorem escape (r) : Settles (exit 0 [] r) := ⟨0, rfl⟩

theorem glider (l) : Settles (enter 0 (I :: l) []) := ⟨0, rfl⟩

theorem escape_runs (k : Nat) (r) : (run machine k (exit 0 [] r)).isHalted = false := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => exact ih (O :: r)

theorem glide_runs (k : Nat) (l) :
    (run machine k (enter 0 (I :: l) [])).isHalted = false := by
  induction k using Nat.strongRecOn generalizing l with
  | _ k prev =>
    match k with
    | 0 | 1 | 2 => rfl
    | n+3 => exact prev n (by omega) (O :: l)

theorem perpetual_sound (q t) (h : perpetual q t = true) : ¬ HaltsFrom machine q t := by
  obtain ⟨l, i, r⟩ := t
  simp only [perpetual, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.isEmpty_iff] at h
  rintro ⟨k, hk⟩
  rcases h with ⟨⟨rfl, rfl⟩, h⟩
  rcases h with rfl | ⟨a, rfl⟩
  · exact Bool.false_ne_true ((escape_runs k r).symm.trans hk)
  · cases l with
    | nil => contradiction
    | cons j l =>
      have : j = I := Option.some.inj a
      subst j
      exact Bool.false_ne_true ((glide_runs k l).symm.trans hk)

/-- On words beginning in zero skip the first two steps, to A on 1.
This same configuration occurs inside the scan on 10w. -/
def start (l w : Word) : Config 4 2 :=
  if w.head? = some O then enter 0 l (I :: w) else enter 1 l (O :: w)

def state : Phase → Fin 4
  | b => 1
  | c => 2
  | d => 3

def Arrive (s : Config 4 2) (l : Word) : Out → Prop
  | stop => Settles s
  | ret q x => Reaches machine s (exit (state q) l x)

variable {s s' : Config 4 2} {l w x : Word} {u : Out}

theorem Arrive.before (p : Arrive s' l u) (h : Reaches machine s s') :
    Arrive s l u := by
  cases u with
  | stop => exact Rank.reaches_of_reaches h p
  | ret => exact h.trans p

theorem launch (l w) : Reaches machine (enter 1 l (O :: w)) (start l w) := by
  match w with
  | [] => exact ⟨0, rfl⟩
  | i :: w =>
    rcases bit i with rfl | rfl
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩

theorem start_zero (l w) :
    Reaches machine (start l (O :: w)) (start (O :: l) w) :=
  Reaches.trans ⟨1, rfl⟩ (launch (O :: l) w)

theorem start_one (l w) :
    Reaches machine (start l (I :: O :: w)) (start (I :: l) (O :: w)) := ⟨1, rfl⟩

theorem Scan.from_start (p : Scan w u) (l) : Arrive (start l w) l u := by
  induction p generalizing l with
  | nil => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (glider l)
  | single => exact Rank.reaches_of_reaches ⟨3, rfl⟩ (glider (O :: I :: l))
  | pair => exact ⟨5, by cases l <;> rfl⟩
  | end1 _ ih => exact Rank.reaches_of_reaches (start_one _ _) (ih _)
  | ic _ ih =>
    exact Rank.reaches_of_reaches (start_one _ _) (Rank.reaches_of_reaches (ih _) ⟨1, rfl⟩)
  | ib _ ih | id _ ih =>
    exact (start_one _ _).trans ((ih _).trans ⟨1, by cases l <;> rfl⟩)
  | end0 _ ih => exact Rank.reaches_of_reaches (start_zero _ _) (ih _)
  | oc _ ih | od _ ih =>
    exact (start_zero _ _).trans ((ih _).trans ⟨1, by cases l <;> rfl⟩)
  | @again _ x _ _ _ ih ig =>
    exact (ig l).before ((start_zero _ _).trans ((ih _).trans (launch l x)))

theorem Scan.sound (p : Scan w u) (l) : Arrive (enter 1 l (O :: w)) l u :=
  (p.from_start l).before (launch l w)

end Decidability.M4N2.Narrow.N31
