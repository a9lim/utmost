import Utmost.Local
import Utmost.Sweep

/-!
# The machine #31 and its two ways not to halt

A at the right end of a trail that starts with 1 is a glider moving right, and A on an
all-blank left half walks left forever.
-/

namespace Decidability.M4N2.Narrow.N31

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev P (w : Word) : Word := O :: I :: O :: w

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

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

open Utmost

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

end Decidability.M4N2.Narrow.N31
