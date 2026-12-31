import Decidability.M4N2.Few2.F14.Glider
import Utmost.Local
import Utmost.Sweep

/-!
# The gliders #14, T20 and T19

The tables differ only on D reading 0. In each, A on a blank
left half escapes to the left. To the right there are a single
one and a short translating word. For #14 include the longer
translated cycle as well.
-/

namespace Decidability.M4N2.Gliders.Scan

open Utmost

inductive Kind where
  | f14 | t20 | t19
  deriving DecidableEq

def Kind.turn : Kind → Action 4 2
  | .f14 => .step 0 .L 0
  | .t20 => .step 1 .L 0
  | .t19 => .step 0 .R 0

def table (p : Kind) : TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step 1 .L 0
  | 0, 1 => .step 0 .R 1
  | 1, 0 => .step 1 .L 2
  | 1, 1 => .step 1 .R 0
  | 2, 0 => .step 0 .L 3
  | 2, 1 => .halt
  | 3, 0 => p.turn
  | 3, 1 => .step 0 .L 2
  | _, _ => .halt

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev Family := Word → Config 4 2

def wall : Kind → Word
  | .f14 => [I,I,I,O,O,O,O,I]
  | .t20 => [I,I,I,O,O,O,I]
  | .t19 => [I,I,I,O,O,I]

def longWall := I :: Few2.F14.leftPhase.right

def N (p : Kind) (q : Fin 4) (t : Tape 2) : Bool :=
  decide (q = 0 ∧ t.left = [] ∧ t.head = O ∨
    q = 1 ∧ (t.head :: t.right = [I] ∨ t.head :: t.right = wall p ∨
      p = .f14 ∧ t.head :: t.right = longWall))

abbrev Settles (p : Kind) (c) := Rank.Reaches (table p) (stopAt (N p)) c

def A (x l : Word) : Config 4 2 := .running 0 (Tape.atL l x)
def B (w l : Word) : Config 4 2 := .running 1 (Tape.atR l w)
def C (x l : Word) : Config 4 2 := .running 2 (Tape.atL l x)
def D (x l : Word) : Config 4 2 := .running 3 (Tape.atL l (O :: x))

def S (w l : Word) : Config 4 2 := B w (O :: l)

theorem repeats {M : TM 4 2} {f : Family} {n : Nat} (hn : 0 < n)
    (step : ∀ l, ∃ t, run M n (f l) = f t)
    (live : ∀ l, (f l).isHalted = false) (l) : ¬ Halts M (f l) := by
  rintro ⟨k, h⟩
  induction k using Nat.strongRecOn generalizing l with
  | _ k ih =>
    obtain ⟨t, r⟩ := step l
    rcases Nat.lt_or_ge k n with lt | ge
    · rw [show n = k + (n-k) by omega, run_add] at r
      cases e : run M k (f l) with
      | running => rw [e] at h; contradiction
      | halted =>
        have a := live t
        rw [e, run_halted] at r
        rw [← r] at a
        contradiction
    · rw [show k = n + (k-n) by omega, run_add, r] at h
      exact ih (k-n) (by omega) t h

theorem escape (p : Kind) (r) : ¬ Halts (table p) (A r []) :=
  repeats (f := fun x => A x []) (n := 1) (by decide)
    (fun x => ⟨I :: x, rfl⟩) (fun _ => rfl) r

theorem glide (p : Kind) (l) : ¬ Halts (table p) (B [I] l) :=
  repeats (n := 3) (by decide) (fun l => ⟨O :: l, rfl⟩) (fun _ => rfl) l

theorem wall_cycle (p : Kind) (l) : ¬ Halts (table p) (B (wall p) l) := by
  cases p with
  | f14 => exact repeats (n := 25) (by decide) (fun l => ⟨O :: l, rfl⟩) (fun _ => rfl) l
  | t20 => exact repeats (n := 21) (by decide) (fun l => ⟨O :: l, rfl⟩) (fun _ => rfl) l
  | t19 => exact repeats (n := 19) (by decide) (fun l => ⟨O :: l, rfl⟩) (fun _ => rfl) l

theorem long_cycle (l) : ¬ Halts (table .f14) (B longWall l) := by
  have h := Few2.F14.never l
  rw [← Few2.F14.code_eq, TM.ofCode_code] at h
  exact h

theorem sound (p) : ∀ q t, N p q t = true → ¬ HaltsFrom (table p) q t := by
  rintro q ⟨l, i, r⟩ h
  simp only [N, decide_eq_true_eq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h | h | ⟨rfl, h⟩⟩
  · exact escape p r
  · have u := glide p l
    rw [← h] at u
    exact u
  · have u := wall_cycle p l
    rw [← h] at u
    exact u
  · have u := long_cycle l
    rw [← h] at u
    exact u

end Decidability.M4N2.Gliders.Scan
