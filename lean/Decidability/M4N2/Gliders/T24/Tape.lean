import Utmost.Local
import Utmost.Sweep

/-!
# T24 on arbitrary tape halves

The B scan reads the left half, nearest cell first. Its two possible
returns read the right half in B with 00 on the left or D with a
single 0 on the left. The checks for infinite motion include the
leftward B drift and two rightward drifts with distinct periods.
-/

namespace Decidability.M4N2.Gliders.T24

/-- Standard-format TM (4, 2): `1LB---_1LC0RD_0LB1LA_1RB0RB` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

open Utmost

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev P (x : Word) := O :: O :: x
abbrev Y (x : Word) := I :: O :: x
abbrev U (r : Word) := O :: I :: r
abbrev W (r : Word) := I :: I :: I :: r

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

inductive Exit where
  | b (x : Word)
  | d (x : Word)

open Exit

def F (x r : Word) : Config 4 2 := .running 1 (Tape.atL x r)

def out : Exit → Word → Config 4 2
  | b x, r => .running 1 (Tape.atR (P x) r)
  | d x, r => .running 3 (Tape.atR (O :: x) r)

def S : Exit → Exit
  | d x => b x
  | b x => d (P x)

def V : Exit → Exit
  | d x => b (P x)
  | b x => d (P (P x))

def glide : Exit → Bool
  | b (1 :: 0 :: 1 :: 0 :: 1 :: _) => true
  | d (1 :: 0 :: 1 :: 0 :: _) => true
  | _ => false

def rightward (q : Fin 4) (l : Word) : Bool :=
  match q.val, l with
  | 1, 0 :: 0 :: x => glide (b x)
  | 3, 0 :: x => glide (d x)
  | _, _ => false

def perpetual (q : Fin 4) (t : Tape 2) : Bool :=
  t.head == O && ((q == 1 && t.left.isEmpty) ||
    (t.right.isEmpty && rightward q t.left))

abbrev Settles (s) := Rank.Reaches machine (stopAt perpetual) s

theorem periodL (r) : run machine 2 (F [] r) = F [] (U r) := rfl
theorem periodB (x) : run machine 23 (out (b (Y (Y (I :: x)))) []) =
    out (b (Y (Y (I :: O :: x)))) [] := by rfl
theorem periodD (x) : run machine 21 (out (d (Y (Y x))) []) =
    out (d (Y (Y (Y (O :: x))))) [] := by rfl

theorem drift_runs (f : Word → Config 4 2) (g : Word → Word) (n : Nat)
    (pos : 0 < n) (start : ∀ x, (f x).isHalted = false)
    (step : ∀ x, run machine n (f x) = f (g x)) (k : Nat) (x) :
    (run machine k (f x)).isHalted = false := by
  induction k generalizing x with
  | zero => exact start _
  | succ k ih =>
    have h := ih (g x)
    cases e : run machine (k+1) (f x) with
    | running => rfl
    | halted =>
      rw [← step, ← run_add, show n + k = k + 1 + (n-1) by omega, run_add, e, run_halted] at h
      contradiction


theorem safe (e : Exit) (h : glide e = true) (k) :
    (run machine k (out e [])).isHalted = false := by
  unfold glide at h
  split at h
  · exact drift_runs (fun x => out (b (Y (Y (I :: x)))) []) (List.cons O)
      23 (by decide) (fun _ => rfl) periodB k _
  · exact drift_runs (fun x => out (d (Y (Y x))) []) (fun x => Y (O :: x))
      21 (by decide) (fun _ => rfl) periodD k _
  · contradiction

theorem perpetual_sound (q t) (h : perpetual q t = true) : ¬ HaltsFrom machine q t := by
  obtain ⟨l, i, r⟩ := t
  simp only [perpetual, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.isEmpty_iff] at h
  obtain ⟨rfl, h⟩ := h
  rintro ⟨k, hk⟩
  apply Bool.false_ne_true
  refine Eq.trans (b := (run machine k (.running q ⟨l,O,r⟩)).isHalted) ?_ hk
  symm
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, h⟩
  · exact drift_runs (F []) U 2 (by decide) (fun _ => rfl) periodL k r
  unfold rightward at h
  split at h
  · rename_i x hq
    have e : q = 1 := Fin.ext hq
    subst q
    exact safe (b x) h k
  · rename_i x hq
    have e : q = 3 := Fin.ext hq
    subst q
    exact safe (d x) h k
  · contradiction

theorem stop (e) (h : glide e = true) : Settles (out e []) := by
  unfold glide at h
  split at h
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · contradiction

theorem pairD (x r) : Reaches machine (out (d x) (U r)) (out (d (Y x)) r) :=
  ⟨2, by cases r <;> rfl⟩
theorem zeroB (x r) : Reaches machine (out (b x) (O :: r)) (F (O :: x) (U r)) :=
  ⟨2, rfl⟩
theorem zerosD (x r) : Reaches machine (out (d x) (P r)) (F x (W r)) :=
  ⟨4, by cases x <;> rfl⟩
theorem single (e r) : Reaches machine (out e (I :: r)) (out (S e) r) :=
  ⟨1, by cases e <;> cases r <;> rfl⟩
theorem triple (e r) : Reaches machine (out e (W r)) (out (V e) r) :=
  ⟨3, by cases e <;> cases r <;> rfl⟩

end Decidability.M4N2.Gliders.T24
