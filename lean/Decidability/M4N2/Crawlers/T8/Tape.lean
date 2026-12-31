import Utmost.Local
import Utmost.Sweep

/-!
# Leftward scans for T8

Both tape words start at the head end. F starts B on 1, J and P
start B with 01 and 10101 pending on the right. Every return
carries 0101 on the left, with one or two extra ones for C or D.
The two tests for infinite runs are exact translation identities.
-/

namespace Decidability.M4N2.Crawlers.T8

/-- Standard-format TM (4, 2): `---1LB_1RC1LD_1RD0RB_0LA0LB` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | _, _ => .halt

open Utmost

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev Z (x : Word) := O :: x
abbrev U (x : Word) := O :: I :: x
abbrev V (x : Word) := I :: U x
abbrev T (x : Word) := I :: I :: x

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

def raw (w r : Word) : Config 4 2 := .running 1 (Tape.atL w r)
def bare (x r : Word) : Config 4 2 := .running 2 (Tape.atR (I :: x) r)

inductive Mode where
  | f | j | p

inductive Tag where
  | b | c | d

open Mode Tag

def start : Mode → Word → Word → Config 4 2
  | f, w, r => raw (I :: w) r
  | j, w, r => raw w (U r)
  | p, w, r => raw w (V (U r))

def finish : Tag → Word → Word → Config 4 2
  | b, x, r => .running 1 (Tape.atR (U (U x)) r)
  | c, x, r => bare (U (U x)) r
  | d, x, r => .running 3 (Tape.atR (T (U (U x))) r)

def pending : Word → Bool
  | 0 :: 1 :: _ => true
  | _ => false

def mark : Word → Bool
  | 1 :: 1 :: 0 :: 1 :: 0 :: 1 :: _ => true
  | _ => false

def perpetual (q : Fin 4) (t : Tape 2) : Bool :=
  t.head == O && ((q == 1 && t.left.isEmpty && pending t.right) ||
    (q == 3 && t.right.isEmpty && mark t.left))

abbrev Settles (s) := Rank.Reaches machine (stopAt perpetual) s
def Ends (m w) := ∀ r, Settles (start m w r)
def Pass (m w q x) := ∀ r, Reaches machine (start m w r) (finish q x r)

theorem periodJ (r) : run machine 5 (start j [] r) = start j [] (Z r) := by rfl
theorem periodD (x) : run machine 18 (finish d x []) = finish d (T x) [] := by rfl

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

theorem perpetual_sound (q t) (h : perpetual q t = true) : ¬ HaltsFrom machine q t := by
  obtain ⟨l, i, r⟩ := t
  simp only [perpetual, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.isEmpty_iff] at h
  rintro ⟨k, hk⟩
  apply Bool.false_ne_true
  refine Eq.trans (b := (run machine k (.running q ⟨l,i,r⟩)).isHalted) ?_ hk
  symm
  rcases h with ⟨rfl, ⟨⟨rfl, rfl⟩, h⟩ | ⟨⟨rfl, rfl⟩, h⟩⟩
  · unfold pending at h
    split at h
    · exact drift_runs (start j []) Z 5 (by decide) (fun _ => rfl) periodJ k _
    contradiction
  · unfold mark at h
    split at h
    · exact drift_runs (fun x => finish d x []) T 18 (by decide) (fun _ => rfl) periodD k _
    contradiction

theorem b0 (x r) : Reaches machine (finish b x (Z r)) (finish c x r) :=
  ⟨1, by cases r <;> rfl⟩
theorem c0 (x r) : Reaches machine (finish c x (Z r)) (finish d x r) :=
  ⟨1, by cases r <;> rfl⟩
theorem d0 (x r) : Reaches machine (finish d x (Z r)) (finish c (T x) r) :=
  ⟨17, by cases r <;> rfl⟩
theorem b1 (x r) : Reaches machine (finish b x (I :: r)) (finish b (I :: x) r) :=
  ⟨7, by cases r <;> rfl⟩
theorem c1 (x r) : Reaches machine (finish c x (I :: r)) (finish b (U x) r) :=
  ⟨1, by cases r <;> rfl⟩
theorem d1 (x r) : Reaches machine (finish d x (I :: r)) (start p x (Z (Z r))) :=
  ⟨11, by cases x <;> rfl⟩

theorem f1 (w r) : Reaches machine (start f (I :: w) r) (start j w r) :=
  ⟨2, by cases w <;> rfl⟩
theorem f011 (w r) : Reaches machine (start f (O :: I :: I :: w) r) (start f w (V r)) :=
  ⟨3, rfl⟩
theorem j0 (w r) : Reaches machine (start j (Z w) r) (start j w (Z r)) :=
  ⟨5, by cases w <;> rfl⟩

theorem lastF : Pass f [O,I] b [] := fun r => ⟨7, by cases r <;> rfl⟩
theorem baseF (w) : Pass f (O :: I :: O :: w) b w := fun r => ⟨7, by cases r <;> rfl⟩
theorem lastP : Pass p [] b [O,I] := fun r => ⟨6, by cases r <;> rfl⟩
theorem baseP (w) : Pass p (O :: w) b (U w) := fun r => ⟨6, by cases r <;> rfl⟩

end Decidability.M4N2.Crawlers.T8
