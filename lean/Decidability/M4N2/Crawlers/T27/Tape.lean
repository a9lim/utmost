import Utmost.Local
import Utmost.Sweep

/-!
# T27 and the two ends of the tape

The leftward B scan reads its nearest cell first. Its two possible
returns read the right word in C or in D with an extra 0 on the left.
A pending U is 01, a pending V is 111. Two implicit right blanks can
restart the scan with 11 pending. Three exact drift identities detect
the infinite runs.
-/

namespace Decidability.M4N2.Crawlers.T27

/-- Standard-format TM (4, 2): `1LB---_1RC1LD_0RD0RC_1LA0LB` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | _, _ => .halt

open Utmost

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev U (r : Word) := O :: I :: r
abbrev V (r : Word) := I :: I :: I :: r
abbrev Z (x : Word) := O :: O :: O :: x
abbrev P (x : Word) := I :: Z x
abbrev H (x : Word) := I :: P x
abbrev L : Word := [I, I]
abbrev key : Word := [I, I, I, I, I, I, I, I, O, I]

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

def F (w r : Word) : Config 4 2 := .running 1 (Tape.atL w r)
def C (x r : Word) : Config 4 2 := .running 2 (Tape.atR x r)
def D (x r : Word) : Config 4 2 := .running 3 (Tape.atR (O :: x) r)

def drift : Word → Bool
  | 0 :: 0 :: 0 :: _ => true
  | 0 :: 1 :: 1 :: 1 :: 0 :: 0 :: 0 :: _ => true
  | _ => false

def perpetual (q : Fin 4) (t : Tape 2) : Bool :=
  (q == 1 && t.head :: t.left == key) ||
  (q == 3 && t.head == O && t.right.isEmpty && drift t.left)

abbrev Settles (s) := Rank.Reaches machine (stopAt perpetual) s

theorem periodB (r) : run machine 77 (F key r) = F key (V r) := by
  let a : Config 4 2 := .running 0 ⟨[], O, [I,I,O,I,I,I,I,O,I,O,I] ++ r⟩
  let b : Config 4 2 := .running 0 ⟨[I,I,I,I,O,O,O,I], O, I :: I :: O :: I :: r⟩
  let c := D [I,I,O,I] ([I,I,I,I,I,I,O,I] ++ r)
  rw [show 77 = 19 + 58 from rfl, run_add, show run machine 19 (F key r) = a from rfl,
    show 58 = 19 + 39 from rfl, run_add, show run machine 19 a = b from rfl,
    show 39 = 19 + 20 from rfl, run_add, show run machine 19 b = c from rfl]
  rfl
theorem period0 (x) : run machine 6 (D (O :: O :: x) []) = D (O :: O :: I :: O :: x) [] := by rfl
theorem period1 (x) : run machine 21 (D (V (Z x)) []) = D (V (Z (I :: x))) [] := by rfl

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
  rcases h with ⟨rfl, h⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩
  · obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact drift_runs (F key) V 77 (by decide) (fun _ => rfl) periodB k r
  unfold drift at h
  split at h
  · exact drift_runs (fun x => D (O :: O :: x) []) (fun x => I :: O :: x)
      6 (by decide) (fun _ => rfl) period0 k _
  · exact drift_runs (fun x => D (V (Z x)) []) (List.cons I)
      21 (by decide) (fun _ => rfl) period1 k _
  · contradiction

theorem cL (x) : Settles (C x L) := ⟨3, rfl⟩
theorem dL (x) : Settles (D (P x) L) := ⟨6, rfl⟩
theorem stuck (r) : Settles (F key r) := ⟨0, rfl⟩

theorem fromD (x r) : Reaches machine (D x (U r)) (F x (V r)) :=
  ⟨2, by cases x <;> rfl⟩
theorem fromL (x) : Reaches machine (D x L) (F x (U L)) :=
  ⟨10, by cases x <;> rfl⟩

theorem stepU (x r) :
    Reaches machine (F (I :: I :: x) r) (F x (U r)) := ⟨2, by cases x <;> rfl⟩
theorem stepV (x r) :
    Reaches machine (F (I :: O :: O :: x) r) (F x (V r)) := ⟨3, by cases x <;> rfl⟩
theorem halt (x r) : Settles (F (I :: O :: I :: x) r) := ⟨3, rfl⟩
theorem cU (x r) : Reaches machine (C x (U r)) (D (I :: x) r) :=
  ⟨4, by cases r <;> rfl⟩
theorem cV (x r) : Reaches machine (C x (V r)) (C (Z x) r) :=
  ⟨3, by cases r <;> rfl⟩
theorem dV (x r) : Reaches machine (D x (V r)) (D (V x) r) :=
  ⟨9, by cases r <;> rfl⟩

end Decidability.M4N2.Crawlers.T27
