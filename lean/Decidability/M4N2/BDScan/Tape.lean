import Utmost.Local
import Utmost.Sweep

/-!
# Shared right scan of #19 and #38

A return crosses a left-hand 1 in B or D. Both machines erase the
1 and move left. Machine #19 keeps the state and #38 swaps B and D.
They agree on the other six transitions.
-/

namespace Decidability.M4N2.BDScan

open Utmost

inductive Variant where
  | keep | swap

inductive Tag where
  | b | d

open Variant Tag

def alter : Variant → Tag → Tag
  | keep, q => q
  | swap, b => d
  | swap, d => b

def state : Tag → Fin 4
  | b => 1
  | d => 3

/-- #19 `---1LB_1RC0LB_0RB0LD_1LA0LD` and #38 `---1LB_1RC0LD_0RB0LD_1LA0LB`. -/
def machine (v : Variant) : TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step 1 .L 1
  | 1, 0 => .step 1 .R 2
  | 1, 1 => .step 0 .L (state (alter v b))
  | 2, 0 => .step 0 .R 1
  | 2, 1 => .step 0 .L 3
  | 3, 0 => .step 1 .L 0
  | 3, 1 => .step 0 .L (state (alter v d))
  | _, _ => .halt

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev P (x : Word) := O :: O :: x
abbrev U (x : Word) := O :: I :: x
abbrev J (x : Word) := I :: I :: x
abbrev H (x : Word) := I :: I :: O :: x
abbrev key (x : Word) := P (H (P (I :: x)))

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

def G (w l : Word) : Config 4 2 := .running 2 (Tape.atR (I :: l) w)

def out (q : Tag) (x l : Word) : Config 4 2 :=
  .running (state q) (Tape.atL l x)

def glide : Variant → Word → Bool
  | swap, 0 :: 0 :: 1 :: 1 :: 0 :: 0 :: 0 :: 1 :: _ => true
  | _, _ => false

def perpetual (v : Variant) (q : Fin 4) (t : Tape 2) : Bool :=
  q == 1 && t.head == O && (t.right.isEmpty || (t.left.isEmpty && glide v t.right))

abbrev Settles (v) (k) := Rank.Reaches (machine v) (stopAt (perpetual v)) k

theorem period (x) : run (machine swap) 27 (out b (key x) []) =
    out b (key (O :: x)) [] := by rfl

theorem endless (v) (f : Word → Config 4 2) (s : Word → Word)
    (start : ∀ a, (f a).isHalted = false)
    (next : ∀ a, ∃ n, 0 < n ∧ run (machine v) n (f a) = f (s a)) (k : Nat) (a) :
    (run (machine v) k (f a)).isHalted = false := by
  induction k generalizing a with
  | zero => exact start _
  | succ k ih =>
    obtain ⟨n, pos, step⟩ := next a
    have h := ih (s a)
    cases e : run (machine v) (k+1) (f a) with
    | running => rfl
    | halted =>
      rw [← step, ← run_add, show n + k = k + 1 + (n-1) by omega, run_add, e, run_halted] at h
      contradiction

theorem perpetual_sound (v q t) (h : perpetual v q t = true) : ¬ HaltsFrom (machine v) q t := by
  obtain ⟨l,i,r⟩ := t
  simp only [perpetual, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.isEmpty_iff] at h
  obtain ⟨⟨rfl,rfl⟩,h⟩ := h
  rintro ⟨n, hn⟩
  apply Bool.false_ne_true
  refine Eq.trans (b := (run (machine v) n (.running 1 ⟨l,O,r⟩)).isHalted) ?_ hn
  symm
  rcases h with rfl | ⟨rfl, h⟩
  · exact endless v (fun w => .running 1 ⟨w,O,[]⟩) U (fun _ => rfl)
      (fun _ => ⟨2,by decide,rfl⟩) n l
  unfold glide at h
  split at h
  · exact endless swap (fun w => out b (key w) []) (O :: ·) (fun _ => rfl)
      (fun _ => ⟨27,by decide,period _⟩) n _
  · contradiction

theorem stop {v x} (h : glide v x = true) : Settles v (out b x []) := by
  unfold glide at h
  split at h
  · exact ⟨0,rfl⟩
  · contradiction

theorem start (v x l) : Reaches (machine v) (out b x (O :: l)) (G x l) :=
  ⟨1,by cases x <;> rfl⟩

theorem one (v x l) : Reaches (machine v) (G (I :: x) l) (out (alter v d) (P x) l) :=
  ⟨2,by cases l <;> rfl⟩

theorem pair (v x l) : Reaches (machine v) (G (P x) l) (G x (U l)) :=
  ⟨2,by cases x <;> rfl⟩

theorem hit (x l) : Reaches (machine swap) (G (U x) l) (out b (H x) l) :=
  ⟨4,by cases l <;> rfl⟩

theorem again (x l) : Reaches (machine keep) (G (U x) l) (G (O :: x) (I :: l)) :=
  ⟨3,rfl⟩

theorem consume (v q x l) :
    Reaches (machine v) (out q x (I :: l)) (out (alter v q) (O :: x) l) :=
  ⟨1,by cases q <;> cases l <;> rfl⟩

theorem turn (v x l) : Reaches (machine v) (out d x (U l)) (out b (J x) l) :=
  ⟨2,by cases l <;> rfl⟩

end Decidability.M4N2.BDScan
