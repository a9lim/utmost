import Utmost.Local
import Utmost.Sweep

/-!
# M3 (#66) on right words

G is the scan just after B crosses a zero. The exit reads the
nearest untouched left cell in B or D. Infinite motion is detected
at the right blank and on a leftward drift of two cells per period.
-/

namespace Decidability.M4N2.Gliders.M3

/-- Standard-format TM (4, 2): `---1LB_1RC0LD_0RB1RC_1LA0LB` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | _, _ => .halt

open Utmost

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev P (x : Word) := O :: O :: x
abbrev U (x : Word) := O :: I :: x
abbrev J (x : Word) := I :: I :: x
abbrev H (x : Word) := I :: I :: O :: x
abbrev key (x : Word) := P (H (P (J x)))
abbrev mid (x : Word) := H (P (P (H x)))

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

inductive Tag where
  | b | d

open Tag

def flip : Tag → Tag
  | b => d
  | d => b

def G (w l : Word) : Config 4 2 := .running 2 (Tape.atR (I :: l) w)

def out : Tag → Word → Word → Config 4 2
  | b, x, l => .running 1 (Tape.atL l x)
  | d, x, l => .running 3 (Tape.atL l x)

def glide : Word → Bool
  | 0 :: 0 :: 1 :: 1 :: 0 :: 0 :: 0 :: 1 :: 1 :: _ => true
  | _ => false

def perpetual (q : Fin 4) (t : Tape 2) : Bool :=
  q == 1 && t.head == O && (t.right.isEmpty || (t.left.isEmpty && glide t.right))

abbrev Settles (k) := Rank.Reaches machine (stopAt perpetual) k

theorem first (x) : run machine 25 (out b (key x) []) = out b (mid x) [] := by rfl
theorem second (x) : run machine 25 (out b (mid x) []) = out b (key (P x)) [] := by rfl
theorem period (x) : run machine 50 (out b (key x) []) = out b (key (P x)) [] := by
  rw [show 50 = 25 + 25 from rfl, run_add, first, second]

theorem endless (f : Word → Config 4 2) (s : Word → Word)
    (start : ∀ a, (f a).isHalted = false)
    (next : ∀ a, ∃ n, 0 < n ∧ run machine n (f a) = f (s a)) (k : Nat) (a) :
    (run machine k (f a)).isHalted = false := by
  induction k generalizing a with
  | zero => exact start _
  | succ k ih =>
    obtain ⟨n, pos, step⟩ := next a
    have h := ih (s a)
    cases e : run machine (k+1) (f a) with
    | running => rfl
    | halted =>
      rw [← step, ← run_add, show n + k = k + 1 + (n-1) by omega, run_add, e, run_halted] at h
      contradiction


theorem perpetual_sound (q t) (h : perpetual q t = true) : ¬ HaltsFrom machine q t := by
  obtain ⟨l,i,r⟩ := t
  simp only [perpetual, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.isEmpty_iff] at h
  obtain ⟨⟨rfl,rfl⟩,h⟩ := h
  rintro ⟨n, hn⟩
  apply Bool.false_ne_true
  refine Eq.trans (b := (run machine n (.running 1 ⟨l,O,r⟩)).isHalted) ?_ hn
  symm
  rcases h with rfl | ⟨rfl, h⟩
  · exact endless (fun w => .running 1 ⟨w,O,[]⟩) U (fun _ => rfl)
      (fun _ => ⟨2,by decide,rfl⟩) n l
  unfold glide at h
  split at h
  · exact endless (fun w => out b (key w) []) P (fun _ => rfl)
      (fun _ => ⟨50,by decide,period _⟩) n _
  · contradiction

theorem stop (x) (h : glide x = true) : Settles (out b x []) := by
  unfold glide at h
  split at h
  · exact ⟨0,rfl⟩
  · contradiction

theorem start (x l) : Reaches machine (out b x (O :: l)) (G x l) :=
  ⟨1,by cases x <;> rfl⟩
theorem one (x l) : Reaches machine (G (I :: x) l) (G x (I :: l)) :=
  ⟨1,by cases x <;> rfl⟩
theorem pair (x l) : Reaches machine (G (P x) l) (G x (U l)) :=
  ⟨2,by cases x <;> rfl⟩
theorem hit (x l) : Reaches machine (G (U x) l) (out b (H x) l) :=
  ⟨4,by cases l <;> rfl⟩
theorem consume (q x l) : Reaches machine (out q x (I :: l)) (out (flip q) (O :: x) l) :=
  ⟨1,by cases q <;> cases l <;> rfl⟩
theorem turn (x l) : Reaches machine (out d x (U l)) (out b (J x) l) :=
  ⟨2,by cases l <;> rfl⟩

end Decidability.M4N2.Gliders.M3
