import Decidability.M4N2.Few.F12.Scan
import Utmost.Local
import Utmost.Sweep

/-!
# The boundary configurations of #12

A left background of blanks sends B and C left forever. The other
two tests detect B on 111 and 1111101 followed by blanks. These move
one cell right every 5 and 19 steps, respectively.
-/

namespace Decidability.M4N2.Few.F12

/-- Standard-format TM (4, 2): `0LB---_1LC0RD_1LB0LA_1LC1RB` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

open Utmost Cmd Out

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev V (w : Word) := I :: I :: O :: I :: w

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

def put : Stack → Word → Word
  | [], l => l
  | T :: k, l => O :: put k l
  | R :: k, l => I :: O :: put k l

def left (q : Fin 4) (l w : Word) : Config 4 2 :=
  .running q (Tape.atL l w)

def right (l w : Word) : Config 4 2 :=
  .running 1 (Tape.atR l w)

abbrev C (l : Word) (k : Stack) (w : Word) := left 2 (put k l) (I :: w)
abbrev F (l : Word) (k : Stack) (w : Word) := right (put k l) (I :: I :: I :: w)
abbrev wall (l : Word) (k : Stack) := C l k (V [])

def perpetual (q : Fin 4) (t : Tape 2) : Bool :=
  (q == 2 && t.head == O && t.left.isEmpty) ||
  (q == 1 && (t.head :: t.right == [I,I,I] || t.head :: t.right == I :: I :: I :: V []))

abbrev Settles (s) := Rank.Reaches machine (stopAt perpetual) s

theorem left_runs (k : Nat) (r) :
    (run machine k (left 1 [] r)).isHalted = false ∧
    (run machine k (left 2 [] r)).isHalted = false := by
  induction k generalizing r with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih => exact ⟨(ih (I :: r)).2, (ih (I :: r)).1⟩

theorem drift_runs (w : Word) (n : Nat) (pos : 0 < n)
    (period : ∀ l, run machine n (F l [] w) = F (O :: l) [] w) (k : Nat) (l) :
    (run machine k (F l [] w)).isHalted = false := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    have h := ih (O :: l)
    cases e : run machine (k+1) (F l [] w) with
    | running => rfl
    | halted =>
      rw [← period, ← run_add, show n + k = k + 1 + (n-1) by omega, run_add, e, run_halted] at h
      contradiction

theorem perpetual_sound (q t) (h : perpetual q t = true) : ¬ HaltsFrom machine q t := by
  obtain ⟨l, i, r⟩ := t
  simp only [perpetual, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.isEmpty_iff] at h
  rintro ⟨k, hk⟩
  apply Bool.false_ne_true
  refine Eq.trans (b := (run machine k (.running q ⟨l,i,r⟩)).isHalted) ?_ hk
  symm
  rcases h with ⟨⟨h, rfl⟩, rfl⟩ | ⟨rfl, h | h⟩
  · subst q
    exact (left_runs k r).2
  · obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact drift_runs [] 5 (by decide) (fun _ => rfl) k l
  · obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact drift_runs (V []) 19 (by decide) (fun _ => rfl) k l

theorem runner (l k) : Settles (F l k []) := ⟨0, rfl⟩
theorem glider (l k) : Settles (F l k (V [])) := ⟨0, rfl⟩

/-- What the scan may assume about the unexamined left half. -/
structure Ready (l : Word) : Prop where
  c : ∀ w, Settles (left 2 l (I :: w))
  b : ∀ w, Settles (left 1 l (I :: I :: w))
  a : ∀ w, Settles (left 1 l (O :: O :: I :: w))

def At (l : Word) (s : Config 4 2) (w : Word) : Out → Prop
  | done => Ready l → Settles s
  | three t => Reaches machine s (F l t w)
  | four t => Reaches machine s (F l t (I :: w))

theorem At.before {l s t w u} (p : Reaches machine s t) (h : At l t w u) :
    At l s w u := by
  cases u with
  | done => exact fun a => Rank.reaches_of_reaches p (h a)
  | three | four => exact p.trans h

theorem At.one {l s w u} (h : At l s (I :: w) u) : At l s w (one u) := by
  cases u with
  | done | three => exact h
  | four => exact Reaches.trans h ⟨2, rfl⟩

private def atThree : Config 4 2 → Bool
  | .running 1 ⟨_, 1, 1 :: 1 :: _⟩ => true
  | _ => false

theorem At.unpair {l t w u} (h : At l (C l (pair t) w) w u) :
    At l (C l t (V w)) w u := by
  have step : run machine 6 (C l (pair t) w) = C l t (V w) := by
    unfold C pair
    simp only [put]
    cases put t l <;> rfl
  cases u
  case done =>
    intro a
    obtain ⟨n, e⟩ := h a
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 => exact False.elim (Bool.false_ne_true e)
    | n+6 =>
      rw [Nat.add_comm n, run_add, step] at e
      exact ⟨n, e⟩
  all_goals obtain ⟨n, e⟩ := h <;> match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      exact False.elim (Bool.false_ne_true (congrArg atThree e))
    | n+6 =>
      rw [Nat.add_comm n, run_add, step] at e
      exact ⟨n, e⟩

end Decidability.M4N2.Few.F12
