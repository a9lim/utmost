import Decidability.M4N2.Gliders.Scan.Rules

/-!
# Reduction from all starts to one word recursion

After a return, process the first cell of the unscanned left word.
A on a 1 starts a fresh scan. The other cases are individual
steps. At the left end all three return states escape.
-/

namespace Decidability.M4N2.Gliders.Scan

open Utmost

theorem bit : ∀ i : Fin 2, i = O ∨ i = I := by decide

variable {p : Kind} (total : Total p)

structure Left (p : Kind) (l : Word) : Prop where
  a : ∀ x, Settles p (A x l)
  c : ∀ x, Settles p (C x l)
  d : ∀ x, Settles p (D x l)

omit total in
theorem Left.ret {c l a} (h : Left p l) (t : Return p c l a) : Settles p c := by
  cases a with
  | done => exact t
  | a x => exact Rank.reaches_of_reaches t (h.a x)
  | d x => exact Rank.reaches_of_reaches t (h.d x)

theorem left_nil (p) : Left p [] := by
  have a : ∀ x, Settles p (A x []) := fun _ => ⟨0, rfl⟩
  have d : ∀ x, Settles p (D x []) := fun x =>
    Rank.reaches_of_reaches (zeroD p x []) (a _)
  exact ⟨a, fun x => Rank.reaches_of_reaches ⟨1, rfl⟩ (d x), d⟩

include total

theorem left (l) : Left p l := by
  induction l with
  | nil => exact left_nil p
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · exact ⟨fun x => Rank.reaches_of_reaches (zeroA _ _ _) (ih.a _),
        fun x => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih.d x),
        fun x => Rank.reaches_of_reaches (zeroD _ _ _) (ih.a _)⟩
    · constructor
      · intro x
        obtain ⟨_, t⟩ := total x
        exact Rank.reaches_of_reaches (oneA p x l) (ih.ret (t.sound l))
      · exact fun _ => ⟨1, rfl⟩
      · intro x
        exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih.c (O :: O :: x))

omit total in
theorem split (w : Word) :
    (∃ k, w = put O k []) ∨ (∃ k u, w = put O k (I :: u)) := by
  induction w with
  | nil => exact .inl ⟨0, rfl⟩
  | cons i w ih =>
    rcases bit i with rfl | rfl
    · rcases ih with ⟨k, rfl⟩ | ⟨k, u, rfl⟩
      · exact .inl ⟨k+1, rfl⟩
      · exact .inr ⟨k+1, u, rfl⟩
    · exact .inr ⟨0, _, rfl⟩

theorem stateB (w l) : Settles p (B w l) := by
  match w with
  | [] => exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ ((left total l).c [I])
  | i :: w =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ ((left total l).c (I :: w))
    rcases split w with ⟨k, rfl⟩ | ⟨k, u, rfl⟩
    · exact Rank.reaches_of_reaches (glide_over p k [] l) ⟨0, rfl⟩
    · obtain ⟨_, t⟩ := total u
      exact Rank.reaches_of_reaches (chunk_step p k u l) ((left total _).ret (t.sound _))

theorem stateA (t : Tape 2) : Settles p (.running 0 t) :=
  (left total (t.head :: t.left)).a t.right

theorem stateD (t : Tape 2) : Settles p (.running 3 t) := by
  obtain ⟨l, i, r⟩ := t
  rcases bit i with rfl | rfl
  · have u : ∀ p : Kind, ∃ t, Reaches (table p) (.running 3 ⟨l, O, r⟩) (.running 0 t) := by
      intro p
      cases p with
      | f14 => exact ⟨Tape.atL l (O :: r), 1, by cases l <;> rfl⟩
      | t20 => exact ⟨Tape.atL l (I :: r), 1, by cases l <;> rfl⟩
      | t19 => exact ⟨Tape.atR (O :: l) r, 1, by cases r <;> rfl⟩
    obtain ⟨_, h⟩ := u p
    exact Rank.reaches_of_reaches h (stateA total _)
  · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ ((left total l).c (O :: r))

theorem settles (c) : Settles p c := by
  cases c with
  | halted => exact ⟨0, rfl⟩
  | running q t =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact stateA total t
    · exact stateB total (t.head :: t.right) t.left
    · exact (left total (t.head :: t.left)).c t.right
    · exact stateD total t

def decider : Fin 4 → Tape 2 → Bool := decideByStop (table p) (N p) (settles total)

theorem decided_of_total : MachineDecidedBy (table p) (decider total) :=
  machineDecidedBy_of_stop (sound p) (settles total)

def code : Kind → Nat
  | .f14 => 3854597343
  | .t20 => 3854597479
  | .t19 => 3854597411

omit total in
theorem code_eq (p) : (table p).code = code p := by cases p <;> decide +kernel

theorem code_decided : MachineDecidedBy (TM.ofCode 4 2 (code p)) (decider total) := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_of_total total

end Decidability.M4N2.Gliders.Scan
