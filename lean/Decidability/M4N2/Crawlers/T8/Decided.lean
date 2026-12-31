import Utmost.Cell
import Decidability.M4N2.Crawlers.T8.Total

/-!
# Deciding T8 from every state and finite tape

At a return, one right cell pays for the next move and any P
scan it triggers. Empty right words lead to the D drift. Before
the first return, a case split on two right bits handles C with
a single 1 on the left. The remaining induction is on the left word.
-/

namespace Decidability.M4N2.Crawlers.T8

open Utmost Mode Tag

theorem right (r q x) : Settles (finish q x r) := by
  induction r generalizing q x with
  | nil =>
    have h (x) : Settles (finish d x []) := ⟨0, rfl⟩
    have g (x) : Settles (finish c x []) := Rank.reaches_of_reaches (c0 x []) (h x)
    cases q with
    | b => exact Rank.reaches_of_reaches (b0 x []) (g x)
    | c => exact g x
    | d => exact h x
  | cons i r ih =>
    rcases bit i with rfl | rfl
    · cases q with
      | b => exact Rank.reaches_of_reaches (b0 x r) (ih _ _)
      | c => exact Rank.reaches_of_reaches (c0 x r) (ih _ _)
      | d => exact Rank.reaches_of_reaches (d0 x r) (ih _ _)
    cases q with
    | b => exact Rank.reaches_of_reaches (b1 x r) (ih _ _)
    | c => exact Rank.reaches_of_reaches (c1 x r) (ih _ _)
    | d =>
      apply Rank.reaches_of_reaches (d1 x r)
      rcases ready p x with e | ⟨_, g, _⟩
      · exact e _
      exact Rank.reaches_of_reaches (g.resume r) (ih _ _)

theorem atF (w r) : Settles (start f w r) := by
  rcases ready f w with e | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
  · exact e _
  · exact Rank.reaches_of_reaches (h r) (right _ _ _)
  · exact Rank.reaches_of_reaches (h r) (right _ _ _)
  exact Rank.reaches_of_reaches (h r) (right _ _ _)

theorem atJ (w r) : Settles (start j w r) := by
  rcases ready j w with e | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
  · exact e _
  · exact Rank.reaches_of_reaches (h r) (right _ _ _)
  · exact Rank.reaches_of_reaches (h r) (right _ _ _)
  exact Rank.reaches_of_reaches (h r) (right _ _ _)

theorem atV (w : Word) (r) : Settles (raw w (V r)) := by
  cases w with
  | nil => exact Rank.reaches_of_reaches ⟨4, by cases r <;> rfl⟩ (right r b [])
  | cons i w =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨4, by cases r <;> rfl⟩ (right r b w)
    exact atF w _

def leftD (x r : Word) : Config 4 2 := .running 3 (Tape.atL x r)

theorem atBare (x)
    (h : ∀ r, Settles (leftD x (T (Z r)))) (g : ∀ r, Settles (bare (U x) r)) (r) :
    Settles (bare x r) := by
  have zero (r) : Settles (bare x (O :: O :: r)) :=
    Rank.reaches_of_reaches ⟨4, by cases x <;> rfl⟩ (h r)
  have one (r) : Settles (bare x (I :: O :: r)) :=
    Rank.reaches_of_reaches ⟨2, by cases r <;> rfl⟩ (g r)
  match r with
  | [] => exact Rank.reaches_of_reaches ⟨4, by cases x <;> rfl⟩ (h [])
  | [i] =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨4, by cases x <;> rfl⟩ (h [])
    exact Rank.reaches_of_reaches ⟨2, rfl⟩ (g [])
  | i :: k :: r =>
    rcases bit i with rfl | rfl <;> rcases bit k with rfl | rfl
    · exact zero r
    · exact Rank.reaches_of_reaches ⟨4, by cases x <;> rfl⟩ (atJ x (Z r))
    · exact one r
    exact Rank.reaches_of_reaches ⟨4, by cases x <;> rfl⟩ (atV x r)

theorem bareU (x r) : Settles (bare (U x) r) :=
  atBare _ (fun s => Rank.reaches_of_reaches
    ⟨2, by cases x <;> rfl⟩ (atV x (I :: O :: s))) (fun s => right s c x) r

theorem left (w : Word) : (∀ r, Settles (raw w r)) ∧ (∀ r, Settles (leftD w r)) := by
  match w with
  | [] =>
    have h (r) : Settles (leftD [] r) := ⟨2, rfl⟩
    exact ⟨fun r => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩
      (atBare [] (fun _ => h _) (bareU _) r), h⟩
  | i :: w =>
    constructor
    · intro r
      rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩
          (atBare w (fun _ => (left w).2 _) (bareU _) r)
      exact atF w r
    intro r
    rcases bit i with rfl | rfl
    · match w with
      | [] => exact ⟨2, rfl⟩
      | k :: w =>
        rcases bit k with rfl | rfl
        · exact ⟨2, rfl⟩
        exact Rank.reaches_of_reaches ⟨2, by cases w <;> rfl⟩ ((left w).1 (I :: O :: r))
    exact Rank.reaches_of_reaches ⟨1, by cases w <;> rfl⟩ ((left w).1 (O :: r))
termination_by w.length

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · rcases bit i with rfl | rfl
      · exact ⟨1, rfl⟩
      exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ ((left l).1 (I :: r))
    · exact (left (i :: l)).1 r
    · cases r with
      | nil =>
        rcases bit i with rfl | rfl
        · exact Rank.reaches_of_reaches ⟨1, rfl⟩ ((left (O :: I :: l)).2 [])
        exact Rank.reaches_of_reaches ⟨1, rfl⟩ ((left (O :: O :: l)).1 [])
      | cons a r =>
        rcases bit i with rfl | rfl
        · exact Rank.reaches_of_reaches ⟨1, rfl⟩ ((left (a :: I :: l)).2 r)
        exact Rank.reaches_of_reaches ⟨1, rfl⟩ ((left (a :: O :: l)).1 r)
    exact (left (i :: l)).2 r

def decider : Fin 4 → Tape 2 → Bool := decideByStop machine perpetual settles

theorem code_eq : machine.code = 263756158 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 263756158) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop perpetual_sound settles

end Decidability.M4N2.Crawlers.T8
