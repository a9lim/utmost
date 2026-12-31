import Decidability.M4N2.Gliders.T11T12.Tape

/-!
# Realizing the return transducer on the tape

A pass starts at a B return with right word 010x. Its second
mode has a C return with right word 0010x. The results a and b
request G on 10x and x respectively. Specializing to empty x
turns either request into another visit to the frontier.
-/

namespace Decidability.M4N2.Gliders.T11T12

open Utmost Letter Tag

variable {d : Bool} {l x : Word} {w : Stack} {k k' : Config 4 2} {r : Result Stack}

def Realizes (d : Bool) (x l : Word) (k : Config 4 2) : Result Stack → Prop
  | .done => ∃ t y, Reaches (machine d) k (out t (X y) l)
  | .a v => Reaches (machine d) k (G (H x) (attach v l))
  | .b v => Reaches (machine d) k (G x (attach (V v) l))

theorem Realizes.before (h : Realizes d x l k r) (g : Reaches (machine d) k' k) :
    Realizes d x l k' r := by
  cases r with
  | done =>
    obtain ⟨_, _, e⟩ := h
    exact ⟨_, _, g.trans e⟩
  | a | b => exact g.trans h

theorem Realizes.turn (h : Realizes d (I :: X x) l k r) :
    Realizes d x l k (r.turn V) := by
  cases r with
  | done => exact h
  | a v =>
    exact (show Reaches (machine d) k (G _ _) from h).trans
      ((g101 d _ _).trans (j0 d _ _))
  | b => exact h

theorem Realizes.push (h : Realizes d (Y (X x)) l k r) :
    Realizes d x l k (r.push (u :: ·) Q) := by
  cases r with
  | done => exact h
  | a v =>
    exact (show Reaches (machine d) k (G _ _) from h).trans (g100 d _ _)
  | b v =>
    exact (show Reaches (machine d) k (G _ _) from h).trans
      ((g0 d _ _).trans ((bV d _ _).trans ((yy d _ _).trans (j0 d _ _))))

theorem pass_spec (d w) :
    (∀ x l, Realizes d x l (out b (X x) (attach w l)) (pass w).1) ∧
    (∀ x l, Realizes d x l (out c (Y (X x)) (attach w l)) (pass w).2) := by
  induction w with
  | nil =>
    exact ⟨fun _ _ => ⟨_, _, .refl _ _⟩, fun _ _ => ⟨_, _, .refl _ _⟩⟩
  | cons i w ih =>
    cases i with
    | s =>
      exact ⟨fun x l => (ih.2 x l).before (bS d _ _),
        fun x l => (ih.1 (I :: X x) l).turn.before (cS d _ _)⟩
    | u =>
      refine ⟨fun x l => (ih.1 (Y (X x)) l).push.before (bU d _ _), ?_⟩
      intro x l
      exact (cU d (I :: X x) (attach w l)).trans (j0 d _ _)

def next : Result Stack → Option Stack
  | .done => none
  | .a v => some (u :: v)
  | .b v => some (V v)

theorem pass_exit (d w l) (h : next (pass w).1 = none) :
    ∃ t y, Reaches (machine d) (wall w l) (out t (X y) l) := by
  have a := (pass_spec d w).1 [] l
  cases e : (pass w).1 <;> rw [e] at h a
  · exact a
  all_goals contradiction

theorem pass_more (d w l v) (h : next (pass w).1 = some v) :
    ∃ n, 0 < n ∧ run (machine d) n (wall w l) = wall v l := by
  have a := (pass_spec d w).1 [] l
  cases e : (pass w).1 <;> rw [e] at h a
  · contradiction
  · cases h
    obtain ⟨n, hn⟩ := a
    refine ⟨n+6, by omega, ?_⟩
    rw [run_add, show wall w l = out b (X []) (attach w l) from rfl, hn]
    rfl
  · cases h
    obtain ⟨n, hn⟩ := a
    refine ⟨n+3, by omega, ?_⟩
    rw [run_add, show wall w l = out b (X []) (attach w l) from rfl, hn]
    rfl

end Decidability.M4N2.Gliders.T11T12
