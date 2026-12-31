import Decidability.M4N2.Narrow.N53.Tape

/-!
# Each individual scan of #53 finishes or settles

Both T and R increase length by exactly one on success. In the
only T rule that launches another T on an intermediate result,
that result is still shorter than the original input.
-/

namespace Decidability.M4N2.Narrow.N53

open Utmost

def Stops (s : Word → Word → Config 4 2) (w : Word) : Prop :=
  ∀ b, Settles (s w b)

def Total (o : Op) (s : Word → Word → Config 4 2) (w : Word) : Prop :=
  Stops s w ∨ ∃ x, Eval [o] w x ∧ x.length = w.length + 1

abbrev T := Total .t main
abbrev R := Total .r aux

variable {w x y : Word}

theorem evalT1 : Eval [.t] (I :: w) (O :: O :: w) :=
  .step (v := [O,O]) (s := []) rfl .nil .nil

theorem evalT000 (h : Eval [.r] w x) :
    Eval [.t] (O :: O :: O :: w) (I :: O :: O :: x) :=
  .step (v := []) (s := [.u]) rfl
    (.step (v := []) (s := [.k]) rfl
      (.step (v := [I,O,O]) (s := [.r]) rfl h .nil) .nil) .nil

theorem evalT001 (h : Eval [.r] (I :: w) x) (g : Eval [.t] x y) :
    Eval [.t] (O :: O :: I :: w) (I :: y) := by
  obtain ⟨_, a, b⟩ := (Eval.cons (s := [.t,.f]) (v := []) rfl).mp h
  cases b
  exact .step (v := []) (s := [.u]) rfl
    (.step (v := []) (s := [.k]) rfl
      (.step (v := [I]) (s := [.t,.f,.t]) rfl (a.append g) .nil) .nil) .nil

theorem evalR0 (h : Eval [.r] w x) : Eval [.r] (O :: w) (I :: x) :=
  .step (v := [I]) (s := [.r]) rfl h .nil

theorem evalR1 (h : Eval [.t] w x) (g : Eval [.f] x y) : Eval [.r] (I :: w) y :=
  .step (v := []) (s := [.t,.f]) rfl (h.append g) .nil

theorem evalF0 : Eval [.f] (O :: w) (O :: O :: w) :=
  .step (v := [O,O]) (s := []) rfl .nil .nil

theorem evalF1 (h : Eval [.t] w x) : Eval [.f] (I :: w) (I :: x) :=
  .step (v := [I]) (s := [.t]) rfl h .nil

theorem rTape (h : Eval [.r] w x) : Pass aux w x := by
  obtain ⟨y, p, a⟩ := h.actions
  change y = x at a
  exact a ▸ p

theorem t000 (h : R w) : T (O :: O :: O :: w) := by
  rcases h with a | ⟨x, e, f⟩
  · exact .inl fun b => Rank.reaches_of_reaches
      ((toAux _ b).trans (more _ _)) (a _)
  · exact .inr ⟨_, evalT000 e, by simp only [List.length_cons, f]⟩

theorem t001 (h : R (I :: w)) (ih : ∀ x : Word, x.length = w.length + 2 → T x) :
    T (O :: O :: I :: w) := by
  rcases h with a | ⟨x, e, f⟩
  · exact .inl fun b => Rank.reaches_of_reaches (toAux _ b) (a _)
  · rcases ih x f with a | ⟨y, g, d⟩
    · exact .inl fun b => Rank.reaches_of_reaches
        (((toAux _ b).trans (rTape e _)).trans (toMain _ _)) (a _)
    · exact .inr ⟨_, evalT001 e g, by simp only [List.length_cons, d, f]⟩

theorem r0 (h : R w) : R (O :: w) := by
  rcases h with a | ⟨x, e, f⟩
  · exact .inl fun b => Rank.reaches_of_reaches (more _ b) (a _)
  · exact .inr ⟨_, evalR0 e, by simp only [List.length_cons, f]⟩

theorem r1 (h : T w) (ih : ∀ x : Word, x.length = w.length → T x) : R (I :: w) := by
  rcases h with a | ⟨x, e, f⟩
  · exact .inl fun b => Rank.reaches_of_reaches ⟨1, rfl⟩ (a (O :: b))
  · match x with
    | [] => contradiction
    | i :: x =>
      have d : x.length = w.length := Nat.succ.inj f
      rcases bit i with rfl | rfl
      · exact .inr ⟨_, evalR1 e evalF0, by simp only [List.length_cons, d]⟩
      · rcases ih x d with a | ⟨y, b, c⟩
        · exact .inl fun r => Rank.reaches_of_reaches
            ((show Reaches machine (aux (I :: w) r) (main w (O :: r)) from ⟨1, rfl⟩).trans
              ((e.tape _).trans (launch _ _))) (a _)
        · exact .inr ⟨_, evalR1 e (evalF1 b), by simp only [List.length_cons, c, d]⟩

theorem scans (w : Word) : T w ∧ R w := by
  constructor
  · match w with
    | [] => exact .inl fun _ => ⟨2, rfl⟩
    | i :: v =>
      rcases bit i with rfl | rfl
      · match v with
        | [] => exact .inl fun _ => ⟨2, rfl⟩
        | j :: v =>
          rcases bit j with rfl | rfl
          · match v with
            | [] => exact .inl fun _ => ⟨2, rfl⟩
            | b :: v =>
              rcases bit b with rfl | rfl
              · exact t000 (scans v).2
              · exact t001 (scans (I :: v)).2 (fun x _ => (scans x).1)
          · exact .inl fun _ => ⟨3, rfl⟩
      · exact .inr ⟨_, evalT1, rfl⟩
  · match w with
    | [] => exact .inl fun _ => ⟨0, rfl⟩
    | i :: v =>
      rcases bit i with rfl | rfl
      · exact r0 (scans v).2
      · exact r1 (scans v).1 (fun x _ => (scans x).1)
termination_by w.length
decreasing_by all_goals simp only [List.length_cons]; omega

end Decidability.M4N2.Narrow.N53
