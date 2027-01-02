import Decidability.M4N2.Gliders.Scan.T19Tests

/-!
The identities used for reversible right-to-left scoring. The two
operators A and B act on functions of the initial state by reading 1
and 0. The operators C and D undo those actions. The functions f and
g are the costs of one common period of 1s and of 0s respectively.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Reversible

open Utmost

/-- If the argument is 11v, this relation gives the second recursive
argument returned by the first call on v. The displayed applications
avoid the direct stop at 111001. -/
def Second (w y : Word) : Prop := ∃ v, w = chunk 0 v ∧ Run v (.a y)

theorem p (m r : Nat) (t : Word) :
    Second (core 0 m (put I (2*r) (O :: t))) (core m r t) :=
  ⟨_, rfl, back_core m (r := r) (v := t) (pairs_d (.zero t) r)⟩

theorem q (m r : Nat) (t : Word) :
    Second (chunk 0 (chunk (2*m+1) (chunk 1 (put I (2*r) (O :: t)))))
      (core m 0 (odd r t)) := by
  have h : Run (chunk 1 (put I (2*r) (O :: t))) (.a (box 0 r t)) :=
    init (r := r) (v := t) (pairs_d (.zero _) r) 0
  have e := again (2*m+1) h (step_even 0 r t)
  rw [show put I (2*m+1) (box 0 0 (odd r t)) = core m 0 (odd r t) by
    rw [core, box, box, ← put_add]] at e
  exact ⟨_, rfl, e⟩

theorem bare (m r : Nat) :
    Second (core 0 m (put I (2*r) [])) (core m r []) :=
  ⟨_, rfl, back_core m (r := r) (v := []) (pairs_d .blank r)⟩

theorem chainTwo (n : Nat) :
    Second (core 0 0 (put I (2*(n+1)) [])) (core 0 (n+1) []) ∧
    Second (core 0 (n+1) []) (core (n+1) 0 []) :=
  ⟨bare 0 (n+1), bare (n+1) 0⟩

theorem equalRates {V : Type} (A B C D : V → V) (f g : V)
    (ac : ∀ x, A (C x) = x) (ca : ∀ x, C (A x) = x)
    (db : ∀ x, D (B x) = x)
    (af : A f = f) (bg : B g = g)
    (first : B f = A g)
    (p0 : B (A g) = A (B (B f)))
    (p1 : B (C g) = A f)
    (q1 : B (C (B (A (A g)))) = A (D (A (B (B f)))))
    (q2 : B (C (C (C (B (A (A g)))))) = A (D (D (D (A (B (B f))))))) :
    f = g := by
  have ab : A (B (B f)) = B (B f) := by rw [← p0, ← first]
  have z : C g = D f := by rw [← af, ← p1, db]
  rw [ab, db, first] at q1
  rw [ab, db, db, ← z, ac] at q2
  have r := congrArg (fun x => A (A (D x))) q2
  have dg : D g = g := by simpa only [db] using congrArg D bg.symm
  rw [db, dg, ac, ac] at r
  rw [r] at q1
  have fixed : A g = g := by
    have e : B (A (A g)) = A (A g) := q1
    rw [e, ca] at r
    have t := congrArg C r
    rw [ca, ca] at t
    exact t.symm
  rw [fixed] at first
  rw [← db f, first, dg]

end Decidability.M4N2.Gliders.Scan.T19.Reversible
