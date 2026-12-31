import Decidability.M4N2.Heavy.H29.Clean

/-!
# At most seven consecutive restarts preserving the pair count

At the blank left frontier, A halts, B restarts on Lx, and D
restarts on Kx. A B return with three or more K digits after its
initial S blocks allows only two further restarts. Every D return
with at least three initial S blocks leads into that case.
-/

namespace Decidability.M4N2.Heavy.H29

open Phase

/-- Count the current restart. The run can leave the clean relation
at any point by settling or by decreasing the number of 11s. -/
def Budget : Nat → Phase → Word → Prop
  | 0, q, _ => q = a
  | _+1, a, _ => True
  | n+1, b, x => ∀ ⦃q y⦄, Clean (L x) q y → Budget n q y
  | n+1, d, x => ∀ ⦃q y⦄, Clean (K x) q y → Budget n q y

variable {q : Phase} {x w : Word} {n : Nat}

theorem Budget.more (p : Budget n q x) : Budget (n+1) q x := by
  induction n generalizing q x with
  | zero =>
    change q = a at p
    subst q
    trivial
  | succ n ih =>
    cases q with
    | a => trivial
    | b | d => intro r z g; exact ih (p g)

/-- After the two D returns an S block would have to pass a B
from the K just before the base case. -/
theorem fastB (k v) : Budget 3 b (ss (3*k+1) (K (K (K v)))) := by
  intro q x p
  rw [← ss_L] at p
  obtain ⟨rfl, rfl⟩ := p.forced (3*k+1)
  intro q x g
  obtain ⟨r, y, h, rfl, rfl⟩ := g.manyK (3*k+3)
  rw [turn_three, turn_mul]
  cases h
  intro q x f
  cases f with
  | k u =>
    obtain rfl := u.twoS (3*k+1)
    obtain ⟨_, j, _⟩ := u.manyS (3*k+3)
    obtain ⟨_, _, a, e, _⟩ := j.manyK 1
    cases a
    cases e

theorem fastD (m v) : Budget 4 d (ss (m+3) v) := by
  intro q x p
  cases p with
  | k g =>
    obtain rfl := g.twoS (m+1)
    obtain ⟨z, _, rfl⟩ := g.manyS (m+3)
    exact fastB 0 (ks m z)

theorem cleanB (p : Clean w b x) : Budget 6 b x := by
  intro q y g
  obtain ⟨rfl, k, j, v, rfl⟩ := p.shape.afterB g
  intro q z h
  obtain ⟨_, u, f, rfl, rfl⟩ := h.manyK (3*k+3)
  rw [turn_three, turn_mul]
  rcases f.left with rfl | rfl
  · exact fastD _ _
  · trivial

theorem cleanD_two (m v) : Budget 7 d (ss (m+2) v) := by
  intro q x p
  cases p with
  | k h =>
    obtain rfl := h.twoS m
    exact cleanB (.k h)

theorem cleanD_ks (m v) : Budget 7 d (ks (m+1) (L v)) := by
  intro q x p
  obtain ⟨r, u, f, e, rfl⟩ := p.manyK (m+2)
  cases q with
  | a => trivial
  | b => exact cleanB p
  | d =>
    cases m with
    | zero => rcases f.left with rfl | rfl <;> cases e
    | succ m => exact (fastD m u).more.more

theorem cleanD (p : Clean w d x) : Budget 7 d x := by
  have g := p.shape
  generalize he : d = r at g
  cases g with
  | even h j v =>
    rw [← he]
    match h with
    | 0 => exact cleanD_ks j v
    | 1 => cases he
    | n+2 => exact cleanD_two n _
  | odd h k j v =>
    rw [← he]
    match h with
    | 0 => cases he
    | 1 =>
      intro q y f
      cases f with
      | k u =>
        obtain ⟨rfl, _⟩ := u.forced 1
        exact cleanB (.k u)
    | n+2 => exact cleanD_two n _

theorem Clean.budget (p : Clean w q x) : Budget 7 q x := by
  cases q with
  | a => trivial
  | b => exact (cleanB p).more
  | d => exact cleanD p

end Decidability.M4N2.Heavy.H29
