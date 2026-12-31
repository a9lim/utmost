import Decidability.M4N2.Heavy.H63.Pass

/-!
# Left scans of #63

Start in A. At the first cell of the unexamined right half,
D returns with left word 0x and C with 10x. The size of that
whole word equals the size of the input. Reading 10w can only
return in D, and the payload x then satisfies `Pass w x`.
-/

namespace Decidability.M4N2.Heavy.H63

inductive Out where
  | stop
  | c (x : Word)
  | d (x : Word)

open Out

def flip : Out → Out
  | stop => stop
  | c x => d (K x)
  | d x => c x

inductive Scan : Word → Out → Prop where
  | nil : Scan [] stop
  | one : Scan [I] stop
  | pair : Scan [I,O] stop
  | ii : Scan (I :: I :: w) stop
  | z : Scan w u → Scan (L w) (flip u)
  | ioi : Scan (K (I :: w)) (d (L (L w)))
  | cut : Scan w stop → Scan (K (L w)) stop
  | kc : Scan w (c x) → Scan (K (L w)) (d (J x))
  | endD : Scan w (d x) → Scan (K x) stop → Scan (K (L w)) stop
  | kd : Scan w (d x) → Scan (K x) (d y) → Scan (K (L w)) (d (K y))

variable {w x : Word} {u : Out}

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

def Size (w : Word) : Out → Prop
  | stop => True
  | c x => x.length + 2 = w.length
  | d x => x.length + 1 = w.length

theorem Scan.size (p : Scan w u) : Size w u := by
  induction p with
  | nil | one | pair | ii | cut | endD => trivial
  | ioi => rfl
  | @z _ u _ g =>
    cases u <;> simp only [Size, flip, L, K, List.length_cons] at * <;> first | trivial | omega
  | kc _ g | kd _ _ g h =>
    simp only [Size, J, L, K, List.length_cons] at *
    omega

/-- The extra K in the second call still leaves two fewer cells. -/
theorem scans (w : Word) : ∃ u, Scan w u := by
  generalize he : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    have ih := fun z (h : List.length z < w.length) => prev _ (he ▸ h) z rfl
    match w with
    | [] => exact ⟨_, .nil⟩
    | i :: w =>
      rcases bit i with rfl | rfl
      · obtain ⟨_, p⟩ := ih w (Nat.lt_succ_self _)
        exact ⟨_, .z p⟩
      match w with
      | [] => exact ⟨_, .one⟩
      | i :: w =>
        rcases bit i with rfl | rfl
        · match w with
          | [] => exact ⟨_, .pair⟩
          | i :: w =>
            rcases bit i with rfl | rfl
            · obtain ⟨u, g⟩ := ih w (by simp only [List.length_cons]; omega)
              cases u with
              | stop => exact ⟨_, .cut g⟩
              | c => exact ⟨_, .kc g⟩
              | d x =>
                have hx : x.length + 1 = w.length := g.size
                obtain ⟨u, p⟩ := ih (K x) (by simp only [K, List.length_cons]; omega)
                cases u with
                | stop => exact ⟨_, .endD g p⟩
                | c => cases p
                | d => exact ⟨_, .kd g p⟩
            · exact ⟨_, .ioi⟩
        · exact ⟨_, .ii⟩

def Form (w x : Word) (r : Nat) : Prop :=
  ∃ n v y, w = zeros (2*n+r) (K v) ∧ x = ks n y ∧ Pass v y

def Result (w : Word) : Out → Prop
  | stop => True
  | d x => Form w x 0
  | c x => Form w x 1

theorem Result.k (h : Pass w x) : Result (K w) (d x) :=
  ⟨0, w, x, rfl, rfl, h⟩

theorem Result.z (g : Result w u) : Result (L w) (flip u) := by
  cases u with
  | stop => trivial
  | d =>
    obtain ⟨n, v, y, rfl, rfl, p⟩ := g
    exact ⟨n, v, y, rfl, rfl, p⟩
  | c =>
    obtain ⟨n, v, y, rfl, rfl, p⟩ := g
    refine ⟨n+1, v, y, ?_, rfl, p⟩
    rw [Nat.mul_succ]
    rfl

theorem Form.pass (g : Form (K w) x 0) : Pass w x := by
  obtain ⟨n, v, y, e, rfl, p⟩ := g
  cases n with
  | zero =>
    change K w = K v at e
    cases e
    exact p
  | succ n =>
    rw [Nat.mul_succ, Nat.add_zero, zeros] at e
    cases e

theorem Scan.result (p : Scan w u) : Result w u := by
  induction p with
  | nil | one | pair | ii | cut | endD => trivial
  | z _ g => exact g.z
  | ioi => exact Result.k .first
  | kc _ g =>
    obtain ⟨n, v, y, rfl, rfl, h⟩ := g
    exact Result.k (.even n h)
  | kd _ s g h =>
    obtain ⟨n, v, y, rfl, rfl, f⟩ := g
    apply Result.k
    cases n with
    | zero => exact .pair f (Form.pass h)
    | succ n =>
      rw [ks] at s
      cases s
      rw [Nat.mul_succ]
      exact .odd n f

theorem Scan.pass (p : Scan (K w) (d x)) : Pass w x := Form.pass p.result

end Decidability.M4N2.Heavy.H63
