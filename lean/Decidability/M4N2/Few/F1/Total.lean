import Decidability.M4N2.Few.F1.Small

/-!
# Termination of the left scans of #1

Induct on mass and then leading ones. In the 101 case the first
component drops unless the rest is pure, handled in Small. The
111 case uses e twice. A tied return adds at most one leading 1,
so the second call, even with its extra 1, has a smaller argument.
-/

namespace Decidability.M4N2.Few.F1

open Phase

variable {w x y : Word} {n : Nat}

theorem Bound.le (p : Bound w y) : mass y ≤ mass w := by
  rcases p with h | ⟨h, _⟩
  · exact Nat.le_of_lt h
  · exact Nat.le_of_eq h

theorem Bound.leading (p : Bound w y) (h : mass y = mass w) :
    lead y ≤ limit (mass w) (lead w) := by
  rcases p with lt | ⟨_, a⟩
  · exact absurd h (Nat.ne_of_lt lt)
  · exact a

theorem limit_le (n k) : limit n k ≤ k + 1 := by
  unfold limit
  split <;> (try split) <;> (try split) <;> omega

theorem limit_three {n j k l} (hx : k ≤ limit n j) (hy : l ≤ limit n (k+1)) :
    l+1 ≤ limit n (j+1+1+1) := by
  unfold limit at *
  by_cases hn : n = 1
  · simp only [hn, ↓reduceIte] at *
    split at hx <;> (try split at hx) <;> split at hy <;> (try split at hy) <;>
      split <;> (try split) <;> omega
  · simp only [if_neg hn] at *
    omega

theorem Bound.three (p : Bound w x) (q : Bound (I :: x) y) :
    Bound (I :: I :: I :: w) (I :: y) := by
  have a : mass y ≤ mass x := q.le
  have b := p.le
  rcases Nat.lt_or_eq_of_le (Nat.le_trans a b) with h | h
  · exact Or.inl h
  · have eq : mass x = mass w := by omega
    have lx := p.leading eq
    have ly : lead y ≤ limit (mass x) (lead x+1) := q.leading (show mass y = mass x by omega)
    rw [eq] at ly
    exact Or.inr ⟨h, limit_three lx ly⟩

def Prior (w : Word) : Prop :=
  ∀ x, mass x < mass w ∨ (mass x = mass w ∧ lead x < lead w) → Total x

theorem total_three (h : Prior (I :: I :: I :: w)) : Total (I :: I :: I :: w) := by
  obtain ⟨u, p, a⟩ := h w (Or.inr ⟨rfl, show lead w < lead w + 1 + 1 + 1 by omega⟩)
  cases u with
  | none => exact ⟨none, three p, trivial⟩
  | some x =>
    change Bound w x at a
    have hx : Total (I :: x) := by
      apply h
      rcases a with t | ⟨t, k⟩
      · exact Or.inl t
      · have lx := Nat.le_trans k (limit_le _ _)
        exact Or.inr ⟨t, show lead x + 1 < lead w + 1 + 1 + 1 by omega⟩
    obtain ⟨v, q, b⟩ := hx
    refine ⟨_, .short (.next p) q, ?_⟩
    cases v with
    | none => trivial
    | some => exact a.three b

def Fits (w : Word) : Result → Prop
  | none => True
  | some x => mass x ≤ mass w

theorem totalA (h : ∀ t, mass t ≤ mass w → Total t) :
    ∃ r, Scan a (some w) r ∧ Fits w r := by
  match w with
  | [] => exact ⟨_, .nil, Nat.le_refl _⟩
  | i :: w =>
    rcases bit i with rfl | rfl
    · exact ⟨_, .zero, Nat.le_refl _⟩
    obtain ⟨u, p, b⟩ := h w (Nat.le_refl _)
    refine ⟨_, .next p, ?_⟩
    cases u with
    | none => trivial
    | some y =>
      change Bound w y at b
      exact b.le

theorem total_long (h : Prior (I :: O :: I :: w)) : Total (I :: O :: I :: w) := by
  by_cases z : zeros w = 0
  · rw [zeros_eq z]
    exact long_pure _
  have lt : mass w < mass (I :: O :: I :: w) := by
    change max 1 (zeros w) < max 1 (zeros w + 1)
    omega
  have sub : ∀ x, mass x ≤ mass w → Total x :=
    fun x t => h x (Or.inl (Nat.lt_of_le_of_lt t lt))
  obtain ⟨u, p, b⟩ := totalA sub
  cases u with
  | none => exact ⟨none, .long p .skip .skip, trivial⟩
  | some x =>
    change mass x ≤ mass w at b
    obtain ⟨v, q, c⟩ := totalA (w := x) (fun t l => sub t (Nat.le_trans l b))
    cases v with
    | none => exact ⟨none, .long p q .skip, trivial⟩
    | some y =>
      change mass y ≤ mass x at c
      have l := Nat.le_trans c b
      obtain ⟨r, s, d⟩ := sub y l
      refine ⟨_, .long p q s, ?_⟩
      cases r with
      | none => trivial
      | some t =>
        change Bound y t at d
        exact Or.inl (Nat.lt_of_le_of_lt (Nat.le_trans d.le l) lt)


theorem step (h : Prior w) : Total w := by
  match w with
  | [] => exact ⟨_, .nil, Or.inr ⟨rfl, Nat.zero_le _⟩⟩
  | i :: w =>
    rcases bit i with rfl | rfl
    · exact ⟨_, .zero, Or.inr ⟨rfl, Nat.zero_le _⟩⟩
    match w with
    | [] => exact ⟨_, .one, trivial⟩
    | i :: w =>
      rcases bit i with rfl | rfl
      · match w with
        | [] => exact ⟨_, .iz, trivial⟩
        | i :: w =>
          rcases bit i with rfl | rfl
          · exact ⟨_, .izz, trivial⟩
          · exact total_long h
      · match w with
        | [] => exact ⟨_, .short .nil .zero, Or.inr ⟨rfl, by decide⟩⟩
        | i :: w =>
          rcases bit i with rfl | rfl
          · exact ⟨_, .short .zero .zero, Or.inr ⟨rfl, by
              change 1 ≤ limit (mass (I :: I :: O :: w)) 2
              unfold limit
              split <;> decide⟩⟩
          · exact total_three h

theorem total (w) : Total w := by
  generalize he : mass w = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    generalize hl : lead w = k
    induction k using Nat.strongRecOn generalizing w with
    | _ k ih =>
      apply step
      intro x lt
      rcases lt with a | ⟨a, b⟩
      · exact prev _ (he ▸ a) x rfl
      · exact ih _ (hl ▸ b) x (a.trans he) rfl

theorem scans (w) : ∃ r, Scan a (some w) r := by
  obtain ⟨r, p, _⟩ := totalA (w := w) (fun u _ => total u)
  exact ⟨_, p⟩

end Decidability.M4N2.Few.F1
