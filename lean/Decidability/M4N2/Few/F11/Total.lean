import Decidability.M4N2.Few.F11.Digits

/-!
# From the two-letter recursion to arbitrary words

Until a scan extends the tape its return has the same length
as the input including the initial 11. Every longer return is
already in the two-letter language, with an extra 1 in B.
-/

namespace Decidability.M4N2.Few.F11

open Out

def size : Out Word → Nat
  | stop => 0
  | b w | c w => w.length

def Bound (n : Nat) (u : Out Word) : Prop :=
  size u ≤ n + 2 ∨ ∃ r, u = lift r

theorem Bound.cross {n u} (h : Bound n u) : Bound (n + 1) (zero u) := by
  rcases h with h | ⟨r, rfl⟩
  · left
    cases u <;> simp only [zero, size, List.length_cons] at * <;> omega
  · exact .inr ⟨Z r, (lift_Z _).symm⟩

theorem Bound.long {n x} (h : Bound n (c x)) : Bound (n + 3) (c (O :: I :: I :: x)) := by
  rcases h with h | ⟨r, e⟩
  · left
    simp only [size, List.length_cons] at *
    omega
  · cases r with
    | c v => cases e; exact .inr ⟨c (Y :: v), rfl⟩
    | stop | b => contradiction

theorem total_of_digits (ht : DigitTotal) : Total := by
  have aux (w : Word) : ∃ u, Scan w u ∧ Bound w.length u := by
    generalize he : w.length = n
    induction n using Nat.strongRecOn generalizing w with
    | _ n prev =>
      match w with
      | [] => exact ⟨stop, .nil, .inr ⟨stop, rfl⟩⟩
      | i :: w =>
        simp only [List.length_cons] at he
        subst n
        rcases bit i with rfl | rfl
        · obtain ⟨_, p, h⟩ := prev _ (Nat.lt_succ_self _) w rfl
          exact ⟨_, .z p, h.cross⟩
        match w with
        | [] => exact ⟨_, .one, .inr ⟨c [Y,X], rfl⟩⟩
        | i :: w =>
          rcases bit i with rfl | rfl
          · match w with
            | [] => exact ⟨_, .ten, .inr ⟨c [Y,X], rfl⟩⟩
            | j :: w =>
              rcases bit j with rfl | rfl
              · exact ⟨_, .read, .inl (by simp [size])⟩
              · obtain ⟨_, p, h⟩ := prev _ (Nat.lt_succ_self _) (I :: O :: w) rfl
                exact ⟨_, .skip p, h.cross⟩
          match w with
          | [] => exact ⟨_, .two, .inr ⟨stop, rfl⟩⟩
          | j :: w =>
            rcases bit j with rfl | rfl
            · exact ⟨_, .halt, .inr ⟨stop, rfl⟩⟩
            obtain ⟨u, p, h⟩ := prev w.length (by simp; omega) w rfl
            cases u with
            | stop => exact ⟨_, .end3 p, .inr ⟨stop, rfl⟩⟩
            | c => exact ⟨_, .retC p, h.long⟩
            | b x =>
              rcases h with h | ⟨r, e⟩
              · change x.length ≤ w.length + 2 at h
                obtain ⟨_, g, k⟩ := prev x.length (by simp; omega) x rfl
                refine ⟨_, .retB p g, ?_⟩
                rcases k.cross with k | k
                · left
                  simp only [List.length_cons]
                  omega
                · exact .inr k
              · cases r with
                | stop | c => contradiction
                | b v =>
                  cases e
                  obtain ⟨r, g⟩ := ht v
                  exact ⟨_, .retB p g.sound, .inr ⟨Z r, (lift_Z _).symm⟩⟩
  intro w
  obtain ⟨u, p, _⟩ := aux w
  exact ⟨u, p⟩

end Decidability.M4N2.Few.F11
