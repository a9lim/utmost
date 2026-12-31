import Decidability.M4N2.Few.F5.Runs

/-!
# Separating the first growth from ordinary calls

A run which never uses the empty-word rule conserves the number of
cells when the unprocessed return and its counter are included.
After the empty-word rule we only need totality on the C payloads
generated from that rule by the three kinds of pending frames.
-/

namespace Decidability.M4N2.Few.F5

open Letter Result

def cells : Letters → Nat
  | [] => 0
  | X :: w => cells w + 1
  | Y :: w => cells w + 3

def size : Result Letters → Nat
  | .stop => 0
  | .b n x => cells x + 4*n + 2
  | .c n x => cells x + 4*n + 3
  | .d n x => cells x + 4*n + 1

theorem size_push (r) : size (push putY r) ≤ size r + 2 := by
  cases r <;> simp only [push, size, putY, cells] <;> omega

theorem size_inc (r) : size (inc r) ≤ size r + 4 := by
  cases r <;> simp only [inc, size] <;> omega

theorem size_pairs (n r) : size (pairs putY n r) ≤ size r + 4*n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [pairs]
    exact Nat.le_trans (size_push _) (Nat.le_trans
      (Nat.add_le_add_right (size_push _) _) (by omega))

/-- The extra frame `resume` occurs when the first growth happens in
the second subcall, whose caller increments the return count. -/
inductive Front : Result Letters → Prop where
  | seed : Front (.d 0 [])
  | pair : Front r → Front (push putY r)
  | resume : Front r → Front (push putY r.inc)
  | swap : Front (.b n x) → Front (push putY (pairs putY n (.b 0 (X :: x))))
  | call : Front (.c n x) → Run x s → Front (push putY (pairs putY n s.inc))

theorem Front.pending {r} (h : Front r) (n) :
    Front (push putY (pairs putY n r.inc)) := by
  induction n with
  | zero => exact h.resume
  | succ _ ih => exact ih.pair.pair

theorem Run.bound {w r} (h : Run w r) : size r ≤ cells w ∨ Front r := by
  induction h with
  | nil => exact .inr .seed
  | single | halt | cut => exact .inl (Nat.zero_le _)
  | xy =>
    left
    simp only [size, cells]
    omega
  | xx _ ih =>
    rcases ih with h | h
    · exact .inl (Nat.le_trans (size_push _) (Nat.add_le_add_right h _))
    · exact .inr h.pair
  | @swap w n x _ ih =>
    rcases ih with h | h
    · left
      apply Nat.le_trans (size_push _)
      apply Nat.le_trans (Nat.add_le_add_right (size_pairs _ _) _)
      simp only [size, cells] at *
      omega
    · exact .inr h.swap
  | @call w n x s _ g ih ig =>
    rcases ih with h | h
    · rcases ig with l | l
      · left
        apply Nat.le_trans (size_push _)
        apply Nat.le_trans (Nat.add_le_add_right (size_pairs _ _) _)
        have i := size_inc s
        simp only [size, cells] at *
        omega
      · exact .inr (l.pending n)
    · exact .inr (h.call g)

def FrontierTotal : Prop := ∀ n x, Front (.c n x) → ∃ s, Run x s

theorem total_iff : Total ↔ FrontierTotal := by
  refine ⟨fun h _ x _ => h x, ?_⟩
  intro front w
  generalize he : cells w = k
  induction k using Nat.strongRecOn generalizing w with
  | _ k ih =>
    match w with
    | [] => exact ⟨_, .nil⟩
    | [X] => exact ⟨_, .single⟩
    | X :: Y :: _ => exact ⟨_, .xy⟩
    | X :: X :: w =>
      simp only [cells] at he
      obtain ⟨_, h⟩ := ih (cells w) (by omega) w rfl
      exact ⟨_, h.xx⟩
    | Y :: w =>
      simp only [cells] at he
      obtain ⟨r, h⟩ := ih (cells w) (by omega) w rfl
      cases r with
      | stop => exact ⟨_, h.cut⟩
      | b => exact ⟨_, h.swap⟩
      | d => exact ⟨_, h.halt⟩
      | c n x =>
        have sub : ∃ s, Run x s := by
          rcases h.bound with b | f
          · simp only [size] at b
            exact ih (cells x) (by omega) x rfl
          · exact front n x f
        obtain ⟨_, g⟩ := sub
        exact ⟨_, h.call g⟩

end Decidability.M4N2.Few.F5
