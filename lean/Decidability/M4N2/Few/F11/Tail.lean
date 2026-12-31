import Decidability.M4N2.Few.F11.Digits

/-!
# #11 when the first scan reaches the end

S on (X?X)* followed by the empty word or by Y Xⁿ is total.
Here ? denotes either letter. We prove closure for the possible
returns, including the two families of B returns that can start
another successful scan.
-/

namespace Decidability.M4N2.Few.F11

open Out

def xs : Nat → Digits → Digits
  | 0, w => w
  | k+1, w => X :: xs k w

def ys : Nat → Digits → Digits
  | 0, w => w
  | k+1, w => Y :: ys k w

theorem V_xs (n w) : V (xs n w) = xs n (V w) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (X :: ·) ih

theorem S.triple {w v} (p : S w (c v)) :
    S (X :: X :: X :: w) (c (Y :: Y :: v)) :=
  .retC (.cross p) rfl

theorem S.turn {w v} (p : S w (c v)) :
    S (X :: Y :: X :: w) (b (X :: V v)) :=
  .retB (.cross p) rfl .front

theorem S.fail {w v} (p : S w (b v)) (h : S v stop) (i) :
    S (X :: i :: X :: w) stop :=
  .end3 (.again p h)

theorem S.cut {w} (p : S w stop) (i) : S (X :: i :: X :: w) stop :=
  .end3 (.done p)

inductive Stable : Result → Prop where
  | stop : Stable stop
  | dead : S v stop → Stable (b v)
  | live : S v (c (Y :: x)) → S (X :: V x) stop → Stable (b v)
  | seed : Stable (c (xs n [Y,X]))
  | shift : Stable (c (Y :: Y :: xs n [Y,X]))
  | done : Stable (c (Y :: j :: Y :: v))

theorem live_tail (k : Nat) :
    S (xs (3 * k) [Y,X,X,X]) (c (ys (2 * k) [X,X,X,X,Y,X])) := by
  induction k with
  | zero => exact .front
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact ih.triple

theorem cuts (k : Nat) {n w} (h : S (xs n w) stop) : S (xs (3*k+n) w) stop := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [show 3*(k+1)+n = 3*k+n+3 by omega]
    exact ih.cut _

theorem after_seed (n : Nat) : Stable (b (xs (n+1) [Y,X,X,X])) := by
  obtain ⟨k, e⟩ : ∃ k, n+1 = 3*k ∨ n+1 = 3*k+1 ∨ n+1 = 3*k+2 :=
    ⟨(n+1)/3, by omega⟩
  rcases e with e | e | e <;> rw [e]
  · cases k with
    | zero => exfalso; omega
    | succ k =>
      have g := live_tail (k+1)
      rw [Nat.mul_succ 2 k] at g
      refine .live (x := Y :: ys (2*k) [X,X,X,X,Y,X]) g ?_
      cases k with
      | zero => exact (S.block.cut _).cut _
      | succ k =>
        rw [Nat.mul_succ]
        exact S.block.cut _
  · exact .dead (cuts k (S.pair.cut _))
  · exact .dead (cuts k .block)

theorem short_tail (k : Nat) : S (xs (3*k) [Y,X]) (c (ys (2*k) [X,X,Y,X])) := by
  induction k with
  | zero => exact .front
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact ih.triple

theorem fixed : S [X,Y,X,X,Y,X,X,Y,X] stop :=
  (S.empty.turn.fail (S.pair.cut _) _).cut _

theorem second (n : Nat) : Stable (b (X :: Y :: X :: X :: Y :: xs n [Y,X])) := by
  match n with
  | 0 => exact .dead (S.block.cut _)
  | 1 =>
    have g : S [X,Y,X,Y,X] (b [X,X,X,Y,X,X,X]) := S.front.turn
    exact .live (x := [X,Y,Y,X,X,X,X,Y,X])
      (.retC (.again g (live_tail 1)) rfl) .block
  | n+2 =>
    apply Stable.dead
    obtain ⟨k, e⟩ : ∃ k, n+1 = 3*k ∨ n+1 = 3*k+1 ∨ n+1 = 3*k+2 :=
      ⟨(n+1)/3, by omega⟩
    change S (X :: Y :: X :: X :: Y :: X :: xs (n+1) [Y,X]) stop
    rcases e with e | e | e
    · rw [e]
      match k with
      | 0 => exfalso; omega
      | 1 => exact (short_tail 1).turn.fail fixed _
      | k+2 =>
        have g := (short_tail (k+2)).turn
        rw [show 2*(k+2) = 2*k+4 by omega] at g
        exact g.fail (S.block.cut _) _
    · rw [e]
      cases k with
      | zero => exact (S.empty.turn.fail (S.pair.cut _) _).cut _
      | succ k =>
        rw [show 3*(k+1)+1 = 3*k+4 by omega]
        have g := cuts k (n := 4) (w := [Y,X]) (S.empty.turn.fail (S.pair.cut _) _)
        exact (g.cut _).cut _
    · rw [e]
      have g := cuts k (n := 2) (w := [Y,X]) S.block
      exact (g.cut _).cut _

theorem Stable.extend {w r} (h : Stable r) (g : S w r) (i : Bool) :
    ∃ t, S (X :: i :: X :: w) t ∧ Stable t := by
  cases h with
  | stop => exact ⟨_, g.cut _, .stop⟩
  | dead f => exact ⟨_, g.fail f _, .stop⟩
  | live p d =>
    cases i
    · exact ⟨_, .retC (.again g p) rfl, .done⟩
    · exact ⟨_, .retB (.again g p) rfl .front, .dead d⟩
  | @seed n =>
    cases i
    · refine ⟨_, g.turn, ?_⟩
      rw [V_xs]
      exact after_seed n
    · exact ⟨_, g.triple, .shift⟩
  | @shift n =>
    cases i
    · exact ⟨_, g.turn, second n⟩
    · exact ⟨_, g.triple, .done⟩
  | done =>
    cases i
    · exact ⟨_, g.turn, .dead (S.block.cut _)⟩
    · exact ⟨_, g.triple, .done⟩

/-- Only the base Y Xⁿ Y w with an arbitrary remaining suffix is
left to handle under a stack of pending XXX and XYX operations. -/
def wrap : List Bool → Digits → Digits
  | [], w => w
  | i :: is, w => X :: i :: X :: wrap is w

theorem S.cuts {w} (g : S w stop) (stack) : S (wrap stack w) stop := by
  induction stack with
  | nil => exact g
  | cons _ _ ih => exact ih.cut _

theorem Stable.wraps {w r} (h : Stable r) (g : S w r) (stack) :
    ∃ t, S (wrap stack w) t ∧ Stable t := by
  induction stack with
  | nil => exact ⟨_, g, h⟩
  | cons i _ ih =>
    obtain ⟨_, u, v⟩ := ih
    exact v.extend u i

theorem end_empty (stack) : ∃ t, S (wrap stack []) t ∧ Stable t :=
  Stable.wraps (.seed (n := 0)) .empty stack

theorem end_run (stack n) : ∃ t, S (wrap stack (Y :: xs n [])) t ∧ Stable t := by
  have g : S (Y :: xs n []) (c (X :: xs n [Y,X])) := by
    have p : S (Y :: xs n []) (c (X :: V (xs n []))) := .front
    rw [V_xs] at p
    exact p
  exact Stable.wraps (.seed (n := n+1)) g stack

def TailTotal := ∀ stack n w, ∃ t, S (wrap stack (Y :: xs n (Y :: w))) t

theorem digits_of_tail (h : TailTotal) : DigitTotal := by
  have aux (w : Digits) (stack) : ∃ t, S (wrap stack w) t := by
    generalize he : w.length = m
    induction m using Nat.strongRecOn generalizing w stack with
    | _ m prev =>
      match w with
      | [] =>
        obtain ⟨t, p, _⟩ := end_empty stack
        exact ⟨t, p⟩
      | false :: w =>
        have split (w : Digits) : ∃ n, w = xs n [] ∨ ∃ u, w = xs n (Y :: u) := by
          induction w with
          | nil => exact ⟨0, .inl rfl⟩
          | cons i w ih =>
            cases i
            · exact ⟨0, .inr ⟨w, rfl⟩⟩
            obtain ⟨n, e | ⟨u, e⟩⟩ := ih
            · exact ⟨n+1, .inl (congrArg (X :: ·) e)⟩
            · exact ⟨n+1, .inr ⟨u, congrArg (X :: ·) e⟩⟩
        obtain ⟨n, e | ⟨u, e⟩⟩ := split w
        · rw [e]
          obtain ⟨t, p, _⟩ := end_run stack n
          exact ⟨t, p⟩
        · rw [e]
          exact h stack n u
      | [true] => exact ⟨_, S.lone.cuts stack⟩
      | [true,i] => exact ⟨_, S.pair.cuts stack⟩
      | true :: i :: false :: w => exact ⟨_, S.block.cuts stack⟩
      | true :: i :: true :: w =>
        have eq (s) : wrap s (X :: i :: X :: w) = wrap (s ++ [i]) w := by
          induction s with
          | nil => rfl
          | cons j s ih => exact congrArg (fun x => X :: j :: X :: x) ih
        rw [eq]
        exact prev w.length (by simp only [List.length_cons] at he; omega) w (stack ++ [i]) rfl
  exact fun w => aux w []

/-- The scan on XYXYXXYY preserves length. Its B return triggers
a nested scan with three cells of growth in the enclosing XYX. -/
theorem nested_growth :
    S [X,Y,X,X,Y,X,Y,X,X,Y,Y] (b [Y,Y,X,X,X,Y,X,X,X,X,X,X,Y,X]) := by
  have inner : S [X,Y,X,Y,X,X,Y,Y] (b [X,X,X,X,Y,X,X,X,X,Y]) :=
    S.front.turn
  have next : S [X,X,X,X,Y,X,X,X,X,Y] (b [X,X,Y,X,X,Y,X,X,X,X,Y,X]) :=
    .retB (i := X) (.again (S.front (w := [])).triple.turn
      (.retC (i := Y) (.again S.front.turn S.front.triple) rfl)) rfl .front
  exact .retB (i := Y) (.again inner next) rfl S.front.triple

end Decidability.M4N2.Few.F11
