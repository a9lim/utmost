import Decidability.M4N2.Few.F12.Tape

/-!
# Realizing the scan on #12

Every return in the scan reaches the indicated configuration with
the original data intact. Two successive R commands put 1101 in front
of it. We can therefore start the corresponding subscan six steps in
when these four bits are already present.
-/

namespace Decidability.M4N2.Few.F12

open Utmost Cmd Out

theorem put_step (l k w) :
    Reaches machine (C l (R :: T :: k) w) (C l k (O :: O :: I :: w)) := by
  refine ⟨3, ?_⟩
  unfold C
  simp only [put]
  cases put k l <;> rfl

theorem pair_step (l k w) :
    Reaches machine (C l (pair k) w) (C l k (V w)) := by
  refine ⟨6, ?_⟩
  unfold C pair
  simp only [put]
  cases put k l <;> rfl

theorem ten (l k w) :
    Reaches machine (F l k (I :: O :: w)) (C l k (V w)) := by
  refine ⟨11, ?_⟩
  unfold C F
  cases put k l <;> rfl

theorem add_one {l k w u} (h : At l (C l (triple k) (I :: w)) (I :: w) u) :
    At l (F l k (I :: V w)) w (one u) :=
  At.before ⟨2, rfl⟩ (At.before (ten l (R :: k) (I :: w)) h.unpair.one)

theorem Scan.sound {l k u} (p : Scan k u) (w) :
    At l (C l k w) w u := by
  induction p generalizing w with
  | nil => exact fun hl => hl.c _
  | @single d =>
    intro hl
    cases d with
    | T => exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (hl.b w)
    | R => exact Rank.reaches_of_reaches ⟨2, by cases l <;> rfl⟩ (hl.a w)
  | tr => exact ⟨1, rfl⟩
  | @tt k u _ ih =>
    have step : Reaches machine (C l (T :: T :: k) w) (C l k (I :: I :: w)) := by
      refine ⟨2, ?_⟩
      unfold C
      simp only [put]
      cases put k l <;> rfl
    apply At.before step
    cases u with
    | done => exact ih _
    | three | four => exact Reaches.trans (ih _) ⟨2, rfl⟩
  | @last k d _ ih =>
    cases d with
    | T => exact At.before (put_step _ _ _) (ih _)
    | R => exact At.before (pair_step _ _ _) (ih _)
  | rr3 _ ih =>
    exact Reaches.trans (pair_step _ _ _) (Reaches.trans (ih _) ⟨7, rfl⟩)
  | rr4 _ _ ih jh =>
    exact At.before (pair_step _ _ _) (At.before (ih _) (add_one (jh _)))
  | rt3 _ ih =>
    exact Reaches.trans (put_step _ _ _) (Reaches.trans (ih _) ⟨10, rfl⟩)
  | rt4end _ _ ih jh =>
    exact At.before (put_step _ _ _) (At.before (ih _)
      (At.before (ten _ _ _) (jh _).unpair))
  | rt43 _ _ ih jh =>
    exact Reaches.trans (put_step _ _ _) (Reaches.trans (ih _)
      (Reaches.trans (ten _ _ _) (Reaches.trans (jh _).unpair ⟨5, rfl⟩)))
  | rt44 _ _ _ ih jh ph =>
    exact At.before (put_step _ _ _) (At.before (ih _)
      (At.before (ten _ _ _) (At.before (jh _).unpair
        (At.before (ten _ _ _) (ph _).unpair.one))))

theorem hit_blank (l k) : Reaches machine (F l k [I]) (wall l k) := by
  refine ⟨11, ?_⟩
  unfold wall C F
  cases put k l <;> rfl

theorem Next.reaches {l u k} (h : Next u k) :
    Reaches machine (wall l k) (wall l u) := by
  cases h with
  | mk g j =>
    exact Reaches.trans (g.sound _) (Reaches.trans (add_one (j.sound _)) (hit_blank _ _))

end Decidability.M4N2.Few.F12
