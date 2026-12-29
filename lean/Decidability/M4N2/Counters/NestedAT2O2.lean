import Decidability.M4N2.Counters.NestedAT2O1
import Decidability.M4N2.Counters.NestedAT2O2Ca
import Decidability.M4N2.Counters.NestedAT2O2Cb
import Decidability.M4N2.Counters.NestedAT2O2Cc

/-!
# AT2: every frontier orbit stops

The 0-ending half, by induction on `|U|`: for `U 0^t` (`zs (t + 1) ++ u`), take the class `c` of
`t`; `U` is covered by a pattern of `leavesC c`, and then its excursion (`exc`, checked in
`NestedAT2O2Ca` … `Cc`) reaches only halts, 1-ending words (`stops_one`) and shorter `U`, or `U` is
one of the short words `innerC c`, where the class's word is a halt. With the 1-ending half this
is `∀ w, Stops w` (`stops_all`), the hypothesis of `decided_of_stops`.
-/

namespace Decidability.M4N2.Counters.NestedAT2

theorem cls_lt : ∀ t, cls t < 8
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | t + 3 => by
    show 2 + t % 6 < 8
    have := Nat.mod_lt t (show 6 > 0 by decide)
    omega

theorem exc_ok : ∀ c, c < 8 → exc 40 [(c, 0, ofList (leavesC c))] = true
  | 0, _ => o2_exc0
  | 1, _ => o2_exc1
  | 2, _ => o2_exc2
  | 3, _ => o2_exc3
  | 4, _ => o2_exc4
  | 5, _ => o2_exc5
  | 6, _ => o2_exc6
  | 7, _ => o2_exc7
  | _ + 8, h => absurd h (by omega)

theorem cov_ok : ∀ c, c < 8 → cov (ofList (leavesC c)) (innerC c) 30 [true] = true
  | 0, _ => o2_cov0
  | 1, _ => o2_cov1
  | 2, _ => o2_cov2
  | 3, _ => o2_cov3
  | 4, _ => o2_cov4
  | 5, _ => o2_cov5
  | 6, _ => o2_cov6
  | 7, _ => o2_cov7
  | _ + 8, h => absurd h (by omega)

theorem inner_ok : ∀ c, c < 8 → (innerC c).all (fun u => isStop ((Xr u).bind (tgt c))) = true
  | 0, _ => o2_inner0
  | 1, _ => o2_inner1
  | 2, _ => o2_inner2
  | 3, _ => o2_inner3
  | 4, _ => o2_inner4
  | 5, _ => o2_inner5
  | 6, _ => o2_inner6
  | 7, _ => o2_inner7
  | _ + 8, h => absurd h (by omega)

theorem stops_zero_aux : ∀ (n : Nat) (u : List Bool) (t : Nat), u.length < n → Valid u →
    Stops (zs (t + 1) ++ u)
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, [], t, _, _ => by rw [List.append_nil]; exact stops_nil_zs t
  | n + 1, true :: x, t, hn, _ => by
    have ih : Below (true :: x).length := fun u' t' hl hv' =>
      stops_zero_aux n u' t' (Nat.lt_of_lt_of_le hl (Nat.le_of_lt_succ hn)) hv'
    have hc := cls_lt (t + 1)
    generalize hcl : cls (t + 1) = c at hc
    rcases cov_sound _ _ 30 [true] (cov_ok c hc) (true :: x)
        (List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩) with h | h
    · exact exc_sound stops_one ih 40 _ (exc_ok c hc) c 0 _ List.mem_cons_self (true :: x) t hcl h
        rfl rfl
    · apply stops_big t (true :: x) (show true = true from rfl)
      rw [hcl, isStop_eq (List.all_eq_true.1 (inner_ok c hc) _ h)]
      trivial
  | n + 1, false :: _, _, _, h => absurd h (by simp [Valid])

/-- Every 0-ending word stops. -/
theorem stops_zero (u : List Bool) (t : Nat) (hu : Valid u) : Stops (zs (t + 1) ++ u) :=
  stops_zero_aux _ u t (Nat.lt_succ_self _) hu

/-- Every frontier orbit of AT2 stops. -/
theorem stops_all : ∀ w, Stops w
  | [] => stops_of_F_stop F_nil
  | true :: x => stops_one x
  | false :: w => by
    have e := zs_nz (false :: w)
    rw [← e]
    exact stops_zero (dropZ w) (nz w) (valid_dropZ w)

end Decidability.M4N2.Counters.NestedAT2
