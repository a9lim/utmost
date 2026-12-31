import Decidability.M4N2.Heavy.H7.Tape
import Decidability.M4N2.Heavy.H7.Bounds

/-!
# Termination of the two scans

A B return can restart on Y followed by its full output. The new
word need not cost less. By the form lemma this is either an immediate
YY case or a YX case in which pairs of X lead to YZ or XYZ. In the
latter case any further B return begins with Y, so YY finishes it.
-/

namespace Decidability.M4N2.Heavy.H7

open Utmost Letter Phase Decidability.M4N2.Extend.Kind2

def Done (w) := ∀ l, Settles (D w l)

/-- An A return halts on the first zero of any pending frame. -/
def Cut (w : Word) : Prop :=
  ∀ l, Settles (D w l) ∨ ∃ u, Reaches machine (D w l) (A (X :: Z :: u) l)

def Total (w : Word) : Prop :=
  Cut w ∨ (∃ z, Scan b w z) ∨ (∃ z, Scan cy w z) ∨ ∃ z, Scan cz w z

def VTotal (w : Word) : Prop := Done (Z :: X :: w) ∨ ∃ z, Scan v w z

variable {w z u : Word}

theorem Done.cut (h : Done w) : Cut w := fun l => .inl (h l)

theorem Cut.zero (h : Cut w) (l) : Settles (D w (O :: l)) := by
  rcases h _ with a | ⟨_, a⟩
  · exact a
  · exact Rank.reaches_of_reaches a ⟨1, rfl⟩

theorem done_nil : Done [] := fun l => ⟨0, glider_settled l 0⟩

theorem done_z : Done [Z] := by
  intro l
  obtain ⟨hl, _, hd, _⟩ :=
    machineClosed.wellFormed_spec 2 (Mitm.wellFormed_of_check machineClosed_check)
  have c : ∀ i : Fin 5, machineClosed.nonhalt
      (machineClosed.dL (machineClosed.dL (machineClosed.dL i.val 1) 1) 1)
      2 0 0 = true := by decide +kernel
  exact ⟨3, c ⟨_, machineClosed.classL_lt hl hd l⟩⟩

theorem Total.xx (h : Total w) : Total (X :: X :: w) := by
  rcases h with d | ⟨_, a⟩ | ⟨_, a⟩ | ⟨_, a⟩
  · exact .inl fun l => .inl (Rank.reaches_of_reaches (stepXX w l) (d.zero _))
  · exact .inr (.inr (.inl ⟨_, a.xxb⟩))
  · exact .inr (.inl ⟨_, a.xxy⟩)
  · exact .inr (.inl ⟨_, a.xxz⟩)

theorem bundle_scan (n : Nat) (t) :
    let a := List.replicate n X ++ Y :: Z :: t
    (∃ r, Scan b a (Y :: r)) ∨ (∃ r, Scan cy a r) ∨ ∃ r, Scan cz a r := by
  match n with
  | 0 => exact .inr (.inr ⟨_, .yz⟩)
  | 1 => exact .inl ⟨_, .xy⟩
  | n+2 =>
    have h := bundle_scan n t
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
    rcases h with ⟨_, a⟩ | ⟨_, a⟩ | ⟨_, a⟩
    · exact .inr (.inl ⟨_, a.xxb⟩)
    · exact .inl ⟨_, a.xxy⟩
    · exact .inl ⟨_, a.xxz⟩

theorem retry_cut (a : Scan b w z)
    (h : Cut (Y :: z) ∨ ∃ t, Scan cz (Y :: z) t) : Cut (Y :: X :: w) := by
  intro l
  have move := (stepYX w l).trans ((a.sound _).trans (retryB z l))
  rcases h with d | ⟨t, h⟩
  · exact .inl (Rank.reaches_of_reaches move (d.zero l))
  · exact .inr ⟨t, move.trans ((h.sound _).trans ⟨1, by cases l <;> rfl⟩)⟩

theorem finishB (a : Scan b w z) : Cut (Y :: z) ∨ ∃ u, Scan cz (Y :: z) u := by
  rcases a.form with ⟨t, rfl⟩ | ⟨n, t, rfl⟩
  · exact .inr ⟨_, .yy⟩
  cases n with
  | zero => exact .inr ⟨_, .yy⟩
  | succ n =>
    rw [List.replicate_succ, List.cons_append]
    rcases bundle_scan n t with ⟨r, p⟩ | ⟨r, p⟩ | ⟨r, p⟩
    · exact .inl (retry_cut p (.inr ⟨_, .yy⟩))
    · exact .inr ⟨_, p.yxy⟩
    · exact .inr ⟨_, p.yxz⟩

theorem Total.yx (h : Total w) : Total (Y :: X :: w) := by
  rcases h with d | ⟨_, a⟩ | ⟨_, a⟩ | ⟨_, a⟩
  · exact .inl fun l => .inl (Rank.reaches_of_reaches (stepYX w l) (d.zero _))
  · exact .inl (retry_cut a (finishB a))
  · exact .inr (.inr (.inr ⟨_, a.yxy⟩))
  · exact .inr (.inr (.inr ⟨_, a.yxz⟩))

theorem Total.trace (h : Total w) (ih : ∀ x, cost x < cost w → VTotal x) : VTotal w := by
  rcases h with d | ⟨z, a⟩ | ⟨z, a⟩ | ⟨z, a⟩
  · exact .inl fun l => Rank.reaches_of_reaches (stepV w l) (d.zero _)
  · rcases finishB a with t | ⟨_, f⟩
    · exact .inl fun l => Rank.reaches_of_reaches
        ((stepV w l).trans ((a.sound _).trans (retryB z (I :: l)))) (t.zero _)
    · exact .inr ⟨_, a.vb f⟩
  · rcases ih z a.cy_lt with t | ⟨_, f⟩
    · exact .inl fun l => Rank.reaches_of_reaches
        ((stepV w l).trans ((a.sound _).trans (retryY z l))) (t _)
    · exact .inr ⟨_, a.vy f⟩
  · rcases ih z a.cz_lt with t | ⟨_, f⟩
    · exact .inl fun l => Rank.reaches_of_reaches
        ((stepV w l).trans ((a.sound _).trans (retryZ z l))) (t _)
    · exact .inr ⟨_, a.vz f⟩

theorem VTotal.zx (h : VTotal w) : Total (Z :: X :: w) := by
  rcases h with t | ⟨_, s⟩
  · exact .inl t.cut
  · exact .inr (.inl ⟨_, s.zx⟩)

theorem VTotal.zy (h : VTotal w) : Total (Z :: Y :: w) := by
  rcases h with t | ⟨_, s⟩
  · exact .inl fun l => .inl (Rank.reaches_of_reaches (stepZY w l) (t _))
  · exact .inr (.inl ⟨_, s.zy⟩)

theorem VTotal.zz (h : VTotal w) : Total (Z :: Z :: w) := by
  rcases h with t | ⟨_, s⟩
  · exact .inl fun l => .inl (Rank.reaches_of_reaches (stepZZ w l) (t _))
  · exact .inr (.inl ⟨_, s.zz⟩)

theorem total (w) : Total w ∧ VTotal w := by
  generalize he : cost w = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    have ih : ∀ z, cost z < cost w → Total z ∧ VTotal z :=
      fun z lt => prev (cost z) (he ▸ lt) z rfl
    have d : Total w := by
      match w with
      | [] => exact .inl done_nil.cut
      | [X] => exact .inr (.inl ⟨_, .x⟩)
      | [Y] => exact .inr (.inr (.inr ⟨_, .y⟩))
      | [Z] => exact .inl done_z.cut
      | X :: X :: z => exact (ih z (xx_lt z)).1.xx
      | X :: Y :: _ => exact .inr (.inl ⟨_, .xy⟩)
      | X :: Z :: _ => exact .inr (.inl ⟨_, .xz⟩)
      | Y :: X :: z => exact (ih z (yx_lt z)).1.yx
      | Y :: Y :: _ => exact .inr (.inr (.inr ⟨_, .yy⟩))
      | Y :: Z :: _ => exact .inr (.inr (.inr ⟨_, .yz⟩))
      | Z :: X :: z => exact (ih z (zx_lt z)).2.zx
      | Z :: Y :: z => exact (ih z (zy_lt z)).2.zy
      | Z :: Z :: z => exact (ih z (zz_lt z)).2.zz
    exact ⟨d, d.trace fun z lt => (ih z lt).2⟩

end Decidability.M4N2.Heavy.H7
