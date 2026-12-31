import Decidability.M4N2.Narrow.N65.Tape

/-!
# The gliders of #65

At B on the right blank, RR always returns to another word
starting RR. For SR followed by k copies of T and then 11,
one visit inserts a zero just after the 11. No bound on k
is needed in the stopping test.
-/

namespace Decidability.M4N2.Narrow.N65

open Utmost Out

variable {w x : Word} {v : Block}

theorem Scan.extra (p : Scan w (b v)) : Scan (S w) (b (.r v.word)) :=
  .d0 (.pb p)

theorem Scan.lift (p : Scan (O :: w) (b v)) :
    Scan (O :: T w) (b (.s (O :: v.word))) :=
  .b0 p.extra .zz

theorem Scan.shift (p : Scan (O :: w) (b v)) :
    Scan (S (R w)) (d (R v.word)) :=
  .c0 (.pd .zz p.extra)

theorem Scan.to_b (p : Scan w (b v)) :
    Reaches machine (start w [I]) (enter 1 (R v.word) []) :=
  Reaches.trans (p.sound _) ⟨3, rfl⟩

theorem Scan.to_d (p : Scan w (d x)) :
    Reaches machine (start w [I]) (enter 1 (S x) []) :=
  Reaches.trans (p.sound _) ⟨1, rfl⟩

theorem stripe_step (h : stripe w = true) :
    ∃ v, Scan (O :: w) (b v) ∧ stripe v.word = true := by
  induction w using stripe.induct with
  | case1 => exact ⟨_, .d0 .zz, rfl⟩
  | case2 _ ih =>
    obtain ⟨_, p, f⟩ := ih h
    exact ⟨_, p.lift, f⟩
  | case3 => simp_all [stripe]

theorem loop_step (h : loopWord w = true) :
    ∃ y, Reaches machine (start w [I]) (enter 1 y []) ∧ loopWord y = true := by
  fun_cases loopWord with
  | case1 x =>
    have p : Scan (O :: R x) (b (.r (O :: x))) := .d0 .zz
    have a : Reaches machine (start (R (R x)) [I]) (enter 1 (T (R x)) []) :=
      Scan.to_d .zz
    have g : Reaches machine (enter 1 (T (R x)) []) (start (T (R x)) [I]) := ⟨1, rfl⟩
    exact ⟨_, a.trans (g.trans p.extra.to_b), rfl⟩
  | case2 x =>
    obtain ⟨_, p, f⟩ := stripe_step (w := x) h
    exact ⟨_, p.shift.to_d, f⟩
  | case3 => simp_all [loopWord]


theorem loop_runs (k : Nat) (w : Word) (h : loopWord w = true) :
    (run machine k (enter 1 w [])).isHalted = false := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    have step1 : step machine (enter 1 w []) = start w [I] := by cases w <;> rfl
    rw [run, step1]
    obtain ⟨y, ⟨m, hm⟩, hy⟩ := loop_step h
    have a := ih y hy
    rw [← hm, ← run_add, Nat.add_comm, run_add] at a
    cases e : run machine k (start w [I]) with
    | running => rfl
    | halted => rw [e, run_halted] at a; contradiction

theorem escape_runs (k : Nat) (r) : (run machine k (start [] r)).isHalted = false := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => exact ih (O :: r)

theorem perpetual_sound (q t) (h : perpetual q t = true) : ¬ HaltsFrom machine q t := by
  obtain ⟨l, i, r⟩ := t
  simp only [perpetual, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.isEmpty_iff] at h
  rintro ⟨k, hk⟩
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, a⟩
  · exact Bool.false_ne_true ((escape_runs k r).symm.trans hk)
  · exact Bool.false_ne_true ((loop_runs k l a).symm.trans hk)

end Decidability.M4N2.Narrow.N65
