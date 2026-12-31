import Decidability.M4N2.Few2.F15.Scan

/-!
# Rules for the retry count

A live scan gives a payload and a count k. After supplying 100 on
the right, the scan returns in D with (11)^k 110 before the payload.
If no 00 or 010 occurs in the input, the same restriction on the
payload will help control the nested call in the ab rule.
-/

namespace Decidability.M4N2.Few2.F15

inductive Clean : Word → Prop where
  | nil : Clean []
  | one {w} : Clean w → Clean (I :: w)
  | last : Clean [O,I]
  | gap {w} : Clean w → Clean (O :: I :: I :: w)

def Nice (w) := Clean (O :: w)

variable {w x y : Word} {k j : Nat}

theorem Clean.tail {i} (h : Clean (i :: w)) : Clean w := by
  cases h with
  | one h => exact h
  | last => exact .one .nil
  | gap h => exact .one (.one h)

theorem Clean.drop3 {i j l} (h : Clean (i :: j :: l :: w)) : Clean w :=
  h.tail.tail.tail

theorem Nice.clean (h : Nice w) : Clean w := Clean.tail h

theorem Nice.one (h : Nice w) : Nice (one w) := by
  unfold Nice at *
  cases h with
  | last => exact .gap .nil
  | gap h => exact .gap (.one h)

theorem Nice.block (h : Nice w) (k) : Nice (block k w) := by
  induction k with
  | zero => exact Clean.gap h
  | succ k ih => exact Clean.gap ih.clean

theorem Nice.a (h : Nice w) : Nice (a w) := h.block 0
theorem Nice.b (h : Nice w) : Nice (b w) := Clean.gap (.one h.clean)

structure Turn (w : Word) (k : Nat) (x : Word) : Prop where
  pass : Pass w k x
  clean : Clean w → Nice x

theorem end_two : End [I,I] := .back g_two retry_two
theorem end_a : End (a []) := .back g_nil.aD retry_two
theorem end_one : End [I] := .stop g_one
theorem end_ten (w) : End (I :: O :: w) := .stop (g_ten w)

theorem turn_nil : Turn [] 0 [I] := ⟨.direct g_nil, fun _ => Clean.last⟩
theorem turn_zero (w) : Turn (O :: w) 0 (one w) :=
  ⟨.direct (g_zero _), fun h => Nice.one h⟩

theorem End.a_stop (s : Stops (G w)) : Stops (G (a w)) := (g_a w).stop s.zeros3
theorem End.preB (s : End w) : End (b w) := .stop s.b_stop
theorem End.preAB (s : End w) : End (a (b w)) := .stop (a_stop s.b_stop)

theorem End.preAA (s : End w) : End (a (a w)) := by
  cases s with
  | stop s => exact .stop (a_stop (a_stop s))
  | back r t =>
    have u := (g_b _).stop t
    exact .back r.aC.aD (End.b_stop (.stop u)).retry

theorem End.preA0 (s : End (two w)) : End (a (O :: w)) :=
  .back (g_zero w).aD s.stops

theorem Turn.preA0 (t : Turn (two w) k x) : Turn (a (O :: w)) (k+1) x := by
  refine ⟨.again (g_zero w).aD t.pass.run, ?_⟩
  intro h
  cases h.tail.tail

theorem Turn.preB (t : Turn w k x) : Turn (b w) 0 (block k x) :=
  ⟨.direct t.pass.b_ret, fun h => (t.clean h.drop3).block _⟩

theorem Turn.aa_zero (t : Turn w 0 x) : Turn (a (a w)) 0 (b (b x)) := by
  refine ⟨?_, fun h => (t.clean h.drop3.drop3).b.b⟩
  cases t.pass with
  | direct r => exact .direct r.aD.aC

theorem Turn.aa_next (t : Turn w (k+1) x) :
    Turn (a (a w)) 1 (a (block k x)) := by
  refine ⟨?_, fun h => ((t.clean h.drop3.drop3).block _).a⟩
  cases t.pass with
  | again r u =>
    have v := Pass.direct ((g_b _).trans u)
    exact .again r.aC.aD (Pass.direct v.b_ret).run

theorem Turn.ab_zero (t : Turn w 0 x) : Turn (a (b w)) 1 (a (one x)) :=
  ⟨.again t.pass.b_ret.aD (turn_zero x).preB.pass.run, fun h => (t.clean h.drop3.drop3).one.a⟩

theorem Turn.ab_stop (t : Turn w (k+1) x) (s : End (block k x)) :
    End (a (b w)) :=
  .back t.pass.b_ret.aD s.b_stop.retry

theorem Turn.ab_next (t : Turn w (k+1) x) (u : Turn (block k x) j y) :
    Turn (a (b w)) 1 (block j y) :=
  ⟨.again t.pass.b_ret.aD u.preB.pass.run, fun h =>
    (u.clean ((t.clean h.drop3.drop3).block k).clean).block _⟩

theorem turn_a_two : Turn (a [I,I]) 0 (b (b [I])) :=
  ⟨.direct g_two.aC, fun _ => (Nice.b (Nice.b (show Nice [I] from Clean.last)))⟩

end Decidability.M4N2.Few2.F15
