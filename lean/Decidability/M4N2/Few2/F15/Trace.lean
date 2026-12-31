import Decidability.M4N2.Few2.F15.Rules

/-!
# A finite trace on the outputs of scans

Follow successive returns with count zero up to the first stop or
count one. Prefixing aa or bb transforms the whole trace. In the
last case bb can leave a word starting with b10. Its next scan
stops immediately.

A word is ready for the nested call if it has such a trace starting
at count zero (or a stop), and a trace with one a prepended.
-/

namespace Decidability.M4N2.Few2.F15

inductive Trace : Word → Prop where
  | stop {w} : End w → Trace w
  | last {w x} : Turn w 1 x → Trace w
  | step {w x} : Turn w 0 x → Trace x → Trace w

inductive First (w : Word) : Prop where
  | stop : End w → First w
  | step {x} : Turn w 0 x → Trace x → First w

structure Ready (w : Word) : Prop where
  first : First w
  more : Trace (a w)

variable {w x y : Word}

theorem First.trace (h : First w) : Trace w := by
  cases h with
  | stop s => exact .stop s
  | step t r => exact .step t r

theorem Trace.pair (h : Trace w) : Trace (a (a w)) ∧ Trace (b (b w)) := by
  induction h with
  | stop s => exact ⟨.stop s.preAA, .stop s.preB.preB⟩
  | last t =>
    exact ⟨.last t.aa_next, .step t.preB.preB (.stop (end_ten _).preAB)⟩
  | step t _ ih =>
    exact ⟨.step t.aa_zero ih.2, .step t.preB.preB ih.1⟩

theorem Trace.aa (h : Trace w) : Trace (a (a w)) := h.pair.1
theorem Trace.bb (h : Trace w) : Trace (b (b w)) := h.pair.2

theorem Trace.bb_ready (h : Trace w) : Ready (b (b w)) := by
  cases h with
  | stop s => exact ⟨.stop s.preB.preB, .stop s.preB.preAB⟩
  | last t => exact ⟨.step t.preB.preB (.stop (end_ten _).preAB), .last t.preB.ab_zero⟩
  | step t r => exact ⟨.step t.preB.preB r.aa, .last t.preB.ab_zero⟩

theorem Ready.aa (h : Ready w) : Ready (a (a w)) := by
  refine ⟨?_, h.more.aa⟩
  cases h.first with
  | stop s => exact .stop s.preAA
  | step t r => exact .step t.aa_zero r.bb

theorem ready_b {w x} (t : Turn w 0 x) (h : Trace (a x)) : Ready (b w) :=
  ⟨.step t.preB h, .last t.ab_zero⟩

theorem ready_baa (h : Ready w) : Ready (b (a (a w))) := by
  cases h.first with
  | stop s => exact ⟨.stop s.preAA.preB, .stop s.preAA.preAB⟩
  | step t r => exact ready_b t.aa_zero r.bb_ready.more

theorem trace_one : Trace [I] := .stop end_one
theorem trace_a_one : Trace (a [I]) := .stop (.stop (End.a_stop g_one))
theorem trace_a_two : Trace (a [I,I]) := .step turn_a_two trace_one.bb
theorem ready_two : Ready [I,I] := ⟨.stop end_two, trace_a_two⟩

end Decidability.M4N2.Few2.F15
