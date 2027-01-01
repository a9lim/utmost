import Utmost.Exempt

/-!
# One transition at a time

A hand proof about one machine follows its run a transition at a time, backwards: the
configuration reaches the stopping set (or halts) because the one it steps to does. This file
is the machine-free half of that layer.

- `step_L`, `step_R`, `step_halt` compute `step M (.running q ⟨l, s, r⟩)` from the entry
  `M.trans q s`. The blank read beyond the end of a half-tape is `l.headD (blank n)`. For a
  concrete machine the entry is `rfl`, so `step_R (M := machine) rfl l r` is the step of a
  right-moving transition on any half-tapes.
- `Rank.Reaches.back` is one step back, `Rank.Reaches.stepL` and `Rank.Reaches.stepR` the same
  through a transition given by its table entry, and `Rank.Reaches.runs` any number of steps
  back. They hold for every stopping set (`Rank.settled A`, `stopAt N`, …).
- `Rank.Reaches.same` moves between tapes that hold the same cells, for the decider's stopping
  set of a checked closed set.
- `Halts.back`, `Halts.stepL`, `Halts.stepR` are the same for halting.

At a call site `stepR rfl h` names no transition; the step it takes is the one the
configuration's state and head select, and the expected type says which configuration that is.
-/

namespace Utmost

variable {m n : Nat} [NeZero n]

/-- The step of a transition that writes `w` and moves left. -/
theorem step_L {M : TM m n} {q q' : Fin m} {s w : Fin n}
    (h : M.trans q s = .step w .L q') (l r : List (Fin n)) :
    step M (.running q ⟨l, s, r⟩) = .running q' ⟨l.tail, l.headD (blank n), w :: r⟩ := by
  cases l <;> simp [step, h, Tape.move, Tape.moveLeft]

/-- The step of a transition that writes `w` and moves right. -/
theorem step_R {M : TM m n} {q q' : Fin m} {s w : Fin n}
    (h : M.trans q s = .step w .R q') (l r : List (Fin n)) :
    step M (.running q ⟨l, s, r⟩) = .running q' ⟨w :: l, r.headD (blank n), r.tail⟩ := by
  cases r <;> simp [step, h, Tape.move, Tape.moveRight]

/-- The step of a halting transition. -/
theorem step_halt {M : TM m n} {q : Fin m} {t : Tape n} (h : M.trans q t.head = .halt) :
    step M (.running q t) = .halted t := by
  simp [step, h]

namespace Rank.Reaches

variable {M : TM m n} {stop : Config m n → Bool}

/-- One step back. -/
theorem back {c c' : Config m n} (h : step M c = c') (h' : Reaches M stop c') :
    Reaches M stop c := by
  obtain ⟨k, hk⟩ := h'
  exact ⟨k + 1, by show stop (run M k (step M c)) = true; rw [h]; exact hk⟩

/-- Any number of steps back. -/
theorem runs {c c' : Config m n} (k : Nat) (h : run M k c = c') (h' : Reaches M stop c') :
    Reaches M stop c :=
  reaches_of_reaches ⟨k, h⟩ h'

/-- One step back through a left-moving transition. -/
theorem stepL {q q' : Fin m} {s w : Fin n} {l r : List (Fin n)}
    (h : M.trans q s = .step w .L q')
    (h' : Reaches M stop (.running q' ⟨l.tail, l.headD (blank n), w :: r⟩)) :
    Reaches M stop (.running q ⟨l, s, r⟩) :=
  back (step_L h l r) h'

/-- One step back through a right-moving transition. -/
theorem stepR {q q' : Fin m} {s w : Fin n} {l r : List (Fin n)}
    (h : M.trans q s = .step w .R q')
    (h' : Reaches M stop (.running q' ⟨w :: l, r.headD (blank n), r.tail⟩)) :
    Reaches M stop (.running q ⟨l, s, r⟩) :=
  back (step_R h l r) h'

/-- Tapes that hold the same cells reach the decider's stopping set together. -/
theorem same {A : Mitm} {q : Fin m} {t t' : Tape n} (hA : A.check M = true) (h : t.Same t')
    (h' : Reaches M (settled A) (.running q t')) : Reaches M (settled A) (.running q t) :=
  (reaches_settled_congr (Mitm.wellFormed_of_check hA) M (c := .running q t)
    (c' := .running q t') ⟨rfl, h⟩).2 h'

end Rank.Reaches

namespace Halts

variable {M : TM m n}

/-- One step back. -/
theorem back {c c' : Config m n} (h : step M c = c') (h' : Halts M c') : Halts M c := by
  obtain ⟨k, hk⟩ := h'
  exact ⟨k + 1, by show (run M k (step M c)).isHalted = true; rw [h]; exact hk⟩

/-- One step back through a left-moving transition. -/
theorem stepL {q q' : Fin m} {s w : Fin n} {l r : List (Fin n)}
    (h : M.trans q s = .step w .L q')
    (h' : HaltsFrom M q' ⟨l.tail, l.headD (blank n), w :: r⟩) : HaltsFrom M q ⟨l, s, r⟩ :=
  back (step_L h l r) h'

/-- One step back through a right-moving transition. -/
theorem stepR {q q' : Fin m} {s w : Fin n} {l r : List (Fin n)}
    (h : M.trans q s = .step w .R q')
    (h' : HaltsFrom M q' ⟨w :: l, r.headD (blank n), r.tail⟩) : HaltsFrom M q ⟨l, s, r⟩ :=
  back (step_R h l r) h'

end Halts

end Utmost
