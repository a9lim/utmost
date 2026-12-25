import Utmost.Simulation

/-!
# Sweeps

Tools for following a Turing machine across a long stretch of tape, which is
what a proof about a universal machine is made of.

`Tape.atR L R` and `Tape.atL L R` are two views of the same zipper: the head
on the first cell of `R`, or on the first cell of `L`. Both lists run away
from the head, so `L` is stored nearest cell first. A step to the right is
stated from `atR` and a step to the left from `atL`; a step that turns the
head around goes from one view to the other. `atR L []` is the head on the
blank cell past the right end of the written tape.

A *sweep* is a run of steps in one state and one direction. `M.loops d q a`
says that state `q` on symbol `a` moves in direction `d` and stays in `q`, and
`M.write q a` is the symbol it leaves. `run_sweepR` and `run_sweepL` cross a
whole list of such symbols at once and leave it mapped by `M.write q`,
reversed because it is now on the other side of the head.

`Reaches M c c'` is reachability in any number of steps, with the step and
sweep lemmas restated for it so that a phase of a machine is a chain of
`Reaches.trans`. `Reaches.iter_pos` turns a first step and a chain into the
positive step count `halts_iff_of_simulation` asks for.
-/

namespace Utmost

variable {m n : Nat} [NeZero n]

namespace Tape

/-- The tape with `L` left of the head, nearest cell first, and the head on
    the first cell of `R`, or on a blank if `R` is empty. -/
def atR (L R : List (Fin n)) : Tape n := ⟨L, R.headD (Utmost.blank n), R.tail⟩

/-- The tape with `R` right of the head and the head on the first cell of `L`,
    which is stored nearest cell first; on a blank if `L` is empty. -/
def atL (L R : List (Fin n)) : Tape n := ⟨L.tail, L.headD (Utmost.blank n), R⟩

theorem atL_cons (a : Fin n) (L R : List (Fin n)) : atL (a :: L) R = atR L (a :: R) := rfl

end Tape

/-! ## Single steps -/

theorem step_atR_right (M : TM m n) {q q' : Fin m} {a w : Fin n}
    (h : M.trans q a = .step w .R q') (L R : List (Fin n)) :
    step M (.running q (Tape.atR L (a :: R))) = .running q' (Tape.atR (w :: L) R) := by
  cases R <;> simp [step, Tape.atR, h, Tape.move, Tape.moveRight]

theorem step_atR_left (M : TM m n) {q q' : Fin m} {a w : Fin n}
    (h : M.trans q a = .step w .L q') (L R : List (Fin n)) :
    step M (.running q (Tape.atR L (a :: R))) = .running q' (Tape.atL L (w :: R)) := by
  cases L <;> simp [step, Tape.atR, Tape.atL, h, Tape.move, Tape.moveLeft]

/-- A step to the left from the blank cell past the right end. -/
theorem step_atR_nil_left (M : TM m n) {q q' : Fin m} {w : Fin n}
    (h : M.trans q (blank n) = .step w .L q') (L : List (Fin n)) :
    step M (.running q (Tape.atR L [])) = .running q' (Tape.atL L [w]) := by
  cases L <;> simp [step, Tape.atR, Tape.atL, h, Tape.move, Tape.moveLeft]

theorem step_atL_left (M : TM m n) {q q' : Fin m} {a w : Fin n}
    (h : M.trans q a = .step w .L q') (L R : List (Fin n)) :
    step M (.running q (Tape.atL (a :: L) R)) = .running q' (Tape.atL L (w :: R)) :=
  step_atR_left M h L R

theorem step_atL_right (M : TM m n) {q q' : Fin m} {a w : Fin n}
    (h : M.trans q a = .step w .R q') (L R : List (Fin n)) :
    step M (.running q (Tape.atL (a :: L) R)) = .running q' (Tape.atR (w :: L) R) :=
  step_atR_right M h L R

theorem step_atL_halt (M : TM m n) {q : Fin m} {a : Fin n}
    (h : M.trans q a = .halt) (L R : List (Fin n)) :
    (step M (.running q (Tape.atL (a :: L) R))).isHalted = true := by
  simp [step, Tape.atL, h, Config.isHalted]

/-! ## Sweeps -/

/-- The symbol `M` leaves in state `q` on `a`. -/
def TM.write (M : TM m n) (q : Fin m) (a : Fin n) : Fin n :=
  match M.trans q a with
  | .halt => a
  | .step w _ _ => w

/-- In state `q` on `a`, `M` moves in direction `d` and stays in `q`. -/
def TM.loops (M : TM m n) (d : Dir) (q : Fin m) (a : Fin n) : Bool :=
  match M.trans q a with
  | .halt => false
  | .step _ d' q' => decide (d' = d) && decide (q' = q)

omit [NeZero n] in
theorem TM.trans_of_loops {M : TM m n} {d : Dir} {q : Fin m} {a : Fin n}
    (h : M.loops d q a = true) : M.trans q a = .step (M.write q a) d q := by
  unfold TM.loops at h
  unfold TM.write
  cases hq : M.trans q a with
  | halt => rw [hq] at h; exact absurd h (by simp)
  | step w d' q' =>
    rw [hq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, h.2]

/-- A sweep to the right across `xs`. -/
theorem run_sweepR (M : TM m n) (q : Fin m) (xs : List (Fin n))
    (h : xs.all (M.loops .R q) = true) (L R : List (Fin n)) :
    run M xs.length (.running q (Tape.atR L (xs ++ R))) =
      .running q (Tape.atR (xs.reverse.map (M.write q) ++ L) R) := by
  induction xs generalizing L with
  | nil => rfl
  | cons a xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    show run M xs.length (step M (.running q (Tape.atR L (a :: (xs ++ R))))) = _
    rw [step_atR_right M (TM.trans_of_loops h.1), ih h.2]
    simp

/-- A sweep to the left across `xs`. -/
theorem run_sweepL (M : TM m n) (q : Fin m) (xs : List (Fin n))
    (h : xs.all (M.loops .L q) = true) (L R : List (Fin n)) :
    run M xs.length (.running q (Tape.atL (xs ++ L) R)) =
      .running q (Tape.atL L (xs.reverse.map (M.write q) ++ R)) := by
  induction xs generalizing R with
  | nil => rfl
  | cons a xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    show run M xs.length (step M (.running q (Tape.atL (a :: (xs ++ L)) R))) = _
    rw [step_atL_left M (TM.trans_of_loops h.1), ih h.2]
    simp

/-! ## Reachability -/

/-- `c'` is reached from `c` in some number of steps, possibly none. -/
def Reaches (M : TM m n) (c c' : Config m n) : Prop := ∃ k, run M k c = c'

namespace Reaches

variable {M : TM m n} {c c₁ c₂ c' : Config m n}

theorem refl (M : TM m n) (c : Config m n) : Reaches M c c := ⟨0, rfl⟩

theorem of_eq (h : c = c') : Reaches M c c' := h ▸ refl M c

theorem trans (h₁ : Reaches M c c₁) (h₂ : Reaches M c₁ c') : Reaches M c c' := by
  obtain ⟨a, rfl⟩ := h₁
  obtain ⟨b, rfl⟩ := h₂
  exact ⟨a + b, run_add M a b c⟩

theorem of_step (h : step M c = c') : Reaches M c c' := ⟨1, h⟩

/-- Reaching a halted configuration is halting. -/
theorem halts (h : Reaches M c c') (h' : c'.isHalted = true) : Halts M c := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k, h'⟩

/-- Halting after a chain is halting. -/
theorem halts_of (h : Reaches M c c') (h' : Halts M c') : Halts M c := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, hb⟩ := h'
  exact ⟨a + b, by rw [run_add]; exact hb⟩

/-- A first step followed by a chain is a positive number of steps. -/
theorem iter_pos (h₁ : step M c = c₁) (h₂ : Reaches M c₁ c') :
    ∃ k, 0 < k ∧ iter (step M) k c = c' := by
  obtain ⟨k, rfl⟩ := h₂
  refine ⟨k + 1, Nat.succ_pos k, ?_⟩
  rw [← run_eq_iter, ← h₁]
  rfl

/-- A chain that ends somewhere else is a positive number of steps. -/
theorem iter_pos_of_ne (h : Reaches M c c') (hne : c ≠ c') :
    ∃ k, 0 < k ∧ iter (step M) k c = c' := by
  obtain ⟨k, rfl⟩ := h
  cases k with
  | zero => exact absurd rfl hne
  | succ k => exact ⟨k + 1, Nat.succ_pos k, (run_eq_iter M (k + 1) c).symm⟩

theorem atR_right (M : TM m n) {q q' : Fin m} {a w : Fin n}
    (h : M.trans q a = .step w .R q') (L R : List (Fin n)) :
    Reaches M (.running q (Tape.atR L (a :: R))) (.running q' (Tape.atR (w :: L) R)) :=
  of_step (step_atR_right M h L R)

theorem atR_left (M : TM m n) {q q' : Fin m} {a w : Fin n}
    (h : M.trans q a = .step w .L q') (L R : List (Fin n)) :
    Reaches M (.running q (Tape.atR L (a :: R))) (.running q' (Tape.atL L (w :: R))) :=
  of_step (step_atR_left M h L R)

theorem atR_nil_left (M : TM m n) {q q' : Fin m} {w : Fin n}
    (h : M.trans q (blank n) = .step w .L q') (L : List (Fin n)) :
    Reaches M (.running q (Tape.atR L [])) (.running q' (Tape.atL L [w])) :=
  of_step (step_atR_nil_left M h L)

theorem atL_left (M : TM m n) {q q' : Fin m} {a w : Fin n}
    (h : M.trans q a = .step w .L q') (L R : List (Fin n)) :
    Reaches M (.running q (Tape.atL (a :: L) R)) (.running q' (Tape.atL L (w :: R))) :=
  of_step (step_atL_left M h L R)

theorem atL_right (M : TM m n) {q q' : Fin m} {a w : Fin n}
    (h : M.trans q a = .step w .R q') (L R : List (Fin n)) :
    Reaches M (.running q (Tape.atL (a :: L) R)) (.running q' (Tape.atR (w :: L) R)) :=
  of_step (step_atL_right M h L R)

theorem sweepR (M : TM m n) (q : Fin m) (xs : List (Fin n))
    (h : xs.all (M.loops .R q) = true) (L R : List (Fin n)) :
    Reaches M (.running q (Tape.atR L (xs ++ R)))
      (.running q (Tape.atR (xs.reverse.map (M.write q) ++ L) R)) :=
  ⟨_, run_sweepR M q xs h L R⟩

theorem sweepL (M : TM m n) (q : Fin m) (xs : List (Fin n))
    (h : xs.all (M.loops .L q) = true) (L R : List (Fin n)) :
    Reaches M (.running q (Tape.atL (xs ++ L) R))
      (.running q (Tape.atL L (xs.reverse.map (M.write q) ++ R))) :=
  ⟨_, run_sweepL M q xs h L R⟩

end Reaches

/-! ## Lists that satisfy a boolean test -/

section All

variable {α β : Type}

theorem all_imp {p q : α → Bool} {xs : List α} (h : xs.all p = true)
    (hpq : ∀ a, p a = true → q a = true) : xs.all q = true := by
  rw [List.all_eq_true] at h ⊢
  exact fun a ha => hpq a (h a ha)

theorem all_map_of {p : α → Bool} {q : β → Bool} {f : α → β} {xs : List α}
    (h : xs.all p = true) (hpq : ∀ a, p a = true → q (f a) = true) :
    (xs.map f).all q = true := by
  rw [List.all_map]
  exact all_imp h hpq

theorem all_append_of {p : α → Bool} {xs ys : List α} (hx : xs.all p = true)
    (hy : ys.all p = true) : (xs ++ ys).all p = true := by
  rw [List.all_append, hx, hy]
  rfl

theorem all_cons_of {p : α → Bool} {a : α} {xs : List α} (ha : p a = true)
    (hx : xs.all p = true) : (a :: xs).all p = true := by
  rw [List.all_cons, ha, hx]
  rfl

theorem all_reverse_of {p : α → Bool} {xs : List α} (hx : xs.all p = true) :
    xs.reverse.all p = true := by
  rw [List.all_reverse]
  exact hx

theorem all_replicate_of {p : α → Bool} {a : α} (ha : p a = true) (k : Nat) :
    (List.replicate k a).all p = true := by
  rw [List.all_eq_true]
  intro x hx
  rw [(List.mem_replicate.mp hx).2]
  exact ha

theorem map_congr_of_all {p : α → Bool} {f g : α → β} {xs : List α} (h : xs.all p = true)
    (hfg : ∀ a, p a = true → f a = g a) : xs.map f = xs.map g := by
  rw [List.all_eq_true] at h
  exact List.map_congr_left fun a ha => hfg a (h a ha)

theorem map_eq_self_of_all {p : α → Bool} {f : α → α} {xs : List α} (h : xs.all p = true)
    (hf : ∀ a, p a = true → f a = a) : xs.map f = xs := by
  rw [map_congr_of_all h hf, List.map_id']

/-- A copy of the repeated element moves to the front of its run. -/
theorem replicate_append_cons (k : Nat) (a : α) (l : List α) :
    List.replicate k a ++ a :: l = a :: (List.replicate k a ++ l) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, ih, List.cons_append]

end All

end Utmost
