import Utmost.Halting

/-!
# Blanks written out at the far end of a tape

A `Tape` stores its two half-tapes as lists, and the cells beyond a list are
blank. So one tape has many terms: `[1]` and `[1, 0, 0]` are the same right
half-tape. A statement about every tape, such as `MachineDecidedBy`, speaks
of all of them, while an argument about what a machine does is easiest on the
term with nothing written out.

`Tape.Same t t'` says that `t` and `t'` hold the same cells. The machine
cannot tell such tapes apart (`step_same`, `run_same`), so one halts exactly
when the other does (`haltsFrom_congr`). `sameCells_append_replicate` is the
usual way to produce the relation: blanks appended at the far end change
nothing.
-/

namespace Utmost

variable {m n : Nat} [NeZero n]

/-- Two half-tapes hold the same cells: they agree at every distance from the
    head, reading blank beyond the end of a list. -/
def SameCells (l l' : List (Fin n)) : Prop :=
  ∀ i, l.getD i (blank n) = l'.getD i (blank n)

theorem SameCells.refl (l : List (Fin n)) : SameCells l l := fun _ => rfl

theorem SameCells.symm {l l' : List (Fin n)} (h : SameCells l l') : SameCells l' l :=
  fun i => (h i).symm

theorem SameCells.trans {l l' l'' : List (Fin n)} (h : SameCells l l') (h' : SameCells l' l'') :
    SameCells l l'' :=
  fun i => (h i).trans (h' i)

theorem SameCells.cons (x : Fin n) {l l' : List (Fin n)} (h : SameCells l l') :
    SameCells (x :: l) (x :: l') := by
  intro i
  cases i with
  | zero => rfl
  | succ i => exact h i

omit [NeZero n] in
private theorem getD_tail (l : List (Fin n)) (i : Nat) (d : Fin n) :
    l.tail.getD i d = l.getD (i + 1) d := by
  cases l <;> rfl

omit [NeZero n] in
private theorem headD_eq_getD (l : List (Fin n)) (d : Fin n) : l.headD d = l.getD 0 d := by
  cases l <;> rfl

theorem SameCells.tail {l l' : List (Fin n)} (h : SameCells l l') : SameCells l.tail l'.tail := by
  intro i
  rw [getD_tail, getD_tail]
  exact h (i + 1)

theorem SameCells.headD {l l' : List (Fin n)} (h : SameCells l l') :
    l.headD (blank n) = l'.headD (blank n) := by
  rw [headD_eq_getD, headD_eq_getD]
  exact h 0

/-- A blank next to the head of a blank half-tape leaves it blank. -/
theorem SameCells.blank_cons {l : List (Fin n)} (h : SameCells l []) :
    SameCells (blank n :: l) [] := by
  intro i
  cases i with
  | zero => rfl
  | succ i => exact h i

/-- Blanks at the far end of a list are the cells that were there already. -/
theorem sameCells_append_replicate (l : List (Fin n)) (k : Nat) :
    SameCells (l ++ List.replicate k (blank n)) l := by
  induction l with
  | nil =>
    intro i
    show (List.replicate k (blank n)).getD i (blank n) = blank n
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i
  | cons x xs ih => exact ih.cons x

namespace Tape

/-- Two tapes hold the same cells. -/
def Same (t t' : Tape n) : Prop :=
  t.head = t'.head ∧ SameCells t.left t'.left ∧ SameCells t.right t'.right

theorem Same.refl (t : Tape n) : Same t t := ⟨rfl, SameCells.refl _, SameCells.refl _⟩

theorem Same.symm {t t' : Tape n} (h : Same t t') : Same t' t :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem moveLeft_eq (t : Tape n) :
    t.moveLeft = ⟨t.left.tail, t.left.headD (Utmost.blank n), t.head :: t.right⟩ := by
  cases t with
  | mk l h r => cases l <;> rfl

theorem moveRight_eq (t : Tape n) :
    t.moveRight = ⟨t.head :: t.left, t.right.headD (Utmost.blank n), t.right.tail⟩ := by
  cases t with
  | mk l h r => cases r <;> rfl

/-- Writing the same symbol and moving the same way keeps two tapes the same. -/
theorem Same.move {t t' : Tape n} (h : Same t t') (w : Fin n) (d : Dir) :
    Same (Tape.move d { t with head := w }) (Tape.move d { t' with head := w }) := by
  obtain ⟨_, hl, hr⟩ := h
  cases d with
  | L =>
    show Same (Tape.moveLeft _) (Tape.moveLeft _)
    rw [moveLeft_eq, moveLeft_eq]
    exact ⟨hl.headD, hl.tail, hr.cons w⟩
  | R =>
    show Same (Tape.moveRight _) (Tape.moveRight _)
    rw [moveRight_eq, moveRight_eq]
    exact ⟨hr.headD, hl.cons w, hr.tail⟩

end Tape

/-- Two configurations the machine cannot tell apart: both halted, or both
    running in one state on tapes that hold the same cells. -/
def Config.Same : Config m n → Config m n → Prop
  | .halted _, .halted _ => True
  | .running q t, .running q' t' => q = q' ∧ t.Same t'
  | _, _ => False

theorem Config.Same.symm {c c' : Config m n} (h : Config.Same c c') : Config.Same c' c := by
  cases c <;> cases c'
  · trivial
  · exact h
  · exact h
  · exact ⟨h.1.symm, h.2.symm⟩

theorem Config.Same.isHalted {c c' : Config m n} (h : Config.Same c c') :
    c.isHalted = c'.isHalted := by
  cases c <;> cases c'
  · rfl
  · exact h.elim
  · exact h.elim
  · rfl

theorem step_same (M : TM m n) {c c' : Config m n} (h : Config.Same c c') :
    Config.Same (step M c) (step M c') := by
  cases c with
  | halted t =>
    cases c' with
    | halted t' => trivial
    | running q' t' => exact h.elim
  | running q t =>
    cases c' with
    | halted t' => exact h.elim
    | running q' t' =>
      obtain ⟨rfl, ht⟩ := h
      show Config.Same
        (match M.trans q t.head with
          | .halt => .halted t
          | .step w d q' => .running q' (Tape.move d { t with head := w }))
        (match M.trans q t'.head with
          | .halt => .halted t'
          | .step w d q' => .running q' (Tape.move d { t' with head := w }))
      rw [← ht.1]
      cases M.trans q t.head with
      | halt => trivial
      | step w d q' => exact ⟨rfl, ht.move w d⟩

theorem run_same (M : TM m n) (k : Nat) {c c' : Config m n} (h : Config.Same c c') :
    Config.Same (run M k c) (run M k c') := by
  induction k generalizing c c' with
  | zero => exact h
  | succ k ih => exact ih (step_same M h)

/-- Configurations the machine cannot tell apart halt together. -/
theorem halts_congr (M : TM m n) {c c' : Config m n} (h : Config.Same c c') :
    Halts M c ↔ Halts M c' := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (run_same M k h).isHalted ▸ hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, (run_same M k h).isHalted.symm ▸ hk⟩

/-- Halting does not depend on which blanks of the tape are written out. -/
theorem haltsFrom_congr (M : TM m n) (q : Fin m) {t t' : Tape n} (h : t.Same t') :
    HaltsFrom M q t ↔ HaltsFrom M q t' :=
  halts_congr M (c := .running q t) (c' := .running q t') ⟨rfl, h⟩

end Utmost
