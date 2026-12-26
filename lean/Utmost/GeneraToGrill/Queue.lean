import Utmost.GrillTag

/-!
# Grill Tag: reading a block of the queue

The queue of Grill Tag is first-in first-out and the pointer moves on by one
at every step, whatever the bit. So the run that a bit will be read at is
fixed when the bit is appended: the bit at index `i` of the word of a
configuration with pointer `p` is read at `p + i`. Two things follow, for any
program.

- `iter_block`: reading a block `u` in front of `v` appends `out u p`, a
  string that depends on `u` and the pointer only.
- `drain`: a configuration is *dead* when every one of its word will be read
  at a run of 0. A dead configuration stays dead and its word empties.
-/

namespace Utmost.GeneraToGrill

open GrillTag

/-- `n` zeros. -/
def zeros (n : Nat) : List Bool := List.replicate n false

@[simp] theorem length_zeros (n : Nat) : (zeros n).length = n := List.length_replicate ..

theorem zeros_succ (n : Nat) : zeros (n + 1) = false :: zeros n := rfl

/-! ## What a block appends -/

/-- What reading the bits `u` appends, the first of them read at the pointer
    `p`. -/
def out (runs : List Nat) : List Bool → Nat → List Bool
  | [], _ => []
  | b :: u, p => (if b then grill (runAt runs p) else []) ++ out runs u (p + 1)

theorem out_append (runs : List Nat) (u v : List Bool) (p : Nat) :
    out runs (u ++ v) p = out runs u p ++ out runs v (p + u.length) := by
  induction u generalizing p with
  | nil => rfl
  | cons b u ih =>
    simp only [List.cons_append, out, ih, List.length_cons, List.append_assoc]
    rw [show p + 1 + u.length = p + (u.length + 1) by omega]

/-- Reading the block `u` in front of `v`: `u` is gone, what it appends is
    behind `v`, and the pointer has moved on by the length of `u`. -/
theorem iter_block (runs : List Nat) (u v : List Bool) (p : Nat) :
    iter (GrillTag.step runs) u.length ⟨u ++ v, p⟩ = ⟨v ++ out runs u p, p + u.length⟩ := by
  induction u generalizing v p with
  | nil => simp [iter, out]
  | cons b u ih =>
    show iter (GrillTag.step runs) u.length (GrillTag.step runs ⟨b :: (u ++ v), p⟩) = _
    cases b with
    | false =>
      show iter (GrillTag.step runs) u.length ⟨u ++ v, p + 1⟩ = _
      rw [ih]
      simp only [out, List.length_cons, GrillTag.Config.mk.injEq]
      exact ⟨by simp, by omega⟩
    | true =>
      show iter (GrillTag.step runs) u.length ⟨(u ++ v) ++ grill (runAt runs p), p + 1⟩ = _
      rw [List.append_assoc, ih]
      simp only [out, List.length_cons, GrillTag.Config.mk.injEq]
      exact ⟨by simp, by omega⟩

/-- Reading a whole word. -/
theorem iter_word (runs : List Nat) (u : List Bool) (p : Nat) :
    iter (GrillTag.step runs) u.length ⟨u, p⟩ = ⟨out runs u p, p + u.length⟩ := by
  have h := iter_block runs u [] p
  rwa [List.append_nil, List.nil_append] at h

theorem out_zeros (runs : List Nat) (n p : Nat) : out runs (zeros n) p = [] := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [zeros_succ]; exact ih (p + 1)

/-- A grill all of whose ones are read at runs of 0 appends one zero for
    each. -/
theorem out_grill_dead (runs : List Nat) (n p : Nat)
    (h : ∀ i, i < n → runAt runs (p + 2 * i + 1) = 0) : out runs (grill n) p = zeros n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have h0 : runAt runs (p + 1) = 0 := h 0 (by omega)
    have ih' : out runs (grill n) (p + 1 + 1) = zeros n := by
      apply ih
      intro i hi
      have := h (i + 1) (by omega)
      rwa [show p + 2 * (i + 1) + 1 = p + 1 + 1 + 2 * i + 1 by omega] at this
    show [] ++ (grill (runAt runs (p + 1)) ++ out runs (grill n) (p + 1 + 1)) = _
    rw [h0, ih']
    rfl

theorem out_grill3 (runs : List Nat) (p : Nat) :
    out runs (grill 3) p =
      grill (runAt runs (p + 1)) ++ grill (runAt runs (p + 3)) ++ grill (runAt runs (p + 5)) := by
  show grill (runAt runs (p + 1)) ++ (grill (runAt runs (p + 3)) ++
    (grill (runAt runs (p + 5)) ++ [])) = _
  simp only [List.append_nil, List.append_assoc]

theorem out_grill7 (runs : List Nat) (p : Nat) :
    out runs (grill 7) p =
      grill (runAt runs (p + 1)) ++ grill (runAt runs (p + 3)) ++ grill (runAt runs (p + 5)) ++
        grill (runAt runs (p + 7)) ++ grill (runAt runs (p + 9)) ++
        grill (runAt runs (p + 11)) ++ grill (runAt runs (p + 13)) := by
  show grill (runAt runs (p + 1)) ++ (grill (runAt runs (p + 3)) ++
    (grill (runAt runs (p + 5)) ++ (grill (runAt runs (p + 7)) ++
    (grill (runAt runs (p + 9)) ++ (grill (runAt runs (p + 11)) ++
    (grill (runAt runs (p + 13)) ++ [])))))) = _
  simp only [List.append_nil, List.append_assoc]

/-! ## Dead configurations -/

/-- Every one of the word `u`, the first bit of which is read at the pointer
    `p`, is read at a run of 0. -/
def Dead (runs : List Nat) : List Bool → Nat → Prop
  | [], _ => True
  | b :: u, p => (b = true → runAt runs p = 0) ∧ Dead runs u (p + 1)

theorem dead_append (runs : List Nat) (u v : List Bool) (p : Nat) :
    Dead runs (u ++ v) p ↔ Dead runs u p ∧ Dead runs v (p + u.length) := by
  induction u generalizing p with
  | nil => simp [Dead]
  | cons b u ih =>
    simp only [List.cons_append, Dead, ih, List.length_cons, and_assoc]
    rw [show p + 1 + u.length = p + (u.length + 1) by omega]

theorem dead_zeros (runs : List Nat) (n p : Nat) : Dead runs (zeros n) p := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih => exact ⟨nofun, ih (p + 1)⟩

theorem dead_grill (runs : List Nat) (n p : Nat)
    (h : ∀ i, i < n → runAt runs (p + 2 * i + 1) = 0) : Dead runs (grill n) p := by
  induction n generalizing p with
  | zero => exact ⟨nofun, trivial⟩
  | succ n ih =>
    refine ⟨nofun, fun _ => h 0 (by omega), ih (p + 1 + 1) ?_⟩
    intro i hi
    have := h (i + 1) (by omega)
    rwa [show p + 2 * (i + 1) + 1 = p + 1 + 1 + 2 * i + 1 by omega] at this

/-- Three for a one and one for a zero: a step on a dead configuration takes
    a zero off, or turns a one into a zero at the back. -/
def weight : List Bool → Nat
  | [] => 0
  | b :: u => (if b then 3 else 1) + weight u

theorem weight_append (u v : List Bool) : weight (u ++ v) = weight u + weight v := by
  induction u with
  | nil => simp [weight]
  | cons b u ih => simp only [List.cons_append, weight, ih]; omega

/-- A dead configuration empties its word. -/
theorem drain (runs : List Nat) (w : List Bool) (p : Nat) (hd : Dead runs w p) :
    ∃ T, (iter (GrillTag.step runs) T ⟨w, p⟩).word = [] := by
  suffices h : ∀ n (w : List Bool) (p : Nat), weight w ≤ n → Dead runs w p →
      ∃ T, (iter (GrillTag.step runs) T ⟨w, p⟩).word = [] from h _ w p (Nat.le_refl _) hd
  intro n
  induction n with
  | zero =>
    intro w p hw _
    cases w with
    | nil => exact ⟨0, rfl⟩
    | cons b u => cases b <;> simp [weight] at hw
  | succ n ih =>
    intro w p hw hd
    cases w with
    | nil => exact ⟨0, rfl⟩
    | cons b u =>
      cases b with
      | false =>
        have hw' : weight u ≤ n := by
          simp [weight] at hw
          omega
        obtain ⟨T, hT⟩ := ih u (p + 1) hw' hd.2
        exact ⟨T + 1, hT⟩
      | true =>
        have h0 : runAt runs p = 0 := hd.1 rfl
        have hw' : weight (u ++ [false]) ≤ n := by
          rw [weight_append]
          simp [weight] at hw ⊢
          omega
        have hd' : Dead runs (u ++ [false]) (p + 1) :=
          (dead_append runs u [false] (p + 1)).2 ⟨hd.2, nofun, trivial⟩
        obtain ⟨T, hT⟩ := ih (u ++ [false]) (p + 1) hw' hd'
        refine ⟨T + 1, ?_⟩
        show (iter (GrillTag.step runs) T ⟨u ++ grill (runAt runs p), p + 1⟩).word = []
        rw [h0]
        exact hT

/-- The empty word stays empty. -/
theorem word_nil_iter (runs : List Nat) (n : Nat) (c : GrillTag.Config) (h : c.word = []) :
    (iter (GrillTag.step runs) n c).word = [] := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih =>
    apply ih
    obtain ⟨w, p⟩ := c
    cases w with
    | nil => rfl
    | cons b u => exact absurd h (List.cons_ne_nil b u)

/-- A word that is empty after `j` steps is empty after any more. -/
theorem word_nil_of_le (runs : List Nat) {j n : Nat} (hjn : j ≤ n) (c : GrillTag.Config)
    (h : (iter (GrillTag.step runs) j c).word = []) : (iter (GrillTag.step runs) n c).word = [] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjn
  rw [iter_add]
  exact word_nil_iter runs d _ h

end Utmost.GeneraToGrill
