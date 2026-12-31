import Decidability.M4N2.Gliders.Scan.Decided

/-!
# Where unbounded recursive calls can come from

A result in D exceeds its input length only on a word consisting
of pairs of ones. From these returns we get a simple set of seeds.
Close them under crossing a scan result, with any number of extra
zeros on the left. Totality on that family alone suffices.
-/

namespace Decidability.M4N2.Gliders.Scan

open Utmost

variable {p : Kind} {w x y : Word} {k : Nat} {a : Out}

@[simp] theorem length_put (i k x) : (put i k x).length = k + x.length := by
  induction k with
  | zero => simp [put]
  | succ k ih => simp [put, ih]; omega

@[simp] theorem length_pair (p x) : (pair p x).length = x.length + 2 := by cases p <;> rfl

@[simp] theorem length_chunk (k w) : (chunk k w).length = w.length + k + 2 := by
  simp [chunk]; omega

theorem put_add (i m n x) : put i (m+n) x = put i m (put i n x) := by
  induction m with
  | zero => simp [put]
  | succ m ih => rw [Nat.succ_add, put, ih, put]

/-- Results beyond the length estimate can be generated starting at
a return from the implicit blank. -/
inductive Beyond (p : Kind) : Word → Prop where
  | seed (k n) : Beyond p (put I k (pair p (put O (2*n) [I])))
  | next {x y : Word} {a : Out} (k) :
      Beyond p x → Eval p x a → cross p k a = .a y → Beyond p y

theorem Beyond.ones (s : Beyond p x) (m) : Beyond p (put I m x) := by
  cases s with
  | seed k n => rw [← put_add]; exact .seed _ _
  | next k h t e =>
    apply Beyond.next (m+k) h t
    rename_i a
    cases a <;> simp [cross] at e ⊢ <;> subst_vars <;> rw [put_add]

/-- D returns keep the input length, except on reaching the blank. -/
theorem d_bound (t : Eval p w (.d x)) :
    x.length ≤ w.length ∨ ∃ n, x = put O (2*n) [I] := by
  generalize e : Out.d x = o at t
  induction t generalizing x with
  | blank => cases e; exact .inr ⟨0, rfl⟩
  | zero w => cases e; exact .inl (by simp)
  | last | wall | long | done => contradiction
  | back k h ih =>
    cases k with
    | succ k => contradiction
    | zero =>
      cases e
      rcases ih rfl with l | ⟨n, rfl⟩
      · left; simp; omega
      · right
        refine ⟨n+1, ?_⟩
        rw [Nat.mul_succ]
        rfl
  | again k h u ih iu =>
    rename_i a
    cases a <;> contradiction

theorem cross_d_bound (k) (t : Eval p w (.d x)) :
    (put I k (pair p x)).length ≤ w.length + k + 2 ∨ Beyond p (put I k (pair p x)) := by
  rcases d_bound t with l | ⟨n, rfl⟩
  · left; simp; omega
  · exact .inr (.seed _ _)

/-- An A return grows by at most one cell unless it belongs to Beyond. -/
theorem a_bound (t : Eval p w (.a x)) : x.length ≤ w.length+1 ∨ Beyond p x := by
  generalize e : Out.a x = o at t
  induction t generalizing x with
  | blank | zero | last | wall | long | done => contradiction
  | back k t _ =>
    cases k with
    | zero => contradiction
    | succ k =>
      cases e
      rcases d_bound t with l | ⟨n, rfl⟩
      · left; simp; omega
      · right
        have h := Beyond.seed (p := p) k (n+1)
        rw [Nat.mul_succ] at h
        exact h
  | again k h u ih iu =>
    rcases ih rfl with l | b
    · rename_i a
      cases a with
      | done => contradiction
      | d x =>
        cases e
        rcases cross_d_bound k u with r | b
        · left; rw [length_chunk]; omega
        · exact .inr b
      | a x =>
        cases e
        rcases iu rfl with r | b
        · left; simp; omega
        · right
          have t := b.ones (k+1)
          rw [put, ← put_end] at t
          exact t
    · exact .inr (.next _ b u e.symm)

def BeyondTotal (p : Kind) := ∀ w, Beyond p w → ∃ a, Eval p w a

theorem total_of_beyond (h : BeyondTotal p) : Total p := by
  intro w
  generalize e : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n ih =>
    match w with
    | [] => exact ⟨_, .blank⟩
    | i :: w =>
      rcases bit i with rfl | rfl
      · exact ⟨_, .zero w⟩
      rcases split w with ⟨k, rfl⟩ | ⟨k, v, rfl⟩
      · exact ⟨_, .last k⟩
      change (chunk k v).length = n at e
      rw [length_chunk] at e
      obtain ⟨a, t⟩ := ih v.length (by omega) v rfl
      cases a with
      | done => exact ⟨_, .done k t⟩
      | d _ => exact ⟨_, .back k t⟩
      | a x =>
        have u : ∃ a, Eval p x a := by
          rcases a_bound t with l | b
          · exact ih x.length (by omega) x rfl
          · exact h x b
        obtain ⟨_, r⟩ := u
        exact ⟨_, .again k t r⟩

theorem decided_of_beyond (h : BeyondTotal p) :
    MachineDecidedBy (TM.ofCode 4 2 (code p)) (decider (total_of_beyond h)) :=
  code_decided _

end Decidability.M4N2.Gliders.Scan
