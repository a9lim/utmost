import Utmost.Exempt
import Utmost.Cell

namespace Decidability.M4N2.Counters.NestedAT1

/-- `omega` handles implications and negated conjunctions among its facts classically; this
rewrites them decidably first, keeping the proofs free of `Classical.choice`. -/
local macro "omega_d" : tactic => `(tactic| (
  try (apply Decidable.byContradiction; intro)
  try simp only [Decidable.imp_iff_not_or, not_or, Decidable.not_and_iff_not_or_not,
    Decidable.not_not, Decidable.not_imp_iff_and_not, not_true_eq_false, not_false_eq_true,
    and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or] at *
  all_goals omega))

/-! ## The rule on frontier words

Words are left half-tapes, nearest cell first, over `Bool` (`true` is `1`). -/

/-- `k` blanks. -/
abbrev zs (k : Nat) : List Bool := List.replicate k false

/-- `k` ones. -/
abbrev os (k : Nat) : List Bool := List.replicate k true

theorem zs_succ (k : Nat) (w : List Bool) : zs (k + 1) ++ w = zs k ++ false :: w := by
  simp [List.replicate_succ']

/-- `Run k w o`: from the word `zs k ++ w` at the right frontier, the next frontier word is `w'`
(`o = some w'`), or the machine halts or closes first (`o = none`). In tape order, with the
trailing blanks `0^k`: `v 1 1 0^k ↦ v 0 0 0 1^k`, and `Y 0 0 1 0^k ↦ F(F(Y)) 0 0 1^k`. -/
inductive Run : Nat → List Bool → Option (List Bool) → Prop
  | zero {k : Nat} {w : List Bool} {o : Option (List Bool)} :
      Run (k + 1) w o → Run k (false :: w) o
  | turn (k : Nat) (v : List Bool) :
      Run k (true :: true :: v) (some (os k ++ false :: false :: false :: v))
  | tok {k : Nat} {y y₁ y₂ : List Bool} : Run 0 y (some y₁) → Run 0 y₁ (some y₂) →
      Run k (true :: false :: false :: y) (some (os k ++ false :: false :: y₂))
  | tokS {k : Nat} {y : List Bool} : Run 0 y none → Run k (true :: false :: false :: y) none
  | tokS' {k : Nat} {y y₁ : List Bool} : Run 0 y (some y₁) → Run 0 y₁ none →
      Run k (true :: false :: false :: y) none
  | halt (k : Nat) (v : List Bool) : Run k (true :: false :: true :: v) none
  | close0 (k : Nat) : Run k [] none
  | close1 (k : Nat) : Run k [true] none
  | close2 (k : Nat) : Run k [true, false] none

theorem Run.det {k : Nat} {w : List Bool} {o₁ o₂ : Option (List Bool)}
    (h₁ : Run k w o₁) (h₂ : Run k w o₂) : o₁ = o₂ := by
  induction h₁ generalizing o₂ with
  | zero _ ih => cases h₂; exact ih ‹_›
  | turn => cases h₂; rfl
  | tok _ _ ih₁ ih₂ =>
    cases h₂ with
    | tok h₁' h₂' => cases ih₁ h₁'; cases ih₂ h₂'; rfl
    | tokS h => cases ih₁ h
    | tokS' h₁' h₂' => cases ih₁ h₁'; cases ih₂ h₂'
  | tokS _ ih =>
    cases h₂ with
    | tok h₁' _ => cases ih h₁'
    | tokS => rfl
    | tokS' => rfl
  | tokS' _ _ ih₁ ih₂ =>
    cases h₂ with
    | tok h₁' h₂' => cases ih₁ h₁'; cases ih₂ h₂'
    | tokS h => cases ih₁ h
    | tokS' => rfl
  | halt => cases h₂; rfl
  | close0 => cases h₂; rfl
  | close1 => cases h₂; rfl
  | close2 => cases h₂; rfl

theorem run_of_zs : ∀ (j : Nat) {k : Nat} {w : List Bool} {o : Option (List Bool)},
    Run (k + j) w o → Run k (zs j ++ w) o
  | 0, _, _, _, h => h
  | j + 1, k, _, _, h =>
    .zero (run_of_zs j (k := k + 1) (by rw [show k + 1 + j = k + (j + 1) by omega]; exact h))

theorem zs_of_run : ∀ (j : Nat) {k : Nat} {w : List Bool} {o : Option (List Bool)},
    Run k (zs j ++ w) o → Run (k + j) w o
  | 0, _, _, _, h => h
  | j + 1, k, w, o, h => by
    change Run k (false :: (zs j ++ w)) o at h
    cases h with
    | zero h =>
      have := zs_of_run j h
      rwa [show k + 1 + j = k + (j + 1) by omega] at this

theorem Run.length {k : Nat} {w w' : List Bool} (h : Run k w (some w')) :
    w'.length = k + w.length + 1 := by
  generalize ho : some w' = o at h
  induction h generalizing w' with
  | zero _ ih => have := ih ho; simp; omega
  | turn k v => cases ho; simp; omega
  | tok _ _ ih₁ ih₂ => cases ho; have := ih₁ rfl; have := ih₂ rfl; simp at *; omega
  | _ => cases ho

/-- Every image ends in `0 0 1^j`. -/
theorem Run.shape {k : Nat} {w w' : List Bool} (h : Run k w (some w')) :
    ∃ j p, w' = os j ++ false :: false :: p := by
  generalize ho : some w' = o at h
  induction h generalizing w' with
  | zero _ ih => exact ih ho
  | turn k v => cases ho; exact ⟨k, false :: v, rfl⟩
  | tok => cases ho; exact ⟨_, _, rfl⟩
  | _ => cases ho

/-- An image never ends in `1 0`. -/
theorem not_ten {j : Nat} {p x : List Bool} : os j ++ false :: false :: p ≠ false :: true :: x := by
  cases j <;> simp [List.replicate_succ]

/-! ## The padded value

`vN K w` reads `w` as a binary number, its far cell the high bit, padded with blanks to `K`
cells: the tape's word compared lexicographically. Each image is below its word. -/

/-- Little-endian value. -/
def le : List Bool → Nat
  | [] => 0
  | b :: w => b.toNat + 2 * le w

/-- The value padded to `K` cells. -/
def vN (K : Nat) (w : List Bool) : Nat := 2 ^ (K - w.length) * le w

theorem le_append (a b : List Bool) : le (a ++ b) = le a + 2 ^ a.length * le b := by
  induction a with
  | nil => simp [le]
  | cons x a ih =>
    simp only [List.cons_append, le, ih, List.length_cons, Nat.pow_succ, Nat.mul_add]
    rw [Nat.mul_comm (2 ^ a.length) 2, Nat.mul_assoc]
    omega

theorem le_lt (w : List Bool) : le w < 2 ^ w.length := by
  induction w with
  | nil => simp [le]
  | cons x w ih =>
    simp only [le, List.length_cons, Nat.pow_succ]
    cases x <;> simp <;> omega

theorem le_zs (k : Nat) : le (zs k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, le, ih]

theorem le_os (k : Nat) : le (os k) + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show le (true :: os k) + 1 = 2 ^ (k + 1)
    simp only [le, Nat.pow_succ]
    simp; omega

theorem vN_append (K : Nat) (p x : List Bool) (h : p.length + x.length ≤ K) :
    vN K (p ++ x) = 2 ^ (K - p.length - x.length) * le p + vN K x := by
  unfold vN
  rw [le_append, List.length_append, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add,
    Nat.sub_sub, show K - (p.length + x.length) + p.length = K - x.length by omega]

theorem mul_lt_pow {X k e f : Nat} (hX : X < 2 ^ k) (he : e + k ≤ f) : 2 ^ e * X < 2 ^ f :=
  calc 2 ^ e * X < 2 ^ e * 2 ^ k := Nat.mul_lt_mul_of_pos_left hX (Nat.two_pow_pos e)
    _ = 2 ^ (e + k) := (Nat.pow_add 2 e k).symm
    _ ≤ 2 ^ f := Nat.pow_le_pow_right (by decide) he

theorem pow_le_mul {Y i e f : Nat} (hY : 2 ^ i ≤ Y) (he : f ≤ e + i) : 2 ^ f ≤ 2 ^ e * Y :=
  calc 2 ^ f ≤ 2 ^ (e + i) := Nat.pow_le_pow_right (by decide) he
    _ = 2 ^ e * 2 ^ i := Nat.pow_add 2 e i
    _ ≤ 2 ^ e * Y := Nat.mul_le_mul_left _ hY

/-- A word falls when a prefix (the tape's far end) falls below `2^j` while the old prefix was at
least `2^i`, and the rest does not grow. -/
theorem vN_lt_core {K i j : Nat} {p p' x x' : List Bool}
    (hl : p.length + x.length ≤ K) (hl' : p'.length + x'.length ≤ K)
    (hp' : le p' < 2 ^ j) (hp : 2 ^ i ≤ le p)
    (he : K - p'.length - x'.length + j ≤ K - p.length - x.length + i)
    (hx : vN K x' ≤ vN K x) : vN K (p' ++ x') < vN K (p ++ x) := by
  rw [vN_append K p x hl, vN_append K p' x' hl']
  have h1 := mul_lt_pow (e := K - p'.length - x'.length) hp' (Nat.le_refl _)
  have h2 := pow_le_mul hp he
  omega

theorem le_zs_append (k : Nat) (x : List Bool) : le (zs k ++ x) = 2 ^ k * le x := by
  rw [le_append, le_zs]; simp

theorem le_os_append (k : Nat) (x : List Bool) (hx : le x = 0) : le (os k ++ x) < 2 ^ k := by
  rw [le_append, hx]; have := le_os k; simp; omega

theorem Run.desc {k : Nat} {w w' : List Bool} (h : Run k w (some w')) :
    ∀ K, w'.length ≤ K → vN K w' < vN K (zs k ++ w) := by
  generalize ho : some w' = o at h
  induction h generalizing w' with
  | zero _ ih => intro K hK; rw [← zs_succ]; exact ih ho K hK
  | turn k v =>
    cases ho
    intro K hK
    simp only [List.length_append, List.length_replicate, List.length_cons] at hK
    rw [show os k ++ false :: false :: false :: v = (os k ++ zs 3) ++ v by
        rw [List.append_assoc]; rfl,
      show zs k ++ true :: true :: v = (zs k ++ [true, true]) ++ v by simp]
    refine vN_lt_core (i := k) (j := k) (by simp; omega) (by simp; omega)
      (le_os_append k _ (le_zs 3)) ?_ (by simp; omega) (Nat.le_refl _)
    rw [le_zs_append]; simp [le]; omega
  | @tok k y y₁ y₂ h₁ h₂ ih₁ ih₂ =>
    cases ho
    intro K hK
    have l₁ := h₁.length
    have l₂ := h₂.length
    simp only [List.length_append, List.length_replicate, List.length_cons] at hK
    have d₁ := ih₁ rfl K (by omega)
    have d₂ := ih₂ rfl K (by omega)
    simp only [zs, List.replicate_zero, List.nil_append] at d₁ d₂
    rw [show os k ++ false :: false :: y₂ = (os k ++ zs 2) ++ y₂ by rw [List.append_assoc]; rfl,
      show zs k ++ true :: false :: false :: y = (zs k ++ [true, false, false]) ++ y by simp]
    refine vN_lt_core (i := k) (j := k) (by simp; omega) (by simp; omega)
      (le_os_append k _ (le_zs 2)) ?_ (by simp; omega) (by omega)
    rw [le_zs_append]; simp [le]
  | _ => cases ho

theorem vN_lt_tok (K k : Nat) (y : List Bool)
    (h : (zs k ++ true :: false :: false :: y).length ≤ K) :
    vN K y < vN K (zs k ++ true :: false :: false :: y) := by
  rw [show zs k ++ true :: false :: false :: y = (zs k ++ [true, false, false]) ++ y by simp,
    vN_append _ _ _ (by simp at h ⊢; omega)]
  have : 0 < 2 ^ (K - (zs k ++ [true, false, false]).length - y.length) *
      le (zs k ++ [true, false, false]) :=
    Nat.mul_pos (Nat.two_pow_pos _) (by rw [le_zs_append]; simp [le]; exact Nat.two_pow_pos k)
  omega

theorem run_total_aux (K : Nat) :
    ∀ n k w, (zs k ++ w).length ≤ K → vN K (zs k ++ w) < n → ∃ o, Run k w o := by
  intro n
  induction n with
  | zero => intro _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro k w
    induction w generalizing k with
    | nil => intro _ _; exact ⟨_, .close0 k⟩
    | cons b w ihw =>
      intro hl hv
      cases b with
      | false =>
        rw [← zs_succ] at hl hv
        obtain ⟨o, h⟩ := ihw (k + 1) hl hv
        exact ⟨o, .zero h⟩
      | true =>
        match w, hl, hv with
        | [], _, _ => exact ⟨_, .close1 k⟩
        | true :: v, _, _ => exact ⟨_, .turn k v⟩
        | false :: [], _, _ => exact ⟨_, .close2 k⟩
        | false :: true :: v, _, _ => exact ⟨_, .halt k v⟩
        | false :: false :: y, hl, hv =>
          have hy := vN_lt_tok K k y hl
          simp only [List.length_append, List.length_replicate, List.length_cons] at hl
          obtain ⟨o₁, h₁⟩ := ih 0 y (by simp; omega) (by simp; omega)
          match o₁, h₁ with
          | none, h₁ => exact ⟨_, .tokS h₁⟩
          | some y₁, h₁ =>
            have hl₁ := h₁.length
            have hd₁ := h₁.desc K (by omega)
            simp only [zs, List.replicate_zero, List.nil_append] at hd₁
            obtain ⟨o₂, h₂⟩ := ih 0 y₁ (by simp; omega) (by simp; omega)
            match o₂, h₂ with
            | none, h₂ => exact ⟨_, .tokS' h₁ h₂⟩
            | some _, h₂ => exact ⟨_, .tok h₁ h₂⟩

/-- Every frontier word halts, closes or has a next one. -/
theorem run_total (w : List Bool) : ∃ o, Run 0 w o :=
  run_total_aux w.length (vN w.length w + 1) 0 w (by simp) (by simp)

end Decidability.M4N2.Counters.NestedAT1
