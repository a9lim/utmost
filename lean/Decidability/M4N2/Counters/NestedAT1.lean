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

/-! ## The potential

neon's `M = Σ* 1 0 0 1 (0 0 1 1 | 0 0 0 0 0 1)*` and `Φ(L) = |L| + φ₀(L) + b(L)`, read from the
near end. -/

/-- Membership in `M`. -/
def inM : List Bool → Bool
  | true :: false :: false :: true :: _ => true
  | true :: true :: false :: false :: x => inM x
  | true :: false :: false :: false :: false :: false :: x => inM x
  | _ => false

/-- `Q X`: `X 0 0 1 ∈ M`, i.e. `X` ends in `1` or `X ∈ M 0 0 0`. -/
abbrev Q (w : List Bool) : Bool := inM (true :: false :: false :: w)

/-- Sub-lemma 3 (neon): an image of a word that does not end in `1 0` is not in `M`. -/
theorem Run.notM {k : Nat} {w w' : List Bool} (h : Run k w (some w')) :
    (∀ x, zs k ++ w ≠ false :: true :: x) → inM w' = false := by
  generalize ho : some w' = o at h
  induction h generalizing w' with
  | zero _ ih => intro hw; exact ih ho (by rwa [zs_succ])
  | turn k v =>
    cases ho; intro hw
    match k, hw with
    | 0, _ => rfl
    | 1, hw => exact absurd rfl (hw (true :: v))
    | 2, _ => rfl
    | k + 3, _ =>
      show inM (true :: true :: true :: (os k ++ _)) = false
      simp [inM]
  | @tok k y y₁ y₂ h₁ _ _ ih₂ =>
    cases ho; intro hw
    match k, hw with
    | 0, _ => rfl
    | 1, hw => exact absurd rfl (hw _)
    | 2, _ =>
      show inM (true :: true :: false :: false :: y₂) = false
      simp only [inM]
      obtain ⟨j, p, rfl⟩ := h₁.shape
      exact ih₂ rfl (fun x hx => not_ten hx)
    | k + 3, _ =>
      show inM (true :: true :: true :: (os k ++ _)) = false
      simp [inM]
  | _ => cases ho

/-- `Q` of an image followed by `0 0` fails. -/
theorem Q_img {j : Nat} {p : List Bool} :
    Q (false :: false :: (os j ++ false :: false :: p)) = false := by
  cases j <;> simp [List.replicate_succ, inM]

/-- The Unified Pop Lemma (neon), in this form: `Q (F (F Y)) → Q Y`. -/
theorem Run.pop {k : Nat} {w w' : List Bool} (h : Run k w (some w')) :
    ∀ w'', Run 0 w' (some w'') → Q w'' = true → Q (zs k ++ w) = true := by
  generalize ho : some w' = o at h
  induction h generalizing w' with
  | zero _ ih => intro w'' h' hq; rw [← zs_succ]; exact ih ho w'' h' hq
  | turn k v =>
    cases ho
    intro w'' h' hq
    match k, h' with
    | 0, _ => simp [inM]
    | 1, h' =>
      change Run 0 (true :: false :: false :: false :: v) (some w'') at h'
      cases h' with
      | tok _ h₂ =>
        obtain ⟨j, p, rfl⟩ := h₂.shape
        have hq' : Q (false :: false :: (os j ++ false :: false :: p)) = true := hq
        rw [Q_img] at hq'; cases hq'
    | 2, h' =>
      change Run 0 (true :: true :: false :: false :: false :: v) (some w'') at h'
      cases h'; simp [Q, os, inM] at hq
    | 3, h' =>
      change Run 0 (true :: true :: true :: false :: false :: false :: v) (some w'') at h'
      cases h'
      simp only [Q, zs, os, List.replicate, List.nil_append, List.cons_append, inM] at hq ⊢
      rcases v with _ | ⟨_ | _, _ | ⟨_ | _, v⟩⟩ <;> simp [inM] at hq ⊢ <;> exact hq
    | k + 4, h' =>
      change Run 0 (true :: true :: (os (k + 2) ++ false :: false :: false :: v)) (some w'') at h'
      cases h'
      cases k <;> simp [Q, os, List.replicate_succ, inM] at hq
  | @tok k y y₁ y₂ h₁ h₂ ih₁ _ =>
    cases ho
    intro w'' h' hq
    match k, h' with
    | 0, _ => simp [inM]
    | 1, h' =>
      change Run 0 (true :: false :: false :: y₂) (some w'') at h'
      cases h' with
      | tok _ h₂' =>
        obtain ⟨j, p, rfl⟩ := h₂'.shape
        have hq' : Q (false :: false :: (os j ++ false :: false :: p)) = true := hq
        rw [Q_img] at hq'; cases hq'
    | 2, h' =>
      change Run 0 (true :: true :: false :: false :: y₂) (some w'') at h'
      cases h'; simp [Q, os, inM] at hq
    | 3, h' =>
      change Run 0 (true :: true :: true :: false :: false :: y₂) (some w'') at h'
      cases h'
      simp only [Q, zs, os, List.replicate, List.nil_append, List.cons_append, inM] at hq ⊢
      exact ih₁ rfl y₂ h₂ hq
    | 4, h' =>
      change Run 0 (true :: true :: true :: true :: false :: false :: y₂) (some w'') at h'
      cases h'
      simp only [Q, os, List.replicate, List.nil_append, inM] at hq
      obtain ⟨j, p, rfl⟩ := h₁.shape
      rw [h₂.notM (fun x hx => not_ten hx)] at hq; cases hq
    | k + 5, h' =>
      change Run 0 (true :: true :: (os (k + 3) ++ false :: false :: y₂)) (some w'') at h'
      cases h'
      simp [Q, os, List.replicate_succ, inM] at hq
  | _ => cases ho

theorem run_some_inv {k : Nat} {w y : List Bool} (h : Run k w (some y)) :
    (∃ j v, zs k ++ w = zs j ++ true :: true :: v ∧ y = os j ++ false :: false :: false :: v) ∨
    (∃ j u u₁ u₂, zs k ++ w = zs j ++ true :: false :: false :: u ∧ Run 0 u (some u₁) ∧
      Run 0 u₁ (some u₂) ∧ y = os j ++ false :: false :: u₂) := by
  generalize ho : some y = o at h
  induction h generalizing y with
  | zero _ ih => rw [← zs_succ]; exact ih ho
  | turn k v => cases ho; exact .inl ⟨k, v, rfl, rfl⟩
  | tok h₁ h₂ => cases ho; exact .inr ⟨_, _, _, _, rfl, h₁, h₂, rfl⟩
  | _ => cases ho

/-- The last cells: `0` for `0 0 0` (or fewer cells, all blank), `1` for a `1`, `2` for `1 0`
    or `1 0 0`. -/
def φ₀ : List Bool → Nat
  | true :: _ => 1
  | false :: true :: _ => 2
  | false :: false :: true :: _ => 2
  | _ => 0

def inM0 : List Bool → Bool
  | false :: x => inM x
  | _ => false

def inM5 : List Bool → Bool
  | false :: false :: false :: false :: false :: x => inM x
  | _ => false

/-- `b(L)`: `2` on `M ∪ M 0 ∪ M 0 0 0 0 0`. -/
def bb (w : List Bool) : Nat := 2 * (inM w || inM0 w || inM5 w).toNat

/-- neon's potential. -/
def Φ (w : List Bool) : Nat := w.length + φ₀ w + bb w

theorem Φ_le (w : List Bool) : w.length ≤ Φ w ∧ Φ w ≤ w.length + 4 := by
  have h1 : φ₀ w ≤ 2 := by
    rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, w⟩⟩⟩ <;> simp [φ₀]
  have h2 : bb w ≤ 2 := by unfold bb; cases (inM w || inM0 w || inM5 w) <;> simp
  unfold Φ; exact ⟨by omega, by omega⟩

/-! ## The four rewrites

At the far end (here the near end) of a frontier word, `0 0 1 0 0 0 → ε`, `0 0 1 1 1 → ε`,
`1 1 0 0 0 → 0` and `1 1 1 1 → 0` keep the outcome. -/

/-- No rewrite applies. -/
def isRed : List Bool → Bool
  | false :: false :: false :: true :: false :: false :: _ => false
  | true :: true :: true :: false :: false :: _ => false
  | false :: false :: false :: true :: true :: _ => false
  | true :: true :: true :: true :: _ => false
  | _ => true

/-- Apply the rewrites until none applies. -/
def reduce : List Bool → List Bool
  | false :: false :: false :: true :: false :: false :: x => reduce x
  | true :: true :: true :: false :: false :: x => reduce x
  | false :: false :: false :: true :: true :: x => reduce (false :: x)
  | true :: true :: true :: true :: x => reduce (false :: x)
  | x => x
termination_by x => x.length

theorem reduce_isRed (x : List Bool) : isRed (reduce x) = true := by
  induction x using reduce.induct with
  | case1 x ih => simpa [reduce] using ih
  | case2 x ih => simpa [reduce] using ih
  | case3 x ih => simpa [reduce] using ih
  | case4 x ih => simpa [reduce] using ih
  | case5 x h1 h2 h3 h4 =>
    rw [reduce]
    · unfold isRed; split <;> simp_all
    all_goals simp_all

theorem reduce_length (x : List Bool) : (reduce x).length ≤ x.length := by
  induction x using reduce.induct with
  | case1 x ih => simp [reduce]; omega
  | case2 x ih => simp [reduce]; omega
  | case3 x ih => simp [reduce]; simp at ih; omega
  | case4 x ih => simp [reduce]; simp at ih; omega
  | case5 x h1 h2 h3 h4 => rw [reduce]; all_goals simp_all

theorem vN_le_append {K : Nat} (p x : List Bool) (h : p.length + x.length ≤ K) :
    vN K x ≤ vN K (p ++ x) := by
  rw [vN_append K p x h]; omega

theorem vN_false {K : Nat} (x : List Bool) (h : x.length + 1 ≤ K) :
    vN K (false :: x) = vN K x := by
  rw [show false :: x = [false] ++ x from rfl, vN_append K [false] x (by simp; omega)]
  simp [le]

theorem vN_reduce {K : Nat} (x : List Bool) (h : x.length ≤ K) : vN K (reduce x) ≤ vN K x := by
  induction x using reduce.induct with
  | case1 x ih =>
    simp only [reduce]; simp at h
    have := vN_le_append [false, false, false, true, false, false] x (K := K) (by simp; omega)
    have := ih (by omega); exact Nat.le_trans this ‹_›
  | case2 x ih =>
    simp only [reduce]; simp at h
    have := vN_le_append [true, true, true, false, false] x (K := K) (by simp; omega)
    have := ih (by omega); exact Nat.le_trans this ‹_›
  | case3 x ih =>
    simp only [reduce]; simp at h
    have := vN_le_append [false, false, false, true, true] x (K := K) (by simp; omega)
    have := ih (by simp; omega)
    rw [vN_false x (by omega)] at this; exact Nat.le_trans this ‹_›
  | case4 x ih =>
    simp only [reduce]; simp at h
    have := vN_le_append [true, true, true, true] x (K := K) (by simp; omega)
    have := ih (by simp; omega)
    rw [vN_false x (by omega)] at this; exact Nat.le_trans this ‹_›
  | case5 x h1 h2 h3 h4 => rw [reduce]; all_goals simp_all

theorem toNat_le_of_imp {a b : Bool} (h : a = true → b = true) : a.toNat ≤ b.toNat := by
  cases a <;> cases b <;> simp_all

/-- Theorem 1 (neon): on a reduced word that has a next one, the potential of the reduced next
    word is no larger. -/
theorem phi_le {W y : List Bool} (hr : isRed W = true) (h : Run 0 W (some y)) :
    Φ (reduce y) ≤ Φ W := by
  rcases run_some_inv h with ⟨k, v, hW, rfl⟩ | ⟨k, u, u₁, u₂, hW, h₁, h₂, rfl⟩
  · change W = _ at hW
    subst hW
    match k, hr with
    | 0, hr =>
      rcases v with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, v⟩⟩⟩ <;>
        simp [zs, List.replicate, isRed] at hr <;> simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] <;> omega
    | 1, _ =>
      rcases v with _ | ⟨_ | _, _ | ⟨_ | _, v⟩⟩ <;>
        simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] <;> omega
    | 2, _ => simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] <;> omega
    | 3, hr => simp [zs, List.replicate, isRed] at hr
    | 4, _ =>
      rcases v with _ | ⟨_ | _, v⟩ <;> simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] <;>
        have := Bool.toNat_le (inM v) <;> omega
    | 5, _ =>
      rcases v with _ | ⟨_ | _, _ | ⟨_ | _, v⟩⟩ <;>
        simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] <;> omega
    | 6, _ => simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] <;> omega
    | k + 7, _ =>
      show Φ (reduce (true :: true :: true :: true :: true :: true :: true ::
        (os k ++ false :: false :: false :: v))) ≤
        Φ (false :: false :: false :: false :: false :: false :: false ::
        (zs k ++ true :: true :: v))
      simp [os, zs, reduce, Φ, φ₀, bb, inM, inM0, inM5] <;> omega
  · change W = _ at hW
    subst hW
    have l₁ := h₁.length
    have l₂ := h₂.length
    simp only [Nat.zero_add] at l₁ l₂
    have hpop : (inM (true :: false :: false :: u₂)).toNat ≤
        (inM (true :: false :: false :: u)).toNat := toNat_le_of_imp (h₁.pop u₂ h₂)
    have hM : inM u₂ = false := by
      obtain ⟨j, p, rfl⟩ := h₁.shape
      exact h₂.notM (fun x hx => not_ten hx)
    match k, hr with
    | 0, _ =>
      obtain ⟨j, p, rfl⟩ := h₂.shape
      rcases j with _ | j
      · rcases p with _ | ⟨_ | _, p⟩ <;>
          simp only [inM, os, List.replicate, List.nil_append, Bool.toNat_false] at hpop <;>
          simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] at l₂ ⊢ <;> omega
      · simp only [inM, os, List.replicate, List.cons_append, Bool.toNat_true] at hpop
        simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] at l₂ ⊢; omega
    | 1, _ => simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] <;> omega
    | 2, _ => simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5, hM] <;> omega
    | 3, hr => simp [zs, List.replicate, isRed] at hr
    | 4, _ =>
      obtain ⟨j, p, rfl⟩ := h₂.shape
      rcases j with _ | _ | j
      · rcases p with _ | ⟨_ | _, p⟩ <;> simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] at l₂ ⊢ <;>
          have := Bool.toNat_le (inM p) <;> have := Bool.toNat_le (inM (true :: p)) <;> omega
      · have e : reduce (os 4 ++ false :: false :: (os 1 ++ false :: false :: p)) = reduce p := by
          simp [os, List.replicate, reduce]
        rw [e]
        have hb := (Φ_le (reduce p)).2
        have hl := reduce_length p
        have hW : Φ (zs 4 ++ true :: false :: false :: u) = u.length + 7 := by
          simp [zs, List.replicate, Φ, φ₀, bb, inM, inM0, inM5]
        simp at l₂; omega
      · have e : reduce (os 4 ++ false :: false :: (os (j + 2) ++ false :: false :: p)) =
            reduce (false :: (os j ++ false :: false :: p)) := by
          simp [os, List.replicate, reduce]
        rw [e]
        have hb := (Φ_le (reduce (false :: (os j ++ false :: false :: p)))).2
        have hl := reduce_length (false :: (os j ++ false :: false :: p))
        have hW : Φ (zs 4 ++ true :: false :: false :: u) = u.length + 7 := by
          simp [zs, List.replicate, Φ, φ₀, bb, inM, inM0, inM5]
        simp at l₂ hl; omega
    | 5, _ => simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5] <;> omega
    | 6, _ => simp [os, zs, List.replicate, reduce, Φ, φ₀, bb, inM, inM0, inM5, hM] <;> omega
    | k + 7, _ =>
      show Φ (reduce (true :: true :: true :: true :: true :: true :: true ::
        (os k ++ false :: false :: u₂))) ≤
        Φ (false :: false :: false :: false :: false :: false :: false ::
        (zs k ++ true :: false :: false :: u))
      simp [os, zs, reduce, Φ, φ₀, bb, inM, inM0, inM5] <;> omega

/-! ## No infinite run of frontier words -/

/-- `R w' w`: `w'` is the frontier word after `w`. -/
def R (w' w : List Bool) : Prop := Run 0 w (some w')

/-- Two steps of `R`. -/
def R2 (w'' w : List Bool) : Prop := ∃ w', R w' w ∧ R w'' w'

theorem acc_R2 {w : List Bool} (h : Acc R w) : Acc R2 w ∧ ∀ w', R w' w → Acc R2 w' := by
  induction h with
  | intro w _ ih =>
    exact ⟨⟨_, fun w'' ⟨w', h₁, h₂⟩ => (ih w' h₁).2 w'' h₂⟩, fun w' h₁ => (ih w' h₁).1⟩

/-- `u 0 0 1 1 1` goes to `u 0 0 1 0 0 0`. -/
theorem acc_c {x : List Bool} (h : Acc R (false :: false :: false :: true :: false :: false :: x)) :
    Acc R (true :: true :: true :: false :: false :: x) :=
  ⟨_, fun w' hw' => by
    change Run 0 (true :: true :: true :: false :: false :: x) (some w') at hw'
    cases hw'
    exact h⟩

/-- `u 0 0 1 0 0 0` runs as `u` does, two of `u`'s steps to two of its own
    (`F(u 0 0 1 0 0 0) = F(F(u)) 0 0 1 1 1`). -/
theorem acc_d {u : List Bool} (h : Acc R u) :
    Acc R (false :: false :: false :: true :: false :: false :: u) := by
  have h2 := (acc_R2 h).1
  clear h
  induction h2 with
  | intro u _ ih =>
    refine ⟨_, fun w' hw' => ?_⟩
    change Run 0 (false :: false :: false :: true :: false :: false :: u) (some w') at hw'
    cases hw' with | zero hw' =>
    cases hw' with | zero hw' =>
    cases hw' with | zero hw' =>
    cases hw' with | tok h₁ h₂ =>
    exact acc_c (ih _ ⟨_, h₁, h₂⟩)

/-- `u 1 1 0 0 0` goes to `u 0 0 0 1 1 1`, which runs as `u 0`. -/
theorem acc_e {u : List Bool} (h : Acc R (false :: u)) :
    Acc R (false :: false :: false :: true :: true :: u) :=
  ⟨_, fun w' hw' => by
    change Run 0 (false :: false :: false :: true :: true :: u) (some w') at hw'
    cases hw' with | zero hw' =>
    cases hw' with | zero hw' =>
    cases hw' with | zero hw' =>
    cases hw'
    exact acc_c (acc_d h)⟩

/-- `u 1 1 1 1` goes to `u 1 1 0 0 0`, which runs as `u 0`. -/
theorem acc_f {u : List Bool} (h : Acc R (false :: u)) : Acc R (true :: true :: true :: true :: u) :=
  ⟨_, fun w' hw' => by
    change Run 0 (true :: true :: true :: true :: u) (some w') at hw'
    cases hw'
    exact acc_e h⟩

/-- Corollary 1 (neon): a word runs as its reduced form. -/
theorem acc_reduce (x : List Bool) (h : Acc R (reduce x)) : Acc R x := by
  induction x using reduce.induct with
  | case1 x ih => exact acc_d (ih (by simpa only [reduce] using h))
  | case2 x ih => exact acc_c (acc_d (ih (by simpa only [reduce] using h)))
  | case3 x ih => exact acc_e (ih (by simpa only [reduce] using h))
  | case4 x ih => exact acc_f (ih (by simpa only [reduce] using h))
  | case5 x h1 h2 h3 h4 =>
    have e : reduce x = x := by rw [reduce]; all_goals simp_all
    rwa [e] at h

/-- Theorem 2 (neon): from a reduced word of potential at most `N`, the reduced next words keep
    the potential at most `N` and fall in the value padded to `N + 1` cells. -/
theorem acc_of_red (N : Nat) :
    ∀ n w, isRed w = true → Φ w ≤ N → vN (N + 1) w < n → Acc R w := by
  intro n
  induction n with
  | zero => intro _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro w hr hΦ hv
    refine ⟨_, fun y hy => ?_⟩
    have hl := Run.length hy
    have hw := (Φ_le w).1
    have hd := Run.desc hy (N + 1) (by omega)
    have h1 := phi_le hr hy
    have h2 := vN_reduce (K := N + 1) y (by omega)
    have h3 := (Φ_le (reduce y)).1
    simp only [zs, List.replicate_zero, List.nil_append] at hd
    exact acc_reduce y (ih _ (reduce_isRed y) (by omega) (by omega))

/-- No frontier word starts an infinite run. -/
theorem acc_all (w : List Bool) : Acc R w :=
  acc_reduce w (acc_of_red _ _ (reduce w) (reduce_isRed w) (Nat.le_refl _) (Nat.lt_succ_self _))

end Decidability.M4N2.Counters.NestedAT1
