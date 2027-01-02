import Decidability.M4N2.Gliders.T19M7.Tiles.M7Recursive
import Decidability.M4N2.Gliders.T19M7.Tiles.M7Fib

/-!
# Arithmetic for the M7 tiles

All floors are computed by natural-number square roots. The proofs
of the rounding identities use only integer arithmetic.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Tiles.Golden

open Utmost Val

/-- Integer square root. Divide by four to remove two input bits per call. -/
def root (n : Nat) : Nat :=
  if _ : n = 0 then 0 else
    let x := 2*root (n/4)
    if (x+1)*(x+1) ≤ n then x+1 else x
termination_by n
decreasing_by omega

theorem root_spec (n : Nat) :
    root n * root n ≤ n ∧ n < (root n+1)*(root n+1) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [root]
    by_cases hn : n = 0
    · rw [dif_pos hn,hn]; decide
    · rw [dif_neg hn]
      have h := ih (n/4) (by omega)
      dsimp
      by_cases g : (2 * root (n/4) + 1)*(2 * root (n/4) + 1) ≤ n
      · rw [if_pos g]
        simp only [Nat.two_mul,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at *
        constructor <;> omega
      · rw [if_neg g]
        simp only [Nat.two_mul,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at *
        constructor <;> omega

/-- Floor of n times the golden ratio. -/
def phi (n : Nat) := (n + root (5*n*n))/2
def Z (n : Nat) := phi n + 1
def A (n : Nat) := phi (n+1)
def B (n : Nat) := A n + n+1

variable {n x y : Nat}

theorem stronger (n : Nat) : 3*n ≤ 2*phi n+1 ∧ phi n ≤ 2*n := by
  have a := (root_spec (5*n*n)).1
  have b := (root_spec (5*n*n)).2
  let t := root (5*n*n)
  have g : n+n ≤ t := by
    apply Nat.le_of_not_gt
    intro h
    have := Nat.mul_self_le_mul_self (show t+1 ≤ n+n by omega)
    change 5*n*n < (t+1)*(t+1) at b
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc,Nat.one_mul,Nat.mul_one] at *
    omega
  have d : t ≤ 3*n := by
    apply Nat.le_of_not_gt
    intro h
    have := Nat.mul_self_le_mul_self (show (n+n+n)+1 ≤ t by omega)
    change t*t ≤ 5*n*n at a
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc,Nat.one_mul,Nat.mul_one] at *
    omega
  unfold phi
  constructor <;> omega

theorem shape (n : Nat) : n ≤ phi n ∧ phi n ≤ 2*n := by
  have := stronger n
  constructor <;> omega

theorem no_equal (n : Nat) (p : 0 < n) (x : Nat) : x*x ≠ n*n+n*x := by
  induction n using Nat.strongRecOn generalizing x with
  | _ n ih =>
    intro h
    have a : n < x := by
      apply Nat.lt_of_not_ge
      intro g
      have z := Nat.mul_le_mul_right x g
      have := Nat.mul_pos p p
      omega
    let y := x-n
    have e : x = n+y := by omega
    have t : n*n = y*y+n*y := by
      rw [e] at h
      simp only [Nat.mul_add,Nat.mul_comm] at h
      omega
    have g : y < n := by
      apply Nat.lt_of_not_ge
      intro g
      have z := Nat.mul_le_mul_left n g
      have := Nat.mul_pos (show 0 < y by omega) (show 0 < y by omega)
      omega
    exact ih y g (by omega) n (by rw [Nat.mul_comm y n]; exact t)

def Fits (k r : Nat) := r*r < k*k+k*r ∧ k*k+k*(r+1) < (r+1)*(r+1)

theorem fits (p : 0 < n) : Fits n (phi n) := by
  let t := root (5*n*n)
  have a : t*t ≤ 5*n*n := (root_spec _).1
  have b : 5*n*n < (t+1)*(t+1) := (root_spec _).2
  let m := phi n
  have g : n ≤ m := (shape n).1
  have u : m = (n+t)/2 := rfl
  let w := m-n
  have e : m = n+w := by omega
  have l := Nat.mul_self_le_mul_self (show n+2*w ≤ t by omega)
  have v := Nat.mul_self_le_mul_self (show t+1 ≤ n+2*(w+1) by omega)
  have q := no_equal n p (n+w)
  change Fits n m
  rw [e]
  unfold Fits
  rw [Nat.mul_assoc] at a b
  simp only [Nat.two_mul,Nat.mul_add,Nat.mul_comm,Nat.one_mul, Nat.mul_one] at l v q b ⊢
  constructor <;> omega

theorem above {a b k : Nat} (l : k ≤ a) (h : k*k+k*a < a*a)
    (g : a ≤ b) : k*k+k*b < b*b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le g
  have t := Nat.mul_le_mul_right d l
  have f := Nat.mul_le_mul_right (a+d) g
  rw [Nat.mul_add k,← Nat.add_assoc]
  apply Nat.lt_of_lt_of_le _ f
  rw [Nat.mul_add]
  omega

theorem phi_eq (p : 0 < n) (l : n ≤ x+1) (h : Fits n x) : phi n = x := by
  have g := fits p
  have m := (shape n).1
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro h'
    exact Nat.lt_asymm g.1 (above l h.2 h')
  · apply Nat.le_of_not_gt
    intro h'
    exact Nat.lt_asymm h.1 (above (by omega) g.2 h')

theorem A_bounds (n : Nat) : n+1 ≤ A n ∧ A n ≤ 2*(n+1) := shape (n+1)

theorem basics (n : Nat) :
    A (A n) = B n + 1 ∧ A (B n) = B n + A n + 1 ∧
    Z (A n) = B n ∧ Z (B n) = A (B n) := by
  have hn : n ≠ 0 ∨ A n = 1 := by
    by_cases h : n = 0
    · subst n; exact .inr (phi_eq (by decide) (by decide) (by unfold Fits; decide))
    exact .inl h
  obtain ⟨lo,hi⟩ := A_bounds n
  have h : Fits (n+1) (A n) := fits (by omega)
  have f : phi (A n + 1) = B n + 1 := by
    apply phi_eq (by omega) (by unfold B; omega)
    unfold Fits at *
    unfold B
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm,Nat.one_mul,Nat.mul_one] at h ⊢
    constructor <;> omega
  have g : phi (B n + 1) = B n + A n + 1 := by
    apply phi_eq (by unfold B; omega) (by omega)
    unfold Fits at *
    unfold B
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm,Nat.one_mul,Nat.mul_one] at h ⊢
    constructor <;> omega
  have a : phi (A n) = A n + n := by
    clear f g
    apply phi_eq (by omega) (by omega)
    unfold Fits at *
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm,Nat.one_mul,Nat.mul_one] at h ⊢
    constructor <;> omega
  have b : phi (B n) = B n + A n := by
    apply phi_eq (by unfold B; omega) (by omega)
    unfold Fits at *
    unfold B
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm,Nat.one_mul,Nat.mul_one] at h ⊢
    constructor <;> omega
  exact ⟨f,g,congrArg (· + 1) a,(congrArg (· + 1) b).trans g.symm⟩

theorem A0 : A 0 = 1 := phi_eq (by decide) (by decide) (by unfold Fits; decide)
theorem Z0 : Z 0 = 1 := by unfold Z; have := shape 0; omega
theorem Zs (n : Nat) : Z (n+1) = A n + 1 := rfl
theorem AA (n : Nat) : A (A n) = B n + 1 := (basics n).1
theorem AB (n : Nat) : A (B n) = B n + A n + 1 := (basics n).2.1
theorem ZA (n : Nat) : Z (A n) = B n := (basics n).2.2.1
theorem ZB (n : Nat) : Z (B n) = A (B n) := (basics n).2.2.2
theorem ZZ (n : Nat) : Z (Z n) = Z n+n+1 := by
  cases n with
  | zero => rw [Z0,Zs 0,A0]
  | succ n => rw [Zs,Zs,AA]; unfold B; omega

theorem Z_lower (n : Nat) : n < Z n := Nat.lt_succ_of_le (shape n).1

theorem steps (n : Nat) : Z n < Z (n+1) ∧ Z (n+1) ≤ Z n+2 := by
  by_cases hn : n = 0
  · subst n; rw [Z0,Zs,A0]; decide
  have g := fits (show 0 < n by omega)
  have f := fits (show 0 < n+1 by omega)
  have m := stronger n
  unfold Z
  constructor
  · apply Nat.lt_of_not_ge
    intro h
    have d := (shape (n+1)).1
    have a := above (b := phi n + 1) (by omega) f.2 (by omega)
    have l := g.1
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm,Nat.one_mul,Nat.mul_one] at a l
    omega
  · apply Nat.le_of_not_gt
    intro h
    have t : (n+1)*(n+1)+(n+1)*(phi n + 3) < (phi n + 3)*(phi n + 3) := by
      have u := g.2
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm,Nat.one_mul,Nat.mul_one] at u ⊢
      omega
    exact Nat.lt_asymm f.1 (above (by omega) t (by omega))

theorem Z_incr (p : x < y) : Z x < Z y := by
  induction y with
  | zero => omega
  | succ y ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ p) with rfl | l
    · exact (steps x).1
    · exact Nat.lt_trans (ih l) (steps y).1

theorem step_A (n : Nat) : Z (A n+1) = Z (A n)+2 := by rw [Zs,AA,ZA]
theorem step_B (n : Nat) : Z (B n+1) = Z (B n)+1 := by rw [Zs,ZB]
theorem B_A (n : Nat) : B (A n) = A (B n)+1 := by
  rw [AB]
  unfold B
  rw [AA]; unfold B; omega

def Nested (n : Nat) := Z (n+1) - Z (n-1) = 4

theorem simpleB (n : Nat) : ¬Nested (B n) := by
  have e := steps (B n-1)
  have g : B n ≥ 1 := by unfold B; omega
  rw [Nat.sub_add_cancel g] at e
  unfold Nested
  rw [step_B]
  omega

theorem simpleAA (n : Nat) : ¬Nested (A (A n)) := by
  unfold Nested
  rw [step_A,AA,step_B,Nat.add_sub_cancel]
  omega

theorem nestAB (n : Nat) : Nested (A (B n)) := by
  have g : A (B n) = Z (Z (A n)) := by rw [ZA,ZB]
  obtain ⟨k,e⟩ : ∃ k, A n = k+1 := by
    have := A_bounds n
    exact ⟨A n-1,by omega⟩
  have h : A (B n) = A (A k)+1 := by rw [g,ZZ,e,Zs,AA]; unfold B; omega
  unfold Nested
  rw [step_A,h,Nat.add_sub_cancel,step_A]
  omega

theorem downAB (n : Nat) : 2*A (B n)-Z (A (B n)) = A n := by
  rw [ZA,show B (B n) = A (B n)+B n+1 from rfl,AB]
  omega

def V : Word → Nat
  | [] => 0
  | i :: x => if i = P then B (V x) else A (V x)

def code : Val → Nat
  | halt => 0
  | d x => A (V x)
  | c x => B (V x)

def liftZ (n : Nat) := if n = 0 then 0 else Z n

variable {u v : Val} {w : Word} {m a b : Nat}

theorem VR (x : Word) : V (R :: x) = A (V x) := rfl
theorem VP (x : Word) : V (P :: x) = B (V x) := rfl

theorem liftZ_pos (h : 0 < n) : liftZ n = Z n := if_neg (by omega)

theorem posA (n : Nat) : 0 < A n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ n) (A_bounds n).1

theorem ltB (n : Nat) : 1 < B n := by
  have := posA n
  unfold B; omega

theorem zero_iff (v : Val) : code v = 0 ↔ v = halt := by
  cases v with
  | halt => simp [code]
  | c x => have := ltB (V x); simp [code]; omega
  | d x => have := posA (V x); simp [code]; omega

theorem code_turn (v : Val) : code (turn v) = liftZ (code v) := by
  cases v with
  | halt => rfl
  | c x =>
    change A (B (V x)) = liftZ (B (V x))
    rw [liftZ_pos (Nat.lt_trans (by decide) (ltB _)),ZB]
  | d x =>
    change B (V x) = liftZ (A (V x))
    rw [liftZ_pos (posA _),ZA]

theorem code_carry (x : Word) : code (carry x) = V x+1 := by
  induction x with
  | nil => exact A0
  | cons i x ih =>
    rcases bitRP i with rfl | rfl
    · change code (turn (carry x)) = A (V x)+1
      rw [code_turn,ih,liftZ_pos (Nat.zero_lt_succ _),Zs]
    · exact AA (V x)

def data : Val → Word
  | halt => []
  | c x => P :: x
  | d x => R :: x

theorem data_code (v : Val) : V (data v) = code v := by cases v <;> rfl

theorem cover (n : Nat) : ∃ w, V w = n := by
  induction n with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    obtain ⟨x,rfl⟩ := ih
    exact ⟨_,(data_code _).trans (code_carry x)⟩

theorem V_unique (p q : Word) (e : V p = V q) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons i y =>
      have := posA (V y); have := ltB (V y)
      rcases bitRP i with rfl | rfl <;> simp only [VR,VP,show V [] = 0 from rfl] at e <;> omega
  | cons i x ih =>
    cases q with
    | nil =>
      have := posA (V x); have := ltB (V x)
      rcases bitRP i with rfl | rfl <;> simp only [VR,VP,show V [] = 0 from rfl] at e <;> omega
    | cons j y =>
      have l : A (V x) = A (V y) → V x = V y := by
        intro a
        have := ZA (V x); rw [a,ZA] at this
        unfold B at this; omega
      have g : B (V x) = B (V y) → V x = V y := by
        intro b
        have := AB (V x); rw [b,AB] at this
        apply l; omega
      rcases bitRP i with rfl | rfl <;> rcases bitRP j with rfl | rfl
      · exact congrArg (R :: ·) (ih _ (l e))
      · change A (V x) = B (V y) at e
        have := step_A (V x); rw [e,step_B] at this; omega
      · change B (V x) = A (V y) at e
        have := step_A (V y); rw [← e,step_B] at this; omega
      · exact congrArg (P :: ·) (ih _ (g e))

theorem nested_iff : (1 < n ∧ Nested n) ↔ ∃ k, n = A (B k) := by
  constructor
  · rintro ⟨l,h⟩
    obtain ⟨w,rfl⟩ := cover n
    cases w with
    | nil => exact False.elim ((by decide : ¬ 1 < 0) l)
    | cons i x =>
      rcases bitRP i with rfl | rfl
      · cases x with
        | nil =>
          change 1 < A 0 at l
          rw [A0] at l; exact False.elim (Nat.lt_irrefl _ l)
        | cons j y =>
          rcases bitRP j with rfl | rfl
          · exact False.elim (simpleAA (V y) h)
          · exact ⟨V y,rfl⟩
      · exact False.elim (simpleB (V x) h)
  · rintro ⟨k,rfl⟩
    exact ⟨Nat.lt_trans (ltB k) (A_bounds _).1,nestAB k⟩

theorem shrink (p : 1 < n) (h : Nested n) :
    0 < 2*n-Z n ∧ Z (Z (2*n-Z n)) = n := by
  obtain ⟨k,rfl⟩ := nested_iff.mp ⟨p,h⟩
  rw [downAB,ZA,ZB]
  exact ⟨posA _,rfl⟩

/-- Zero propagates a halt. A divergent call has no derivation. -/
inductive F : Nat → Nat → Prop where
  | zero : F 0 0
  | stop : F 1 0
  | simple {n : Nat} : 1 < n → ¬ Nested n → F n (n+1)
  | nest {n a b t : Nat} : 1 < n → Nested n → F (2*n-Z n) a →
      F a b → F (liftZ b) t → F n (liftZ t)

theorem F.simpleB' (n : Nat) : F (B n) (B n+1) := .simple (ltB n) (simpleB n)
theorem F.unique (h : F n a) : ∀ {b}, F n b → a = b := by
  induction h with
  | zero => intro b g; cases g <;> first | rfl | exfalso; omega
  | stop => intro b g; cases g <;> first | rfl | exfalso; omega
  | simple p k =>
    intro b g
    cases g with
    | zero | stop => exfalso; omega
    | simple => rfl
    | nest _ l => exact False.elim (k l)
  | nest p k _ _ _ a b t =>
    intro v g
    cases g with
    | zero | stop => exfalso; omega
    | simple _ l => exact False.elim (l k)
    | nest _ _ i j h =>
      cases a i
      cases b j
      exact congrArg liftZ (t h)

theorem F.grows (h : F n a) : a = 0 ∨ n < a := by
  induction h with
  | zero | stop => exact .inl rfl
  | simple => exact .inr (Nat.lt_succ_self _)
  | @nest n a b t p k _ ab bt i j l =>
    rcases i with rfl | i
    · have h := ab.unique .zero
      subst b
      rw [bt.unique .zero]
      exact .inl rfl
    rcases j with rfl | j
    · rw [bt.unique .zero]; exact .inl rfl
    rcases l with rfl | l
    · exact .inl rfl
    rw [liftZ_pos (by omega)] at l
    rw [liftZ_pos (by omega)]
    have r := Z_incr (Nat.lt_trans i j)
    have e := (shrink p k).2
    exact .inr (e ▸ Z_incr (Nat.lt_trans r l))

theorem last_code (x : Word) :
    F (A (V (R :: x))) (code (turn (turn (carry x)))) := by
  rw [code_turn,code_turn,code_carry,liftZ_pos (Nat.zero_lt_succ _),liftZ_pos (Nat.lt_trans (Nat.zero_lt_succ _) (Z_lower _)),VR]
  rw [Zs,Zs]
  exact .simple (by rw [AA]; have := ltB (V x); omega) (simpleAA _)

def MatchOne (u v : Val) := ∃ k, F (code u) k ∧ liftZ k = code v

theorem keep_code (x : Word) : MatchOne (Val.c x) (Val.c (R :: x)) := by
  refine ⟨_,F.simpleB' (V x),?_⟩
  rw [liftZ_pos (Nat.zero_lt_succ _),Zs,← B_A]; rfl

theorem h_code {x : Word} (h : H x v) : F (A (V x)) (code v) := by
  refine H.rec (motive_1 := fun x v _ => F (A (V x)) (code v))
    (motive_2 := fun a b _ => MatchOne a b) ?_ last_code ?_ ?_ keep_code ?_ h
  · change F (A 0) 0
    rw [A0]; exact .stop
  · intro x a b v _ _ _ i j k
    obtain ⟨q,g,z⟩ := j
    obtain ⟨t,p,e⟩ := k
    rw [VP,← e]
    apply F.nest (nested_iff.mpr ⟨V x,rfl⟩).1 (nestAB _) _ g
    · rw [z]; exact p
    · rw [downAB]; exact i
  · exact ⟨0,.zero,rfl⟩
  · intro x v _ i
    exact ⟨_,i,(code_turn _).symm⟩

theorem one_code (p : One u v) : MatchOne u v := by
  cases p with
  | stop => exact ⟨0,.zero,rfl⟩
  | keep => exact keep_code _
  | call h => exact ⟨_,h_code h,(code_turn _).symm⟩

def AtH (n t : Nat) := ∀ x, n = A (V x) → ∃ v, H x v ∧ code v = t

theorem at_one (p : F n a) (ih : AtH n a) (u : Val) (e : n = code u) :
    ∃ v, One u v ∧ code v = liftZ a := by
  subst n
  cases u with
  | halt =>
    rw [p.unique .zero]
    exact ⟨_,.stop,rfl⟩
  | c x =>
    obtain ⟨t,g,h⟩ := keep_code x
    rw [p.unique g,h]
    exact ⟨_,.keep x,rfl⟩
  | d x =>
    obtain ⟨v,h,rfl⟩ := ih x rfl
    exact ⟨_,.call h,code_turn _⟩

theorem of_code (p : F n a) : AtH n a := by
  induction p with
  | zero =>
    intro x h
    have := posA (V x); exfalso; omega
  | stop =>
    intro x h
    have g : R :: x = R :: [] := V_unique _ _ (h.symm.trans A0.symm)
    cases g; exact ⟨_,.empty,rfl⟩
  | @simple n l k =>
    intro x e
    subst n
    cases x with
    | nil => change 1 < A 0 at l; rw [A0] at l; exact False.elim (Nat.lt_irrefl _ l)
    | cons i x =>
      rcases bitRP i with rfl | rfl
      · exact ⟨_,.last x,(last_code x).unique (.simple l k)⟩
      · exact False.elim (k (nestAB _))
  | @nest n a b t l k _ ab bt i j r =>
    intro x e
    subst n
    cases x with
    | nil => change 1 < A 0 at l; rw [A0] at l; exact False.elim (Nat.lt_irrefl _ l)
    | cons m x =>
      rcases bitRP m with rfl | rfl
      · exact False.elim (simpleAA _ k)
      · obtain ⟨u,h,s⟩ := i x (downAB _)
        obtain ⟨v,g,q⟩ := at_one ab j u s.symm
        obtain ⟨w,z,p⟩ := at_one bt r v q.symm
        exact ⟨_,.pair h g z,p⟩

theorem h_iff {x : Word} : F (A (V x)) a ↔ ∃ v, H x v ∧ code v = a := by
  constructor
  · intro p; exact of_code p x rfl
  · rintro ⟨v,h,rfl⟩; exact h_code h

inductive Exec : Nat → Word → Prop where
  | done : Exec 0 []
  | zero {n : Nat} {w : Word} : Exec (liftZ n) w → Exec n (O :: w)
  | one {n a : Nat} {w : Word} : F n a → Exec (liftZ a) w → Exec n (I :: w)

theorem exec_iff (v : Val) (w : Word) : Exec (code v) w ↔ Accept v w := by
  constructor
  · generalize e : code v = n
    intro p
    induction p generalizing v with
    | done => rw [(zero_iff _).mp e]; exact .done
    | zero _ ih => exact .zero (ih _ (by rw [code_turn,e]))
    | one g _ ih =>
      obtain ⟨_,f,k⟩ := at_one g (of_code g) v e.symm
      exact .one f (ih _ k)
  · intro p
    induction p with
    | done => exact .done
    | zero _ ih => rw [code_turn] at ih; exact .zero ih
    | one g _ ih =>
      obtain ⟨_,f,k⟩ := one_code g
      rw [← k] at ih
      exact .one f ih

theorem script (w : Word) : Exec 1 w ↔ Script w := by
  rw [←A0]; exact exec_iff (d []) w

theorem machine (w : Word) : Exec 1 w ↔ HaltsFrom Sister.M 2 (entry w) :=
  (script w).trans (program w)

def Oracle (f : Word → Bool) := ∀ w, f w = true ↔ Exec 1 w

theorem decided {f} (h : Oracle f) :
    MachineDecidedBy Sister.M
      (Sister.decideWith (reduce (f := f) fun w => (h w).trans (script w))) :=
  Tiles.decided (f := f) (fun w => (h w).trans (script w))

theorem oracle_of_decided {g} (h : MachineDecidedBy Sister.M g) :
    Oracle (fun w => g 2 (entry w)) := fun w => (h 2 _).trans (machine w).symm

open Fib (value)

theorem shift (w : Word) (a b : Nat) :
    value w (a+b) (b+(a+b)) = value w a b + value w b (a+b) := by
  induction w generalizing a b with
  | nil => rfl
  | cons i x ih =>
    rw [value, value, value, ih, Nat.mul_add]
    omega

/-- The arithmetic state really is the Fibonacci value of the physical bits. -/
theorem fibonacci (w : Word) :
    value (bits w) 1 2 = V w ∧ value (bits w) 2 3 + 1 = A (V w) := by
  induction w with
  | nil => exact ⟨rfl,A0.symm⟩
  | cons i w ih =>
    have t : value (bits w) 3 5 = value (bits w) 1 2 + value (bits w) 2 3 :=
      shift _ 1 2
    have r : value (bits w) 5 8 = value (bits w) 2 3 + value (bits w) 3 5 :=
      shift _ 2 3
    rcases bitRP i with rfl | rfl
    · rw [VR,AA]
      change 1 + value (bits w) 2 3 = A (V w) ∧
        2 + value (bits w) 3 5 + 1 = B (V w)+1
      unfold B
      constructor <;> omega
    · rw [VP,AB]
      change 0 + (2 + value (bits w) 3 5) = B (V w) ∧
        0 + (3 + value (bits w) 5 8) + 1 = B (V w)+A (V w)+1
      unfold B
      constructor <;> omega

end Decidability.M4N2.Gliders.Scan.T19.Power.Tiles.Golden
