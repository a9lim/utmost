import Decidability.M4N2.Narrow.N23.Scan

/-!
# Three costs for words

A block is a run of `n` ones followed by `01`. The cost of the first
block depends on the use of the word. Later blocks always contribute
their weight. Each cost increases by three per four extra ones in a
long run. The last run, with no following zero, has its own costs.

The primary measure `zz` counts pairs of adjacent zeros, including a
last explicit zero paired with the implicit blank. On meeting a zero
without a following 1, the scan drops a pair and no cost bound is needed.
-/

namespace Decidability.M4N2.Narrow.N23

def zz : Word → Nat
  | [] => 0
  | i :: w => zz w + if i = O ∧ w.headD O = O then 1 else 0

@[simp] theorem zz_one (w) : zz (I :: w) = zz w := by simp [zz, show I ≠ O by decide]
@[simp] theorem zz_turn (w) : zz (O :: I :: w) = zz w := by
  rw [zz, zz_one]
  simp [show I ≠ O by decide]

theorem zz_le (w) : zz w ≤ zz (O :: w) := by rw [zz]; omega

def ones (k : Nat) (w : Word) : Word := List.replicate k I ++ w
abbrev token (k : Nat) (w : Word) := ones k (O :: I :: w)

@[simp] theorem ones_zero (w) : ones 0 w = w := rfl
theorem ones_succ (n w) : ones (n + 1) w = I :: ones n w := by
  simp [ones, List.replicate_succ]

@[simp] theorem zz_ones (k w) : zz (ones k w) = zz w := by
  induction k <;> simp_all only [ones_succ, ones_zero, zz_one]

@[simp] theorem zz_token (k w) : zz (token k w) = zz w := by simp [token]
@[simp] theorem length_ones (k w) : (ones k w).length = k + w.length := by simp [ones]

structure Price where
  weight : Int
  measure : Int
  budget : Int
  deriving DecidableEq

def Price.add (s : Price) (x : Int) : Price :=
  ⟨s.weight + x, s.measure + x, s.budget + x⟩

def blockPrice (k : Nat) : Price :=
  let p : Int := 3 * (k / 4 : Nat)
  let w := if k < 2 then 4 + 2 * (k : Int)
    else p + (if k % 4 = 0 then -1 else if k % 4 = 1 then 1 else if k % 4 = 2 then 3 else 0)
  let m := if k < 2 then 4 else if k = 2 then 3 else if k = 3 then 0
    else p - (if k % 4 < 2 then 3 else 1)
  ⟨w, m, if k = 0 ∨ k = 2 ∨ k = 3 then w + 4 else w - 1⟩

def lastPrice (k : Nat) : Price :=
  let p : Int := 3 * (k / 4 : Nat)
  let w := p + (if k % 4 < 2 then 0 else 1)
  ⟨w, if k < 2 then 0 else p - (if k % 4 < 2 then 2 else 0), w - 1⟩

def prices (k : Nat) : Word → Price
  | [] => lastPrice k
  | i :: w => if i = I then prices (k + 1) w else
    match w with
    | [] => blockPrice k
    | _ :: v => (blockPrice k).add (prices 0 v).weight

def wt (w) := (prices 0 w).weight
def mu (w) := (prices 0 w).measure
def budget (w) := (prices 0 w).budget

@[simp] theorem prices_one (n w) : prices n (I :: w) = prices (n + 1) w := by cases w <;> simp [prices]

@[simp] theorem prices_ones (n k w) : prices n (ones k w) = prices (n + k) w := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [ones_succ, prices_one, ih, Nat.add_right_comm]; rfl

theorem prices_token (k w) : prices 0 (token k w) = (blockPrice k).add (wt w) := by
  simp [token, prices, show O ≠ I by decide, wt]

theorem prices_last (k) : prices 0 (ones k []) = lastPrice k := by simp [prices]

theorem block_four (p : Nat) : blockPrice (4 * p + 4) =
    ⟨3 * p + 2, 3 * p, 3 * p + 1⟩ := by
  simp [blockPrice, show ¬4*p+4 < 2 by omega, show 4*p+4 ≠ 2 by omega,
    show 4*p+4 ≠ 3 by omega, show (4*p+4)/4 = p+1 by omega, show (4*p+4)%4 = 0 by omega]
  repeat' apply And.intro
  all_goals omega

theorem block_five (p : Nat) : blockPrice (4 * p + 5) =
    ⟨3 * p + 4, 3 * p, 3 * p + 3⟩ := by
  simp [blockPrice, show ¬4*p+5 < 2 by omega, show 4*p+5 ≠ 2 by omega,
    show 4*p+5 ≠ 3 by omega, show (4*p+5)/4 = p+1 by omega, show (4*p+5)%4 = 1 by omega]
  repeat' apply And.intro
  all_goals omega

theorem block_six (p : Nat) : blockPrice (4 * p + 6) =
    ⟨3 * p + 6, 3 * p + 2, 3 * p + 5⟩ := by
  simp [blockPrice, show ¬4*p+6 < 2 by omega, show 4*p+6 ≠ 2 by omega,
    show 4*p+6 ≠ 3 by omega, show (4*p+6)/4 = p+1 by omega, show (4*p+6)%4 = 2 by omega]
  repeat' apply And.intro
  all_goals omega

theorem block_seven (p : Nat) : blockPrice (4 * p + 7) =
    ⟨3 * p + 3, 3 * p + 2, 3 * p + 2⟩ := by
  simp [blockPrice, show ¬4*p+7 < 2 by omega, show 4*p+7 ≠ 2 by omega,
    show 4*p+7 ≠ 3 by omega, show (4*p+7)/4 = p+1 by omega, show (4*p+7)%4 = 3 by omega]
  repeat' apply And.intro
  all_goals omega

theorem last_four (p : Nat) : lastPrice (4 * p + 4) =
    ⟨3 * p + 3, 3 * p + 1, 3 * p + 2⟩ := by
  simp [lastPrice, show ¬4*p+4 < 2 by omega, show (4*p+4)/4 = p+1 by omega,
    show (4*p+4)%4 = 0 by omega]
  repeat' apply And.intro
  all_goals omega

theorem last_six (p : Nat) : lastPrice (4 * p + 6) =
    ⟨3 * p + 4, 3 * p + 3, 3 * p + 3⟩ := by
  simp [lastPrice, show ¬4*p+6 < 2 by omega, show (4*p+6)/4 = p+1 by omega,
    show (4*p+6)%4 = 2 by omega]
  repeat' apply And.intro
  all_goals omega

private theorem block_more (k : Nat) (h : 4 ≤ k) :
    blockPrice (k + 4) = (blockPrice k).add 3 := by
  simp [blockPrice, Price.add, show ¬k+4 < 2 by omega, show k+4 ≠ 2 by omega,
    show k+4 ≠ 3 by omega, show (k+4)/4 = k/4+1 by omega, show (k+4)%4 = k%4 by omega,
    show ¬k < 2 by omega, show k ≠ 0 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega]
  repeat' apply And.intro
  all_goals omega

private theorem last_more (k : Nat) (h : 4 ≤ k) :
    lastPrice (k + 4) = (lastPrice k).add 3 := by
  simp [lastPrice, Price.add, show ¬k+4 < 2 by omega,
    show (k+4)/4 = k/4+1 by omega, show (k+4)%4 = k%4 by omega, show ¬k < 2 by omega]
  repeat' apply And.intro
  all_goals omega

private abbrev Range (p q r s u : Price) : Prop :=
  0 ≤ p.weight ∧ 0 ≤ p.measure ∧ p.measure ≤ p.weight ∧
  p.weight - 1 ≤ p.budget ∧ p.budget ≤ p.weight + 4 ∧
  q.weight ≤ p.weight + 2 ∧ q.measure ≤ p.weight ∧ q.budget ≤ p.weight + 1 ∧
  r.measure ≤ p.weight ∧ r.budget ≤ p.weight + 3 ∧
  s.measure ≤ p.weight + 2 ∧ s.budget ≤ p.weight + 5 ∧
  u.measure ≤ p.weight + 2 ∧ u.budget ≤ p.weight + 7

private theorem range_add {p q r s u : Price} (h : Range p q r s u) {x : Int} (hx : 0 ≤ x) :
    Range (p.add x) (q.add x) (r.add x) (s.add x) (u.add x) := by
  simp only [Range, Price.add] at *
  repeat' apply And.intro
  all_goals omega

private abbrev Within (f : Nat → Price) (n : Nat) :=
  Range (f n) (f (n + 1)) (f (n + 2)) (f (n + 3)) (f (n + 4))

private theorem within_all {f : Nat → Price}
    (small : ∀ n : Fin 8, Within f n.val)
    (period : ∀ n, 4 ≤ n → f (n + 4) = (f n).add 3) (n : Nat) : Within f n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : n < 8
    · exact small ⟨n, h⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      have hh := range_add (ih k (by omega)) (show (0 : Int) ≤ 3 by omega)
      unfold Within
      rw [period (k+4) (by omega), Nat.add_right_comm k 4 3, period (k+3) (by omega),
        Nat.add_right_comm k 4 2, period (k+2) (by omega),
        Nat.add_right_comm k 4 1, period (k+1) (by omega), period k (by omega)]
      rw [period k (by omega)] at hh
      exact hh

private theorem within_block (n) : Within blockPrice n :=
  within_all (by decide +kernel) block_more n

private theorem within_last (n) : Within lastPrice n :=
  within_all (by decide +kernel) last_more n

private theorem within_prices (w : Word) (n) : Within (fun k => prices k w) n := by
  match w with
  | [] => exact within_last n
  | i :: w =>
    rcases bit i with rfl | rfl
    · cases w with
      | nil => exact within_block n
      | cons j v => exact range_add (within_block n) (within_prices v 0).1
    · simp only [Within, prices_one]
      exact within_prices w (n+1)

structure Bounds (w : Word) : Prop where
  wt_nonneg : 0 ≤ wt w
  mu_nonneg : 0 ≤ mu w
  mu_le : mu w ≤ wt w
  budget_ge : wt w - 1 ≤ budget w
  budget_le : budget w ≤ wt w + 4
  wt_one : wt (I :: w) ≤ wt w + 2
  mu_one : mu (I :: w) ≤ wt w
  budget_one : budget (I :: w) ≤ wt w + 1
  mu_two : mu (two w) ≤ wt w
  budget_two : budget (two w) ≤ wt w + 3
  mu_three : mu (three w) ≤ wt w + 2
  budget_three : budget (three w) ≤ wt w + 5
  mu_four : mu (two (two w)) ≤ wt w + 2
  budget_four : budget (two (two w)) ≤ wt w + 7

theorem bounds (w) : Bounds w := by
  have h := within_prices w 0
  simp only [Within, Range, Nat.reduceAdd] at h
  constructor <;> simp only [wt, mu, budget, three, two, prices_one, Nat.reduceAdd] <;> omega

@[simp] theorem zz_t (w) : zz (t w) = zz w := by simp [t, two]
@[simp] theorem zz_a (w) : zz (a w) = zz w := by simp [a]
@[simp] theorem zz_d (w) : zz (d w) = zz w := by simp [d]
@[simp] theorem zz_b (w) : zz (b w) = zz w := by simp [b]
@[simp] theorem zz_two (w) : zz (two w) = zz w := by simp [two]
@[simp] theorem zz_three (w) : zz (three w) = zz w := by simp [three]

@[simp] theorem wt_t (w) : wt (t w) = 3 + wt w := rfl
@[simp] theorem mu_t (w) : mu (t w) = 3 + wt w := rfl
@[simp] theorem budget_t (w) : budget (t w) = 7 + wt w := rfl

@[simp] theorem wt_a (w) : wt (a w) = wt w := by
  change (0 : Int) + wt w = wt w
  omega
@[simp] theorem mu_a (w) : mu (a w) = wt w := by
  change (0 : Int) + wt w = wt w
  omega
@[simp] theorem budget_a (w) : budget (a w) = 4 + wt w := rfl

@[simp] theorem wt_d (w) : wt (d w) = 2 + wt w := rfl
@[simp] theorem mu_d (w) : mu (d w) = wt w := by
  change (0 : Int) + wt w = wt w
  omega
@[simp] theorem budget_d (w) : budget (d w) = 1 + wt w := rfl

@[simp] theorem wt_b (w) : wt (b w) = 4 + wt w := rfl
@[simp] theorem mu_b (w) : mu (b w) = wt w := by
  change (0 : Int) + wt w = wt w
  omega
@[simp] theorem budget_b (w) : budget (b w) = 3 + wt w := rfl

@[simp] theorem wt_six (w) : wt (I :: b w) = 6 + wt w := rfl
@[simp] theorem mu_six (w) : mu (I :: b w) = 2 + wt w := rfl
@[simp] theorem budget_six (w) : budget (I :: b w) = 5 + wt w := rfl

@[simp] theorem wt_seven (w) : wt (two (b w)) = 3 + wt w := rfl
@[simp] theorem mu_seven (w) : mu (two (b w)) = 2 + wt w := rfl
@[simp] theorem budget_seven (w) : budget (two (b w)) = 2 + wt w := rfl

@[simp] theorem wt_nil : wt [] = 0 := rfl
@[simp] theorem mu_nil : mu [] = 0 := rfl
@[simp] theorem budget_nil : budget [] = -1 := rfl

end Decidability.M4N2.Narrow.N23
