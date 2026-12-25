import Utmost.Typed
import Utmost.Paste
import Utmost.Threshold

namespace Utmost

namespace Sweeper

open PConf Margin Typed

variable {m n : Nat}

/-! ## Words with a repeated stretch -/

/-- `s` written `k` times. -/
def pow {α : Type} (s : List α) : Nat → List α
  | 0 => []
  | k + 1 => s ++ pow s k

theorem pow_add {α : Type} (s : List α) (b : Nat) : ∀ a, pow s (a + b) = pow s a ++ pow s b
  | 0 => by
    rw [Nat.zero_add]
    rfl
  | a + 1 => by
    rw [Nat.succ_add]
    show s ++ pow s (a + b) = (s ++ pow s a) ++ pow s b
    rw [pow_add s b a, List.append_assoc]

theorem pow_one {α : Type} (s : List α) : pow s 1 = s :=
  List.append_nil s

/-- If `t s = r t` then `t sᵏ = rᵏ t`. -/
theorem conj_pow {α : Type} {t s r : List α} (h : t ++ s = r ++ t) :
    ∀ k, t ++ pow s k = pow r k ++ t
  | 0 => by
    show t ++ [] = [] ++ t
    rw [List.append_nil, List.nil_append]
  | k + 1 => by
    show t ++ (s ++ pow s k) = (r ++ pow r k) ++ t
    rw [← List.append_assoc, h, List.append_assoc, conj_pow h k, List.append_assoc]

/-- **Two instances fix the rest.** If `a s b = u rᶜ v` and
    `a s s b = u rᶜ⁺¹ v`, then `a sʲ⁺¹ b = u rᶜ⁺ʲ v` for every `j`: the
    stretch `s` is the stretch `r` up to where it starts. -/
theorem pump_words {α : Type} {a s b u r v : List α} {c : Nat}
    (h1 : a ++ s ++ b = u ++ pow r c ++ v) (h2 : a ++ s ++ s ++ b = u ++ pow r (c + 1) ++ v)
    (j : Nat) : a ++ pow s (j + 1) ++ b = u ++ pow r (c + j) ++ v := by
  have e1 : a ++ (s ++ b) = u ++ (pow r c ++ v) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact h1
  have e2 : a ++ (s ++ (s ++ b)) = u ++ (r ++ (pow r c ++ v)) := by
    have : u ++ pow r (c + 1) ++ v = u ++ (r ++ (pow r c ++ v)) := by
      show u ++ (r ++ pow r c) ++ v = _
      rw [List.append_assoc, List.append_assoc]
    rw [← this, ← h2, List.append_assoc, List.append_assoc]
  have goal : a ++ pow s (j + 1) ++ b = a ++ (pow s j ++ (s ++ b)) := by
    rw [pow_add s 1 j, pow_one, List.append_assoc, List.append_assoc]
  have rhs : u ++ pow r (c + j) ++ v = u ++ (pow r j ++ (pow r c ++ v)) := by
    rw [Nat.add_comm c j, pow_add r c j, List.append_assoc, List.append_assoc]
  rw [goal, rhs]
  rcases List.append_eq_append_iff.1 e1 with ⟨x, hu, hx⟩ | ⟨x, ha, hx⟩
  · -- `u = a x`: the stretch begins before `r` does.
    rw [hu, hx] at e2
    rw [List.append_assoc] at e2
    have e3 : s ++ (x ++ (pow r c ++ v)) = x ++ (r ++ (pow r c ++ v)) := List.append_cancel_left e2
    have hc : x ++ r = s ++ x := by
      have : (s ++ x) ++ (pow r c ++ v) = (x ++ r) ++ (pow r c ++ v) := by
        rw [List.append_assoc, List.append_assoc]
        exact e3
      exact (List.append_cancel_right this).symm
    have hk := conj_pow hc j
    rw [hu, hx, List.append_assoc, ← List.append_assoc (pow s j) x, ← hk, List.append_assoc]
  · -- `a = u x`: the stretch begins after `r` does.
    rw [ha, hx] at e2
    rw [List.append_assoc] at e2
    have e3 : x ++ (s ++ (s ++ b)) = r ++ (x ++ (s ++ b)) := List.append_cancel_left e2
    have hc : x ++ s = r ++ x := by
      have : (x ++ s) ++ (s ++ b) = (r ++ x) ++ (s ++ b) := by
        rw [List.append_assoc, List.append_assoc]
        exact e3
      exact List.append_cancel_right this
    have hk := conj_pow hc j
    rw [ha, hx, List.append_assoc, ← List.append_assoc x (pow s j), hk, List.append_assoc]

theorem getD_append_lt {α : Type} (d : α) :
    ∀ (x y : List α) (i : Nat), i < x.length → (x ++ y).getD i d = x.getD i d
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | a :: x, y, i + 1, h => by
    show (a :: (x ++ y)).getD (i + 1) d = (a :: x).getD (i + 1) d
    rw [List.getD_cons_succ, List.getD_cons_succ]
    exact getD_append_lt d x y i (Nat.lt_of_succ_lt_succ h)

theorem getD_append_ge {α : Type} (d : α) :
    ∀ (x y : List α) (i : Nat), x.length ≤ i → (x ++ y).getD i d = y.getD (i - x.length) d
  | [], _, _, _ => rfl
  | _ :: _, _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a :: x, y, i + 1, h => by
    show (a :: (x ++ y)).getD (i + 1) d = y.getD (i + 1 - (x.length + 1)) d
    rw [List.getD_cons_succ, Nat.succ_sub_succ]
    exact getD_append_ge d x y i (Nat.le_of_succ_le_succ h)

section Blank

variable [NeZero n]

/-- The cells of `f` from `P` outward hold the word `w`, and blanks after
    it. -/
def Hold (f : Int → Fin n) (P : Int) (w : List (Fin n)) : Prop :=
  ∀ i : Nat, f (P + i) = w.getD i (blank n)

/-- A word without the blanks at its end. -/
def strip : List (Fin n) → List (Fin n)
  | [] => []
  | x :: xs =>
    match strip xs with
    | [] => if x = blank n then [] else [x]
    | y :: ys => x :: y :: ys

theorem getD_strip : ∀ (w : List (Fin n)) (i : Nat),
    (strip w).getD i (blank n) = w.getD i (blank n)
  | [], _ => rfl
  | x :: xs, i => by
    have ih := getD_strip xs
    cases hs : strip xs with
    | nil =>
      rw [hs] at ih
      by_cases hx : x = blank n
      · have e : strip (x :: xs) = [] := by
          show (match strip xs with
            | [] => if x = blank n then [] else [x]
            | y :: ys => x :: y :: ys) = []
          rw [hs]
          exact if_pos hx
        rw [e, List.getD_nil]
        cases i with
        | zero => exact hx.symm
        | succ i =>
          rw [List.getD_cons_succ, ← ih i, List.getD_nil]
      · have e : strip (x :: xs) = [x] := by
          show (match strip xs with
            | [] => if x = blank n then [] else [x]
            | y :: ys => x :: y :: ys) = [x]
          rw [hs]
          exact if_neg hx
        rw [e]
        cases i with
        | zero => rfl
        | succ i =>
          rw [List.getD_cons_succ, List.getD_cons_succ, ← ih i]
    | cons y ys =>
      rw [hs] at ih
      have e : strip (x :: xs) = x :: y :: ys := by
        show (match strip xs with
          | [] => if x = blank n then [] else [x]
          | y :: ys => x :: y :: ys) = x :: y :: ys
        rw [hs]
      rw [e]
      cases i with
      | zero => rfl
      | succ i =>
        rw [List.getD_cons_succ, List.getD_cons_succ]
        exact ih i

/-- Blanks at the end of the last part of a word do not matter. -/
theorem hold_strip {f : Int → Fin n} {P : Int} {x y : List (Fin n)} (h : Hold f P (x ++ y)) :
    Hold f P (x ++ strip y) := by
  intro i
  rw [h i]
  by_cases hi : i < x.length
  · rw [getD_append_lt _ _ _ _ hi, getD_append_lt _ _ _ _ hi]
  · rw [getD_append_ge _ _ _ _ (by omega), getD_append_ge _ _ _ _ (by omega), getD_strip]

theorem hold_of_eqPad {f : Int → Fin n} {P : Int} {v w : List (Fin n)} (h : Hold f P w)
    (he : eqPad v w = true) : Hold f P v := by
  intro i
  rw [h i]
  exact (getD_of_eqPad v w he i).symm

/-- The tape `f` with the cells from `P` outward holding `w`. -/
def put (f : Int → Fin n) (P : Int) (w : List (Fin n)) : Int → Fin n :=
  fun x => if x < P then f x else w.getD (x - P).toNat (blank n)

theorem hold_put (f : Int → Fin n) (P : Int) (w : List (Fin n)) : Hold (put f P w) P w := by
  intro i
  show (if P + (i : Int) < P then _ else w.getD (P + (i : Int) - P).toNat (blank n)) = _
  rw [if_neg (by omega)]
  have e : (P + (i : Int) - P).toNat = i := by omega
  rw [e]

theorem put_lt (f : Int → Fin n) (P : Int) (w : List (Fin n)) {x : Int} (h : x < P) :
    put f P w x = f x :=
  if_pos h

end Blank

/-! ## What repeating a stretch does to the cells -/

theorem pump_q (c : PConf m n) (γ l : Int) : ∀ j, (Paste.pump c γ l j).q = c.q
  | 0 => rfl
  | _ + 1 => rfl

theorem pump_f_le (c : PConf m n) (γ l : Int) {x : Int} (h : x ≤ γ + l) :
    ∀ j, (Paste.pump c γ l j).f x = c.f x
  | 0 => rfl
  | j + 1 => by
    show (if Paste.upTo (γ + l) x = true then c.f x
      else (Paste.shift l (Paste.pump c γ l j)).f x) = c.f x
    rw [if_pos (show Paste.upTo (γ + l) x = true from decide_eq_true h)]

theorem pump_f_gt (c : PConf m n) (γ l : Int) {x : Int} (h : γ + l < x) (j : Nat) :
    (Paste.pump c γ l (j + 1)).f x = (Paste.pump c γ l j).f (x - l) := by
  show (if Paste.upTo (γ + l) x = true then c.f x
    else (Paste.shift l (Paste.pump c γ l j)).f x) = _
  rw [if_neg (show ¬ Paste.upTo (γ + l) x = true by
    rw [show Paste.upTo (γ + l) x = false from decide_eq_false (by omega)]
    decide)]
  rfl

/-- A configuration that holds `a s b` holds, with the stretch `s` repeated,
    `a sʲ⁺¹ b`. -/
theorem pump_hold [NeZero n] (c : PConf m n) (P : Int) (a s b : List (Fin n))
    (h : Hold c.f P (a ++ s ++ b)) :
    ∀ j, Hold (Paste.pump c (P + a.length - 1) s.length j).f P (a ++ pow s (j + 1) ++ b)
  | 0 => by
    rw [pow_one]
    exact h
  | j + 1 => by
    have ih := pump_hold c P a s b h j
    intro i
    have e : a ++ pow s (j + 1 + 1) ++ b = (a ++ s) ++ (pow s (j + 1) ++ b) := by
      show a ++ (s ++ pow s (j + 1)) ++ b = _
      rw [List.append_assoc, List.append_assoc, List.append_assoc]
    rw [e]
    by_cases hi : i < a.length + s.length
    · have hl : i < (a ++ s).length := by rw [List.length_append]; exact hi
      rw [pump_f_le c _ _ (by omega), h i, getD_append_lt _ _ _ _ hl, getD_append_lt _ _ _ _ hl]
    · have hl : (a ++ s).length ≤ i := by rw [List.length_append]; omega
      rw [pump_f_gt c _ _ (by omega)]
      have e2 : P + (i : Int) - (s.length : Int) = P + ((i - s.length : Nat) : Int) := by omega
      rw [e2, ih (i - s.length), getD_append_ge _ _ _ _ hl, List.append_assoc,
        getD_append_ge _ _ _ _ (show a.length ≤ i - s.length by omega), List.length_append]
      have e3 : i - s.length - a.length = i - (a.length + s.length) := by omega
      rw [e3]

/-- With its head at or before the second cut, the repeated end of a run is
    the end with the stretch repeated. -/
theorem pumpEnd_eq_pump (e : PConf m n) (γ l : Int) (he : e.p ≤ γ + l) :
    ∀ j, Paste.pumpEnd e γ l j = Paste.pump e γ l j
  | 0 => rfl
  | j + 1 => by
    show Paste.fin (Paste.upTo (γ + l)) e (Paste.shift l (Paste.pumpEnd e γ l j)) =
      Paste.glue (Paste.upTo (γ + l)) e (Paste.shift l (Paste.pump e γ l j))
    unfold Paste.fin
    rw [if_pos (show Paste.upTo (γ + l) e.p = true from decide_eq_true he),
      pumpEnd_eq_pump e γ l he j]

/-- With its head beyond the second cut, the repeated end of a run is the end
    moved outward, on the cells beyond the first cut. -/
theorem pumpEnd_beyond (e : PConf m n) (γ l : Int) (hl : 0 < l) (he : γ + l < e.p) :
    ∀ j, ∃ d : Int, 0 ≤ d ∧ (Paste.pumpEnd e γ l j).q = e.q ∧
      (Paste.pumpEnd e γ l j).p = e.p + d ∧
      ∀ x, γ + d < x → (Paste.pumpEnd e γ l j).f x = e.f (x - d)
  | 0 => ⟨0, Int.le_refl 0, rfl, (Int.add_zero e.p).symm, fun x _ => by
      show e.f x = e.f (x - 0)
      rw [Int.sub_zero]⟩
  | j + 1 => by
    obtain ⟨d, h0, h1, h2, h3⟩ := pumpEnd_beyond e γ l hl he j
    have hS : ¬ Paste.upTo (γ + l) e.p = true := by
      rw [show Paste.upTo (γ + l) e.p = false from decide_eq_false (by omega)]
      decide
    have hfin : Paste.pumpEnd e γ l (j + 1) =
        Paste.glue (Paste.nt (Paste.upTo (γ + l))) (Paste.shift l (Paste.pumpEnd e γ l j)) e := by
      show Paste.fin (Paste.upTo (γ + l)) e (Paste.shift l (Paste.pumpEnd e γ l j)) = _
      unfold Paste.fin
      rw [if_neg hS]
    refine ⟨d + l, by omega, ?_, ?_, fun x hx => ?_⟩
    · rw [hfin]
      exact h1
    · rw [hfin]
      show (Paste.pumpEnd e γ l j).p + l = e.p + (d + l)
      omega
    · rw [hfin]
      show (if Paste.nt (Paste.upTo (γ + l)) x = true then
        (Paste.pumpEnd e γ l j).f (x - l) else e.f x) = e.f (x - (d + l))
      have hx' : Paste.nt (Paste.upTo (γ + l)) x = true := by
        show (!decide (x ≤ γ + l)) = true
        rw [decide_eq_false (by omega)]
        rfl
      rw [if_pos hx', h3 (x - l) (by omega)]
      have e1 : x - l - d = x - (d + l) := by omega
      rw [e1]

/-- A configuration that agrees, `d` cells further out, with one that holds
    a zipper holds that zipper. -/
theorem rep_shift [NeZero n] {P γ d : Int} {e E : PConf m n} {q : Fin m} {t : Tape n}
    (h : Rep P e q t) (hP : γ < P) (hq : E.q = e.q) (hp : E.p = e.p + d)
    (hf : ∀ x, γ + d < x → E.f x = e.f (x - d)) : Rep (P + d) E q t := by
  have hep := h.p
  refine ⟨hq.trans h.q, by omega, ?_, ?_, ?_⟩
  · rw [hf _ (by omega), hp]
    have e1 : e.p + d - d = e.p := by omega
    rw [e1]
    exact h.head
  · intro i hi
    rw [hf _ (by omega), hp]
    have e1 : e.p + d - 1 - (i : Int) - d = e.p - 1 - i := by omega
    rw [e1]
    exact h.left i hi
  · intro i
    rw [hf _ (by omega), hp]
    have e1 : e.p + d + 1 + (i : Int) - d = e.p + 1 + i := by omega
    rw [e1]
    exact h.right i

end Sweeper

end Utmost
