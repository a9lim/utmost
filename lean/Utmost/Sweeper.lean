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

/-! ## Crossing sequences of a visit -/

section Visit

variable [NeZero n]

/-- The states a visit is in just after each of its moves across the cut
    before cell `g` of the margin, among its first `k` steps. -/
def vcs (M : TM m n) (g : Nat) : Nat → Fin m → Tape n → List (Fin m)
  | 0, _, _ => []
  | k + 1, q, t =>
    match vstep M q t with
    | .more q' t' =>
      if decide (t'.left.length < g) = decide (t.left.length < g) then vcs M g k q' t'
      else q' :: vcs M g k q' t'
    | .halt => []
    | .back _ _ => []

theorem vcs_more_same {M : TM m n} {g k : Nat} {q q' : Fin m} {t t' : Tape n}
    (h : vstep M q t = .more q' t')
    (hc : decide (t'.left.length < g) = decide (t.left.length < g)) :
    vcs M g (k + 1) q t = vcs M g k q' t' := by
  simp only [vcs, h]
  exact if_pos hc

theorem vcs_more_cross {M : TM m n} {g k : Nat} {q q' : Fin m} {t t' : Tape n}
    (h : vstep M q t = .more q' t')
    (hc : ¬ decide (t'.left.length < g) = decide (t.left.length < g)) :
    vcs M g (k + 1) q t = q' :: vcs M g k q' t' := by
  simp only [vcs, h]
  exact if_neg hc

theorem vcs_halt {M : TM m n} {g k : Nat} {q : Fin m} {t : Tape n} (h : vstep M q t = .halt) :
    vcs M g (k + 1) q t = [] := by
  simp only [vcs, h]

theorem vcs_back {M : TM m n} {g k : Nat} {q r : Fin m} {t : Tape n} {w : List (Fin n)}
    (h : vstep M q t = .back r w) : vcs M g (k + 1) q t = [] := by
  simp only [vcs, h]

/-- While a visit is still out there, its crossing sequence at a cut is that
    of the run. -/
theorem cs_vcs {M : TM m n} {P γ : Int} {g : Nat} (hγ : γ = P + g - 1) :
    ∀ (k : Nat) (c : PConf m n) (q : Fin m) (t : Tape n), Rep P c q t →
      ∀ (q' : Fin m) (t' : Tape n), vrun M k q t = .more q' t' →
        Paste.cs M (Paste.upTo γ) k c = vcs M g k q t
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, c, q, t, h, q', t', hr => by
    cases hv : vstep M q t with
    | halt =>
      rw [vrun_succ_halt hv] at hr
      exact nomatch hr
    | back r w =>
      rw [vrun_succ_back hv] at hr
      exact nomatch hr
    | more q1 t1 =>
      have hs := rep_more h hv
      rw [vrun_succ_more hv] at hr
      have ih := cs_vcs hγ k (next M c) q1 t1 hs.2 q' t' hr
      have e1 : Paste.upTo γ (next M c).p = decide (t1.left.length < g) := by
        show decide ((next M c).p ≤ γ) = _
        have := hs.2.p
        exact decide_eq_decide.2 ⟨fun h => by omega, fun h => by omega⟩
      have e2 : Paste.upTo γ c.p = decide (t.left.length < g) := by
        show decide (c.p ≤ γ) = _
        have := h.p
        exact decide_eq_decide.2 ⟨fun h => by omega, fun h => by omega⟩
      by_cases hc : decide (t1.left.length < g) = decide (t.left.length < g)
      · rw [Paste.cs_succ_same k (by rw [e1, e2]; exact hc), vcs_more_same hv hc]
        exact ih
      · rw [Paste.cs_succ_cross k (by rw [e1, e2]; exact hc), vcs_more_cross hv hc, ih, hs.2.q]

/-- A visit that has ended within `K` steps ended at one of them. -/
theorem vrun_end {M : TM m n} : ∀ (K : Nat) (q : Fin m) (t : Tape n),
    (∀ q' t', vrun M K q t ≠ .more q' t') →
      ∃ k q1 t1, k < K ∧ vrun M k q t = .more q1 t1 ∧ vstep M q1 t1 = vrun M K q t ∧
        ∀ g, vcs M g K q t = vcs M g k q t
  | 0, q, t, h => absurd rfl (h q t)
  | K + 1, q, t, h => by
    cases hv : vstep M q t with
    | halt =>
      exact ⟨0, q, t, Nat.succ_pos K, rfl, by rw [vrun_succ_halt hv, hv], fun g => vcs_halt hv⟩
    | back r w =>
      exact ⟨0, q, t, Nat.succ_pos K, rfl, by rw [vrun_succ_back hv, hv], fun g => vcs_back hv⟩
    | more q' t' =>
      rw [vrun_succ_more hv] at h
      obtain ⟨k, q1, t1, hk, h1, h2, h3⟩ := vrun_end K q' t' h
      refine ⟨k + 1, q1, t1, by omega, by rw [vrun_succ_more hv]; exact h1,
        by rw [vrun_succ_more hv]; exact h2, fun g => ?_⟩
      by_cases hc : decide (t'.left.length < g) = decide (t.left.length < g)
      · rw [vcs_more_same hv hc, vcs_more_same hv hc]
        exact h3 g
      · rw [vcs_more_cross hv hc, vcs_more_cross hv hc, h3 g]

/-- While a visit is out there the cells before the margin are as they were. -/
theorem more_keeps {M : TM m n} {P : Int} :
    ∀ (k : Nat) (c : PConf m n) (q : Fin m) (t : Tape n), Rep P c q t →
      ∀ (q' : Fin m) (t' : Tape n), vrun M k q t = .more q' t' →
        ∀ x, x < P → (iter M k c).f x = c.f x
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, c, q, t, h, q', t', hr, x, hx => by
    cases hv : vstep M q t with
    | halt =>
      rw [vrun_succ_halt hv] at hr
      exact nomatch hr
    | back r w =>
      rw [vrun_succ_back hv] at hr
      exact nomatch hr
    | more q1 t1 =>
      have hs := rep_more h hv
      rw [vrun_succ_more hv] at hr
      rw [iter_succ', more_keeps k (next M c) q1 t1 hs.2 q' t' hr x hx]
      exact next_f_of_ne M c (by have := h.p; omega)

/-- The last step of a visit crosses no cut of the margin. -/
theorem cs_last {M : TM m n} {P γ : Int} {c : PConf m n} {q : Fin m} {t : Tape n}
    (h : Rep P c q t) (hγ : P ≤ γ) (hv : ∀ q' t', vstep M q t ≠ .more q' t') :
    Paste.cs M (Paste.upTo γ) 1 c = [] := by
  have hsame : Paste.upTo γ (next M c).p = Paste.upTo γ c.p := by
    cases hs : vstep M q t with
    | more q' t' => exact absurd hs (hv q' t')
    | halt =>
      have hh : halting M c := rep_halt h hs
      rw [next_of_halt hh]
    | back r w =>
      obtain ⟨_, _, h3, _⟩ := rep_back h hs
      have hp := h.p
      have hadj := next_p M c
      show decide ((next M c).p ≤ γ) = decide (c.p ≤ γ)
      rw [decide_eq_true (by omega), decide_eq_true (by omega)]
  rw [Paste.cs_succ_same 0 hsame]
  rfl

/-! ### The crossing sequences at two cuts in one pass -/

/-- Up to `k` steps of a visit, with the head on cell `p` of the margin, and
    the crossing sequences at the cuts before the cells `g1` and `g2`, latest
    first, added to `c1` and `c2`. -/
def vtr (M : TM m n) (g1 g2 : Nat) :
    Nat → Fin m → Tape n → Nat → List (Fin m) → List (Fin m) →
      Out m n × List (Fin m) × List (Fin m)
  | 0, q, t, _, c1, c2 => (.more q t, c1, c2)
  | k + 1, q, t, p, c1, c2 =>
    match M.trans q t.head with
    | .halt => (.halt, c1, c2)
    | .step w d q' =>
      match d with
      | .R =>
        if p + 1 = g1 then
          vtr M g1 g2 k q' ⟨w :: t.left, t.right.headD (blank n), t.right.tail⟩ (p + 1)
            (q' :: c1) c2
        else if p + 1 = g2 then
          vtr M g1 g2 k q' ⟨w :: t.left, t.right.headD (blank n), t.right.tail⟩ (p + 1)
            c1 (q' :: c2)
        else
          vtr M g1 g2 k q' ⟨w :: t.left, t.right.headD (blank n), t.right.tail⟩ (p + 1) c1 c2
      | .L =>
        match t.left with
        | [] => (.back q' (w :: t.right), c1, c2)
        | l :: ls =>
          if p = g1 then vtr M g1 g2 k q' ⟨ls, l, w :: t.right⟩ (p - 1) (q' :: c1) c2
          else if p = g2 then vtr M g1 g2 k q' ⟨ls, l, w :: t.right⟩ (p - 1) c1 (q' :: c2)
          else vtr M g1 g2 k q' ⟨ls, l, w :: t.right⟩ (p - 1) c1 c2

theorem cross_iff (p g : Nat) : decide (p + 1 < g) = decide (p < g) ↔ p + 1 ≠ g := by
  rw [decide_eq_decide]
  constructor
  · intro h e
    have := h.2 (by omega)
    omega
  · intro h
    exact ⟨fun h1 => by omega, fun h1 => by omega⟩

theorem cross_iff' (p g : Nat) : decide (p < g) = decide (p + 1 < g) ↔ p + 1 ≠ g := by
  rw [decide_eq_decide]
  constructor
  · intro h e
    have := h.1 (by omega)
    omega
  · intro h
    exact ⟨fun h1 => by omega, fun h1 => by omega⟩

theorem rev_cons {α : Type} (x : α) (l c : List α) : (x :: l).reverse ++ c = l.reverse ++ (x :: c) := by
  rw [List.reverse_cons, List.append_assoc]
  rfl

/-- `vtr` is the visit and its two crossing sequences. -/
theorem vtr_eq {M : TM m n} {g1 g2 : Nat} (hg : g1 ≠ g2) :
    ∀ (k : Nat) (q : Fin m) (t : Tape n) (p : Nat) (c1 c2 : List (Fin m)), p = t.left.length →
      vtr M g1 g2 k q t p c1 c2 =
        (vrun M k q t, (vcs M g1 k q t).reverse ++ c1, (vcs M g2 k q t).reverse ++ c2)
  | 0, q, t, p, c1, c2, _ => rfl
  | k + 1, q, t, p, c1, c2, hp => by
    cases hM : M.trans q t.head with
    | halt =>
      have hv := vstep_halt hM
      rw [vrun_succ_halt hv, vcs_halt hv, vcs_halt hv]
      simp only [vtr, hM]
      rfl
    | step w d q' =>
      cases d with
      | R =>
        have hv := vstep_R hM
        have hlen : (w :: t.left).length = t.left.length + 1 := rfl
        rw [vrun_succ_more hv]
        by_cases h1 : p + 1 = g1
        · have e : vtr M g1 g2 (k + 1) q t p c1 c2 =
              vtr M g1 g2 k q' ⟨w :: t.left, t.right.headD (blank n), t.right.tail⟩ (p + 1)
                (q' :: c1) c2 := by
            simp only [vtr, hM]
            exact if_pos h1
          rw [e, vtr_eq hg k q' _ (p + 1) (q' :: c1) c2 (by rw [hp]; rfl),
            vcs_more_cross (g := g1) hv (fun hc => (cross_iff _ _).1 hc (by rw [← hp]; exact h1)),
            vcs_more_same (g := g2) hv ((cross_iff _ _).2 (by rw [← hp, h1]; exact hg)),
            rev_cons]
        · by_cases h2 : p + 1 = g2
          · have e : vtr M g1 g2 (k + 1) q t p c1 c2 =
                vtr M g1 g2 k q' ⟨w :: t.left, t.right.headD (blank n), t.right.tail⟩ (p + 1)
                  c1 (q' :: c2) := by
              simp only [vtr, hM]
              rw [if_neg h1]
              exact if_pos h2
            rw [e, vtr_eq hg k q' _ (p + 1) c1 (q' :: c2) (by rw [hp]; rfl),
              vcs_more_same (g := g1) hv ((cross_iff _ _).2 (by rw [← hp]; exact h1)),
              vcs_more_cross (g := g2) hv
                (fun hc => (cross_iff _ _).1 hc (by rw [← hp]; exact h2)),
              rev_cons]
          · have e : vtr M g1 g2 (k + 1) q t p c1 c2 =
                vtr M g1 g2 k q' ⟨w :: t.left, t.right.headD (blank n), t.right.tail⟩ (p + 1)
                  c1 c2 := by
              simp only [vtr, hM]
              rw [if_neg h1]
              exact if_neg h2
            rw [e, vtr_eq hg k q' _ (p + 1) c1 c2 (by rw [hp]; rfl),
              vcs_more_same (g := g1) hv ((cross_iff _ _).2 (by rw [← hp]; exact h1)),
              vcs_more_same (g := g2) hv ((cross_iff _ _).2 (by rw [← hp]; exact h2))]
      | L =>
        cases hl : t.left with
        | nil =>
          have hv := vstep_L_nil hM hl
          rw [vrun_succ_back hv, vcs_back hv, vcs_back hv]
          simp only [vtr, hM, hl]
          rfl
        | cons l ls =>
          have hv := vstep_L_cons hM hl
          have hp' : p = ls.length + 1 := by rw [hp, hl]; rfl
          rw [vrun_succ_more hv]
          by_cases h1 : p = g1
          · have e : vtr M g1 g2 (k + 1) q t p c1 c2 =
                vtr M g1 g2 k q' ⟨ls, l, w :: t.right⟩ (p - 1) (q' :: c1) c2 := by
              simp only [vtr, hM, hl]
              exact if_pos h1
            rw [e, vtr_eq hg k q' _ (p - 1) (q' :: c1) c2 (by rw [hp']; rfl),
              vcs_more_cross (g := g1) hv (fun hc => by
                rw [hl] at hc
                exact (cross_iff' _ _).1 hc (by rw [← hp']; exact h1)),
              vcs_more_same (g := g2) hv (by
                rw [hl]
                exact (cross_iff' _ _).2 (by rw [← hp', h1]; exact hg)),
              rev_cons]
          · by_cases h2 : p = g2
            · have e : vtr M g1 g2 (k + 1) q t p c1 c2 =
                  vtr M g1 g2 k q' ⟨ls, l, w :: t.right⟩ (p - 1) c1 (q' :: c2) := by
                simp only [vtr, hM, hl]
                rw [if_neg h1]
                exact if_pos h2
              rw [e, vtr_eq hg k q' _ (p - 1) c1 (q' :: c2) (by rw [hp']; rfl),
                vcs_more_same (g := g1) hv (by
                  rw [hl]
                  exact (cross_iff' _ _).2 (by rw [← hp']; exact h1)),
                vcs_more_cross (g := g2) hv (fun hc => by
                  rw [hl] at hc
                  exact (cross_iff' _ _).1 hc (by rw [← hp']; exact h2)),
                rev_cons]
            · have e : vtr M g1 g2 (k + 1) q t p c1 c2 =
                  vtr M g1 g2 k q' ⟨ls, l, w :: t.right⟩ (p - 1) c1 c2 := by
                simp only [vtr, hM, hl]
                rw [if_neg h1]
                exact if_neg h2
              rw [e, vtr_eq hg k q' _ (p - 1) c1 c2 (by rw [hp']; rfl),
                vcs_more_same (g := g1) hv (by
                  rw [hl]
                  exact (cross_iff' _ _).2 (by rw [← hp']; exact h1)),
                vcs_more_same (g := g2) hv (by
                  rw [hl]
                  exact (cross_iff' _ _).2 (by rw [← hp']; exact h2))]

/-- The visit of `t`, from its first cell, with its crossing sequences at the
    cuts before the cells `g1` and `g2`. -/
def vtr0 (M : TM m n) (g1 g2 K : Nat) (q : Fin m) (t : Tape n) :
    Out m n × List (Fin m) × List (Fin m) :=
  vtr M g1 g2 K q t t.left.length [] []

theorem vtr0_spec {M : TM m n} {g1 g2 K : Nat} {q : Fin m} {t : Tape n} {o : Out m n}
    {c1 c2 : List (Fin m)} (hg : g1 ≠ g2) (h : vtr0 M g1 g2 K q t = (o, c1, c2)) (hc : c1 = c2) :
    vrun M K q t = o ∧ vcs M g1 K q t = vcs M g2 K q t := by
  unfold vtr0 at h
  rw [vtr_eq hg K q t _ [] [] rfl] at h
  injection h with e1 e2
  injection e2 with e2 e3
  rw [List.append_nil] at e2 e3
  refine ⟨e1, ?_⟩
  have : (vcs M g1 K q t).reverse = (vcs M g2 K q t).reverse := by rw [e2, e3, hc]
  exact List.reverse_inj.1 this

/-! ## Lemma P for a visit

A visit to the word `a s b` whose crossing sequences at the cuts before and
after `s` agree is, with `s` repeated, a visit to `a sʲ⁺¹ b` that ends the
same way. -/

omit [NeZero n] in
theorem iter_halting {M : TM m n} {c : PConf m n} (h : halting M c) : ∀ k, iter M k c = c
  | 0 => rfl
  | k + 1 => by
    show next M (iter M k c) = c
    rw [iter_halting h k]
    exact next_of_halt h

omit [NeZero n] in
/-- A run that reaches a configuration with the head elsewhere reaches it a
    first time, and has not halted before. -/
theorem reach_first {M : TM m n} {c E : PConf m n} {t : Nat} (h : iter M t c = E)
    (hne : E.p ≠ c.p) :
    ∃ t', (∀ i, i ≤ t' → ¬ halting M (iter M i c)) ∧ iter M (t' + 1) c = E := by
  obtain ⟨k, hk, hmin⟩ := exists_first (P := fun k => iter M k c = E) ⟨t, h⟩
  cases k with
  | zero =>
    have e : c = E := hk
    exact absurd (congrArg PConf.p e).symm hne
  | succ k =>
    refine ⟨k, fun i hi hh => ?_, hk⟩
    have e : iter M ((k + 1 - i) + i) c = iter M (k + 1 - i) (iter M i c) := iter_add M _ _ c
    have e2 : (k + 1 - i) + i = k + 1 := by omega
    rw [e2, iter_halting hh] at e
    exact hmin i (by omega) (e.symm.trans hk)

omit [NeZero n] in
/-- A run that reaches a configuration from which no run halts does not
    halt. -/
theorem never_of_reach {M : TM m n} {c E : PConf m n} {t : Nat} (h : iter M t c = E)
    (hE : ∀ i, ¬ halting M (iter M i E)) : ∀ i, ¬ halting M (iter M i c) := by
  intro i hh
  by_cases hi : i < t
  · have e : iter M ((t - i) + i) c = iter M (t - i) (iter M i c) := iter_add M _ _ c
    have e2 : (t - i) + i = t := by omega
    rw [e2, iter_halting hh, h] at e
    exact hE 0 (by show halting M E; rw [e]; exact hh)
  · have e : iter M ((i - t) + t) c = iter M (i - t) (iter M t c) := iter_add M _ _ c
    have e2 : (i - t) + t = i := by omega
    rw [e2, h] at e
    exact hE (i - t) (by rw [← e]; exact hh)

/-- The configuration `c` with its margin holding `w`. -/
def base (c : PConf m n) (w : List (Fin n)) : PConf m n :=
  ⟨c.q, c.p, put c.f c.p w⟩

theorem rep_base (c : PConf m n) (w : List (Fin n)) : Rep c.p (base c w) c.q (start w) :=
  rep_start (base c w) w (hold_put c.f c.p w)

/-- A configuration whose margin holds `a sʲ⁺¹ b` is the one whose margin
    holds `a s b`, with the stretch repeated. -/
theorem pump_base (c : PConf m n) (a s b : List (Fin n)) (hs : 0 < s.length) (j : Nat)
    (hc : Hold c.f c.p (a ++ pow s (j + 1) ++ b)) :
    Paste.pump (base c (a ++ s ++ b)) (c.p + a.length - 1) s.length j = c := by
  refine ext' (pump_q _ _ _ j) (Paste.pump_p _ _ _ j) fun x => ?_
  by_cases hx : x < c.p
  · rw [pump_f_le _ _ _ (show x ≤ c.p + (a.length : Int) - 1 + (s.length : Int) by omega)]
    exact put_lt _ _ _ hx
  · have e : x = c.p + (((x - c.p).toNat : Nat) : Int) := by omega
    rw [e, pump_hold (base c (a ++ s ++ b)) c.p a s b (hold_put _ _ _) j, hc]

/-- The two crossing sequences of the base run, from those of the visit. -/
theorem cs_base {M : TM m n} {c : PConf m n} {a s b : List (Fin n)} {k : Nat} {q1 : Fin m}
    {t1 : Tape n} (hk : vrun M k c.q (start (a ++ s ++ b)) = .more q1 t1)
    (hcs : vcs M a.length k c.q (start (a ++ s ++ b)) =
      vcs M (a.length + s.length) k c.q (start (a ++ s ++ b))) :
    Paste.cs M (Paste.upTo (c.p + a.length - 1)) k (base c (a ++ s ++ b)) =
      Paste.cs M (Paste.upTo (c.p + a.length - 1 + s.length)) k (base c (a ++ s ++ b)) := by
  rw [cs_vcs (g := a.length) rfl k _ _ _ (rep_base c _) q1 t1 hk,
    cs_vcs (g := a.length + s.length) (by omega) k _ _ _ (rep_base c _) q1 t1 hk]
  exact hcs

/-- **Lemma P, a visit that halts.** -/
theorem pump_halt {M : TM m n} {a s b : List (Fin n)} {K : Nat} (ha : 0 < a.length)
    (hs : 0 < s.length) (c : PConf m n)
    (hrun : vrun M K c.q (start (a ++ s ++ b)) = .halt)
    (hcs : vcs M a.length K c.q (start (a ++ s ++ b)) =
      vcs M (a.length + s.length) K c.q (start (a ++ s ++ b)))
    (j : Nat) (hc : Hold c.f c.p (a ++ pow s (j + 1) ++ b)) :
    ∃ t, halting M (iter M t c) := by
  obtain ⟨k, q1, t1, _, hk, hv, hg⟩ := vrun_end K c.q _ (fun q' t' h => by
    rw [hrun] at h
    exact nomatch h)
  rw [hrun] at hv
  rw [hg, hg] at hcs
  obtain ⟨_, hrep⟩ := run_more k _ _ _ (rep_base c (a ++ s ++ b)) q1 t1 hk
  have hh : halting M (iter M k (base c (a ++ s ++ b))) := rep_halt hrep hv
  obtain ⟨t, ht, _⟩ := Paste.pump_run M (base c (a ++ s ++ b)) (c.p + a.length - 1) s.length
    (by omega) k (show c.p ≤ c.p + (a.length : Int) - 1 by omega) (cs_base hk hcs) j
  rw [pump_base c a s b hs j hc] at ht
  exact ⟨t, by rw [ht]; exact Paste.pump_halting M _ _ _ (by omega) hh j⟩

/-- **Lemma P, a visit that comes back.** The visit to `a sʲ⁺¹ b` comes back
    in the same state, and where the visit to `a s b` left `w'` it leaves
    `w'` with the cells of `s` repeated. -/
theorem pump_back {M : TM m n} {a s b w' : List (Fin n)} {r : Fin m} {K : Nat}
    (ha : 0 < a.length) (hs : 0 < s.length) (c : PConf m n)
    (hrun : vrun M K c.q (start (a ++ s ++ b)) = .back r w')
    (hcs : vcs M a.length K c.q (start (a ++ s ++ b)) =
      vcs M (a.length + s.length) K c.q (start (a ++ s ++ b)))
    (hw : a.length + s.length ≤ w'.length)
    (j : Nat) (hc : Hold c.f c.p (a ++ pow s (j + 1) ++ b)) :
    ∃ t, (∀ i, i ≤ t → ¬ halting M (iter M i c)) ∧ (iter M (t + 1) c).q = r ∧
      (iter M (t + 1) c).p = c.p - 1 ∧
      Hold (iter M (t + 1) c).f c.p
        (w'.take a.length ++ pow ((w'.drop a.length).take s.length) (j + 1) ++
          (w'.drop a.length).drop s.length) ∧
      ∀ x, x < c.p → (iter M (t + 1) c).f x = c.f x := by
  obtain ⟨k, q1, t1, _, hk, hv, hg⟩ := vrun_end K c.q _ (fun q' t' h => by
    rw [hrun] at h
    exact nomatch h)
  rw [hrun] at hv
  rw [hg, hg] at hcs
  have hrep0 := rep_base c (a ++ s ++ b)
  obtain ⟨_, hrep⟩ := run_more k _ _ _ hrep0 q1 t1 hk
  have hkeep := more_keeps k _ _ _ hrep0 q1 t1 hk
  obtain ⟨_, hq, hp, hf⟩ := rep_back hrep hv
  have hlast : ∀ γ : Int, c.p ≤ γ →
      Paste.cs M (Paste.upTo γ) (k + 1) (base c (a ++ s ++ b)) =
        Paste.cs M (Paste.upTo γ) k (base c (a ++ s ++ b)) := by
    intro γ hγ
    rw [Paste.cs_add M (Paste.upTo γ) 1 k, cs_last hrep hγ (fun q' t' h => by
      rw [hv] at h
      exact nomatch h), List.append_nil]
  have hcs' : Paste.cs M (Paste.upTo (c.p + a.length - 1)) (k + 1) (base c (a ++ s ++ b)) =
      Paste.cs M (Paste.upTo (c.p + a.length - 1 + s.length)) (k + 1) (base c (a ++ s ++ b)) := by
    rw [hlast _ (by omega), hlast _ (by omega)]
    exact cs_base hk hcs
  obtain ⟨t, ht, _⟩ := Paste.pump_run M (base c (a ++ s ++ b)) (c.p + a.length - 1) s.length
    (by omega) (k + 1) (show c.p ≤ c.p + (a.length : Int) - 1 by omega) hcs' j
  rw [pump_base c a s b hs j hc] at ht
  -- The end of the base run.
  have he : iter M (k + 1) (base c (a ++ s ++ b)) = next M (iter M k (base c (a ++ s ++ b))) := rfl
  rw [he, pumpEnd_eq_pump _ _ _ (by rw [hp]; omega)] at ht
  have hsplit : w'.take a.length ++ (w'.drop a.length).take s.length ++
      (w'.drop a.length).drop s.length = w' := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hla : (w'.take a.length).length = a.length := by
    rw [List.length_take]
    omega
  have hls : ((w'.drop a.length).take s.length).length = s.length := by
    rw [List.length_take, List.length_drop]
    omega
  have hhold := pump_hold (next M (iter M k (base c (a ++ s ++ b)))) c.p (w'.take a.length)
    ((w'.drop a.length).take s.length) ((w'.drop a.length).drop s.length) (by
      rw [hsplit]
      exact hf) j
  rw [hla, hls] at hhold
  obtain ⟨t', hno, hE⟩ := reach_first ht (by
    rw [Paste.pump_p, hp]
    omega)
  refine ⟨t', hno, ?_, ?_, ?_, ?_⟩
  · rw [hE, pump_q]
    exact hq
  · rw [hE, Paste.pump_p]
    exact hp
  · rw [hE]
    exact hhold
  · intro x hx
    rw [hE, pump_f_le _ _ _ (by omega), next_f_of_ne M _ (by have := hrep.p; omega), hkeep x hx]
    exact put_lt _ _ _ hx

/-- **Lemma P, a visit that never comes back, beyond the stretch.** After
    `T` steps the run holds, from a cell beyond `s`, a zipper from which a
    stretch of the visit comes round further out. -/
theorem pump_beyond {M : TM m n} {a s b : List (Fin n)} {T I bb : Nat} {q1 q3 : Fin m}
    {tz tz' t3 : Tape n} (ha : 0 < a.length) (hs : 0 < s.length) (c : PConf m n)
    (hrun : vrun M T c.q (start (a ++ s ++ b)) = .more q3 t3)
    (hcs : vcs M a.length T c.q (start (a ++ s ++ b)) =
      vcs M (a.length + s.length) T c.q (start (a ++ s ++ b)))
    (hrep : Rep (c.p + I) (iter M T (base c (a ++ s ++ b))) q1 tz)
    (hI : a.length + s.length ≤ I) (hb : 0 < bb) (hloop : vrun M bb q1 tz = .more q1 tz')
    (hext : extB tz tz' = true)
    (j : Nat) (hc : Hold c.f c.p (a ++ pow s (j + 1) ++ b)) :
    ∀ i, ¬ halting M (iter M i c) := by
  obtain ⟨t, ht, _⟩ := Paste.pump_run M (base c (a ++ s ++ b)) (c.p + a.length - 1) s.length
    (by omega) T (show c.p ≤ c.p + (a.length : Int) - 1 by omega) (cs_base hrun hcs) j
  rw [pump_base c a s b hs j hc] at ht
  have hep := hrep.p
  obtain ⟨d, _, h1, h2, h3⟩ := pumpEnd_beyond (iter M T (base c (a ++ s ++ b)))
    (c.p + a.length - 1) s.length (by omega) (by omega) j
  have hR := rep_shift (γ := c.p + a.length - 1) hrep (by omega) h1 h2 h3
  exact never_of_reach ht fun i => never_of_loop hb hloop hext i _ _ hR

omit [NeZero n] in
/-- A run that stays on one side of a cut does there what it does whatever
    the other side holds. -/
theorem glue_stay (M : TM m n) (S : Int → Bool) (X : PConf m n) :
    ∀ (t : Nat) (a : PConf m n), Paste.cs M S t a = [] → S a.p = true →
      iter M t (Paste.glue S a X) = Paste.glue S (iter M t a) X ∧ S (iter M t a).p = true
  | 0, _, _, h => ⟨rfl, h⟩
  | t + 1, a, hcs, h => by
    by_cases hs : S (next M a).p = S a.p
    · rw [Paste.cs_succ_same t hs] at hcs
      obtain ⟨e1, e2⟩ := glue_stay M S X t (next M a) hcs (hs.trans h)
      rw [iter_succ', Paste.next_glue M S a X h, iter_succ']
      exact ⟨e1, e2⟩
    · rw [Paste.cs_succ_cross t hs] at hcs
      exact absurd hcs (List.cons_ne_nil _ _)

omit [NeZero n] in
theorem halting_glue (M : TM m n) (S : Int → Bool) (a X : PConf m n) (h : S a.p = true) :
    halting M (Paste.glue S a X) ↔ halting M a := by
  show M.trans a.q (if S a.p = true then a.f a.p else X.f a.p) = .halt ↔ _
  rw [if_pos h]
  exact Iff.rfl

/-- A zipper that a stretch of the visit brings back as it was, without the
    head crossing the cut before cell `g`: with anything beyond that cut, the
    run never halts. -/
theorem loop_before {M : TM m n} {P : Int} {g bb : Nat} {q1 : Fin m} {t1 t2 : Tape n}
    (X : PConf m n) (hb : 0 < bb) (hloop : vrun M bb q1 t1 = .more q1 t2)
    (hleft : t2.left = t1.left) (hhead : t2.head = t1.head) (hright : eqPad t2.right t1.right = true)
    (hpos : t1.left.length < g) (hcs : vcs M g bb q1 t1 = []) :
    ∀ (i : Nat) (e : PConf m n), Rep P e q1 t1 →
      ¬ halting M (iter M i (Paste.glue (Paste.upTo (P + g - 1)) e X)) := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro e he
    obtain ⟨hno, hrep2⟩ := run_more bb e q1 t1 he q1 t2 hloop
    have hcse : Paste.cs M (Paste.upTo (P + g - 1)) bb e = [] := by
      rw [cs_vcs rfl bb e q1 t1 he q1 t2 hloop]
      exact hcs
    have hS : Paste.upTo (P + g - 1) e.p = true := by
      have := he.p
      exact decide_eq_true (by omega)
    by_cases hi : i < bb
    · have hpre : Paste.cs M (Paste.upTo (P + g - 1)) i e = [] := by
        have e1 := Paste.cs_add M (Paste.upTo (P + g - 1)) (bb - i) i e
        rw [show i + (bb - i) = bb by omega, hcse] at e1
        exact (List.append_eq_nil_iff.1 e1.symm).1
      obtain ⟨e1, e2⟩ := glue_stay M _ X i e hpre hS
      rw [e1, halting_glue M _ _ X e2]
      exact hno i hi
    · obtain ⟨e1, _⟩ := glue_stay M _ X bb e hcse hS
      have e3 : iter M ((i - bb) + bb) (Paste.glue (Paste.upTo (P + g - 1)) e X) =
          iter M (i - bb) (iter M bb (Paste.glue (Paste.upTo (P + g - 1)) e X)) := iter_add M _ _ _
      have e4 : (i - bb) + bb = i := by omega
      rw [e4, e1] at e3
      rw [e3]
      have hrep1 : Rep P (iter M bb e) q1 t1 := by
        have hp2 := hrep2.p
        refine ⟨hrep2.q, by rw [hp2, hleft], hrep2.head.trans hhead, ?_, ?_⟩
        · intro k hk
          rw [← hleft]
          exact hrep2.left k (by rw [hleft]; exact hk)
        · intro k
          rw [hrep2.right k]
          exact getD_of_eqPad _ _ hright k
      exact ih (i - bb) (by omega) _ hrep1

/-- **Lemma P, a visit that never comes back, before the stretch.** After
    `T` steps the visit is on a zipper that a stretch of it brings back as it
    was, without the head reaching `s`. -/
theorem pump_before {M : TM m n} {a s b : List (Fin n)} {T bb : Nat} {q1 : Fin m}
    {t1 t2 : Tape n} (hs : 0 < s.length) (c : PConf m n)
    (hrun : vrun M T c.q (start (a ++ s ++ b)) = .more q1 t1)
    (hcs : vcs M a.length T c.q (start (a ++ s ++ b)) =
      vcs M (a.length + s.length) T c.q (start (a ++ s ++ b)))
    (hb : 0 < bb) (hloop : vrun M bb q1 t1 = .more q1 t2)
    (hleft : t2.left = t1.left) (hhead : t2.head = t1.head) (hright : eqPad t2.right t1.right = true)
    (hpos : t1.left.length < a.length) (hcs0 : vcs M a.length bb q1 t1 = [])
    (j : Nat) (hc : Hold c.f c.p (a ++ pow s (j + 1) ++ b)) :
    ∀ i, ¬ halting M (iter M i c) := by
  obtain ⟨t, ht, _⟩ := Paste.pump_run M (base c (a ++ s ++ b)) (c.p + a.length - 1) s.length
    (by omega) T (show c.p ≤ c.p + (a.length : Int) - 1 by omega) (cs_base hrun hcs) j
  rw [pump_base c a s b hs j hc] at ht
  obtain ⟨_, hrep⟩ := run_more T _ _ _ (rep_base c (a ++ s ++ b)) q1 t1 hrun
  have hep := hrep.p
  rw [pumpEnd_eq_pump _ _ _ (by omega)] at ht
  -- The repeated end is the end up to the first cut, with something beyond.
  have hglue : Paste.pump (iter M T (base c (a ++ s ++ b))) (c.p + a.length - 1) s.length j =
      Paste.glue (Paste.upTo (c.p + a.length - 1)) (iter M T (base c (a ++ s ++ b)))
        (Paste.pump (iter M T (base c (a ++ s ++ b))) (c.p + a.length - 1) s.length j) := by
    refine ext' (pump_q _ _ _ j) (Paste.pump_p _ _ _ j) fun x => ?_
    show _ = (if Paste.upTo (c.p + a.length - 1) x = true then _ else _)
    by_cases hx : x ≤ c.p + a.length - 1
    · rw [if_pos (show Paste.upTo (c.p + a.length - 1) x = true from decide_eq_true hx),
        pump_f_le _ _ _ (by omega)]
    · rw [if_neg (show ¬ Paste.upTo (c.p + a.length - 1) x = true by
        rw [show Paste.upTo (c.p + a.length - 1) x = false from decide_eq_false hx]
        decide)]
  rw [hglue] at ht
  exact never_of_reach ht fun i =>
    loop_before _ hb hloop hleft hhead hright hpos hcs0 i _ hrep

end Visit

end Sweeper

end Utmost
