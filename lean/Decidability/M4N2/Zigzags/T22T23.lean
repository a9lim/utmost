import Utmost.Steps
import Utmost.Local
import Utmost.Cell

/-!
# T22 and T23 of `(4, 2)`: what the two zigzags share

T22 `1LB---_1LC0RC_0RD0LA_0RB1RB` and T23 `1LB---_1LC0RC_0RD0LA_0RC1RB` differ only at `D` on 0
(`0RB` against `0RC`); `machine e` is T23 for `e = true` and T22 for `e = false`. This module
holds what their proofs share: the stopping set `N e` (T23's adds the right escape, `C` or `D`
on a 0 with blanks to the right), the single steps but `D0` (taken back by `Rank.Reaches.back`),
the views `Al`…`AV`, the left sweep's tokens (`eat`, `blk`, `hlt`, `turn`, `lsweep`), the list algebra of
`free`, `psi`, `val` and `len1`, and the last layer: `A` on a slot reaches a halt or `N` given
the machine's `Phase` lemma (`main`), every configuration does given its `Right` lemma
(`reaches_all`), and nothing in `N` halts given that `N` is `Closed` (`nonhalt`).

`Zigzags/T22.lean` and `Zigzags/T23.lean` prove the rest (the right sweep, whose tokens differ,
and the phase argument); see their docstrings for the two proofs.
-/

namespace Decidability.M4N2.Zigzags.T22T23

open Utmost

/-- Standard-format TM (4, 2): `1LB---_1LC0RC_0RD0LA_0R?1RB`, with `?` = `C` for `e` (T23) and
    `B` otherwise (T22). -/
def machine (e : Bool) : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R (if e then ⟨2, by omega⟩ else ⟨1, by omega⟩)
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

variable {e : Bool}

abbrev Sym := Fin 2

/-- The head of a half-tape, blank beyond its end. -/
def hd0 (l : List Sym) : Sym := l.headD 0

theorem sym_cases (x : Sym) : x = 0 ∨ x = 1 := by
  revert x; decide

/-! ## The closed set -/

/-- No two adjacent 1s. -/
def free : List Sym → Bool
  | [] => true
  | a :: l => (!decide (a = 1) || !decide (hd0 l = 1)) && free l

/-- Every cell blank. -/
def allZero : List Sym → Bool
  | [] => true
  | a :: l => decide (a = 0) && allZero l

/-- `Q`, no `11` left of the head (by state), and for T23 the right escape: `C` or `D` on a 0
    with nothing but blanks to its right. -/
def N (e : Bool) (q : Fin 4) (t : Tape 2) : Bool :=
  match q with
  | ⟨0, _⟩ => decide (t.head = 0) && free t.left
  | ⟨1, _⟩ => free t.left
  | ⟨2, _⟩ => bif e then free (t.head :: t.left) || (decide (t.head = 0) && allZero t.right)
      else free (t.head :: t.left)
  | _ => bif e then (decide (hd0 t.left = 0) && free t.left) ||
      (decide (t.head = 0) && allZero t.right) else decide (hd0 t.left = 0) && free t.left

/-! ## Steps -/

/-- The run from `(q, t)` halts or enters `N`. -/
def G (e : Bool) (q : Fin 4) (t : Tape 2) : Prop :=
  Rank.Reaches (machine e) (stopAt (N e)) (.running q t)

theorem g_N {q : Fin 4} {t : Tape 2} (h : N e q t = true) : G e q t := ⟨0, h⟩

theorem step_A0 (l r : List Sym) :
    step (machine e) (.running 0 ⟨l, 0, r⟩) = .running 1 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem g_A1 (l r : List Sym) : G e 0 ⟨l, 1, r⟩ := ⟨1, rfl⟩

theorem step_B0 (l r : List Sym) :
    step (machine e) (.running 1 ⟨l, 0, r⟩) = .running 2 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem step_B1 (l r : List Sym) :
    step (machine e) (.running 1 ⟨l, 1, r⟩) = .running 2 ⟨0 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_C0 (l r : List Sym) :
    step (machine e) (.running 2 ⟨l, 0, r⟩) = .running 3 ⟨0 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_C1 (l r : List Sym) :
    step (machine e) (.running 2 ⟨l, 1, r⟩) = .running 0 ⟨l.tail, hd0 l, 0 :: r⟩ := by
  cases l <;> rfl

theorem step_D1 (l r : List Sym) :
    step (machine e) (.running 3 ⟨l, 1, r⟩) = .running 1 ⟨1 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

/-! ## Views

`Al l r`: `A` on the first cell of `l` (nearest first), `r` to its right, and so for `Bl`,
`Cl`. `Br l w`: `B` on the first cell of `w`, `l` to its left, and so for `Cr`, `Dr`. `AV L R`:
`A` on a 0 (a *slot*), `L` to its left and `R` to its right. -/

def Al (e : Bool) (l r : List Sym) : Prop := G e 0 ⟨l.tail, hd0 l, r⟩
def Bl (e : Bool) (l r : List Sym) : Prop := G e 1 ⟨l.tail, hd0 l, r⟩
def Cl (e : Bool) (l r : List Sym) : Prop := G e 2 ⟨l.tail, hd0 l, r⟩
def Br (e : Bool) (l w : List Sym) : Prop := G e 1 ⟨l, hd0 w, w.tail⟩
def Cr (e : Bool) (l w : List Sym) : Prop := G e 2 ⟨l, hd0 w, w.tail⟩
def Dr (e : Bool) (l w : List Sym) : Prop := G e 3 ⟨l, hd0 w, w.tail⟩
def AV (e : Bool) (L R : List Sym) : Prop := G e 0 ⟨L, 0, R⟩

theorem al0 (l r : List Sym) (h : Bl e l (1 :: r)) : Al e (0 :: l) r := Rank.Reaches.back (step_A0 l r) h
theorem al1 (l r : List Sym) : Al e (1 :: l) r := g_A1 l r
theorem bl0 (l r : List Sym) (h : Cl e l (1 :: r)) : Bl e (0 :: l) r := Rank.Reaches.back (step_B0 l r) h
theorem bl1 (l r : List Sym) (h : Cr e (0 :: l) r) : Bl e (1 :: l) r := Rank.Reaches.back (step_B1 l r) h
theorem cl0 (l r : List Sym) (h : Dr e (0 :: l) r) : Cl e (0 :: l) r := Rank.Reaches.back (step_C0 l r) h
theorem cl1 (l r : List Sym) (h : Al e l (0 :: r)) : Cl e (1 :: l) r := Rank.Reaches.back (step_C1 l r) h
theorem br0 (l w : List Sym) (h : Cl e l (1 :: w)) : Br e l (0 :: w) := Rank.Reaches.back (step_B0 l w) h
theorem br1 (l w : List Sym) (h : Cr e (0 :: l) w) : Br e l (1 :: w) := Rank.Reaches.back (step_B1 l w) h
theorem cr0 (l w : List Sym) (h : Dr e (0 :: l) w) : Cr e l (0 :: w) := Rank.Reaches.back (step_C0 l w) h
theorem cr1 (l w : List Sym) (h : Al e l (0 :: w)) : Cr e l (1 :: w) := Rank.Reaches.back (step_C1 l w) h
theorem dr1 (l w : List Sym) (h : Br e (1 :: l) w) : Dr e l (1 :: w) := Rank.Reaches.back (step_D1 l w) h

/-- `B` on a blank read past the end of a list. -/
theorem br0' (l w : List Sym) (hw : hd0 w = 0) (h : Cl e l (1 :: w.tail)) : Br e l w := by
  cases w with
  | nil => exact br0 l [] h
  | cons a w => change a = 0 at hw; subst hw; exact br0 l w h

/-! ## Tokens

A left sweep, `A` on a slot, reads the cells to its left in tokens: a 1 is eaten (`eat`),
`0 1 0` is a block (`blk`), `0 1 1` halts (`hlt`) and `0 0` turns (`turn`). A token list is
nearest first, `false` an eat and `true` a block. -/

theorem eat (L R : List Sym) (h : AV e L (0 :: R)) : AV e (1 :: L) R :=
  al0 _ _ (bl1 _ _ (cr1 _ _ h))

theorem blk (L R : List Sym) (h : AV e L (0 :: 1 :: 1 :: R)) : AV e (0 :: 1 :: 0 :: L) R :=
  al0 _ _ (bl0 _ _ (cl1 _ _ h))

theorem hlt (L R : List Sym) : AV e (0 :: 1 :: 1 :: L) R :=
  al0 _ _ (bl0 _ _ (cl1 _ _ (al1 _ _)))

theorem turn (L R : List Sym) (h : Cr e (0 :: 1 :: 0 :: L) R) : AV e (0 :: 0 :: L) R :=
  al0 _ _ (bl0 _ _ (cl0 _ _ (dr1 _ _ (br1 _ _ h))))

/-- The cells of a token list, nearest first. -/
def tokL : List Bool → List Sym
  | [] => []
  | false :: ts => 1 :: tokL ts
  | true :: ts => 0 :: 1 :: 0 :: tokL ts

/-- What a left sweep over `ts` leaves on the right: `0` for an eat and `0 1 1` for a block,
    farthest token nearest. -/
def psi : List Bool → List Sym → List Sym
  | [], R => R
  | false :: ts, R => psi ts (0 :: R)
  | true :: ts, R => psi ts (0 :: 1 :: 1 :: R)

theorem lsweep : ∀ (ts : List Bool) (L R : List Sym), AV e L (psi ts R) → AV e (tokL ts ++ L) R
  | [], _, _, h => h
  | false :: ts, L, R, h => eat _ _ (lsweep ts L (0 :: R) h)
  | true :: ts, L, R, h => blk _ _ (lsweep ts L (0 :: 1 :: 1 :: R) h)

theorem t1 (P R : List Sym) (h : Al e P (0 :: R)) : Cr e P (1 :: R) := cr1 _ _ h

theorem t0 (P R : List Sym) (hR : hd0 R = 0) (h : AV e P (0 :: 1 :: R.tail)) :
    Cr e P (0 :: 1 :: R) :=
  cr0 _ _ (dr1 _ _ (br0' _ _ hR (cl1 _ _ h)))

/-! ## Lists -/

@[simp] theorem hd0_nil : hd0 [] = 0 := rfl
@[simp] theorem hd0_cons (a : Sym) (l : List Sym) : hd0 (a :: l) = a := rfl
@[simp] theorem free_nil : free [] = true := rfl
@[simp] theorem free_zero (l : List Sym) : free (0 :: l) = free l := by
  simp [free]

theorem free_one (l : List Sym) : free (1 :: l) = (!decide (hd0 l = 1) && free l) := by
  simp [free]

theorem free_cons_tail {a : Sym} {l : List Sym} (h : free (a :: l) = true) : free l = true := by
  simp only [free, Bool.and_eq_true] at h
  exact h.2

theorem free_tail {l : List Sym} (h : free l = true) : free l.tail = true := by
  cases l with
  | nil => rfl
  | cons a l => exact free_cons_tail h

theorem free_of_append : ∀ {l1 l2 : List Sym}, free (l1 ++ l2) = true → free l2 = true
  | [], _, h => h
  | _ :: _, _, h => free_of_append (free_cons_tail h)

@[simp] theorem free_cons_zero (a : Sym) (l : List Sym) : free (a :: 0 :: l) = free l := by
  rcases sym_cases a with rfl | rfl <;> simp [free]

@[simp] theorem tokL_append : ∀ (a b : List Bool), tokL (a ++ b) = tokL a ++ tokL b
  | [], _ => rfl
  | false :: a, b => by simp [tokL, tokL_append a b]
  | true :: a, b => by simp [tokL, tokL_append a b]

theorem psi_append : ∀ (a b : List Bool) (R : List Sym), psi (a ++ b) R = psi b (psi a R)
  | [], _, _ => rfl
  | false :: a, b, R => psi_append a b (0 :: R)
  | true :: a, b, R => psi_append a b (0 :: 1 :: 1 :: R)

theorem psi_out : ∀ (ts : List Bool) (R : List Sym), psi ts R = psi ts [] ++ R
  | [], _ => rfl
  | false :: ts, R => by
    show psi ts (0 :: R) = psi ts [0] ++ R
    rw [psi_out ts (0 :: R), psi_out ts [0]]; simp
  | true :: ts, R => by
    show psi ts (0 :: 1 :: 1 :: R) = psi ts [0, 1, 1] ++ R
    rw [psi_out ts (0 :: 1 :: 1 :: R), psi_out ts [0, 1, 1]]; simp

theorem psi_len : ∀ (ts : List Bool) (R : List Sym), (psi ts R).length = (tokL ts).length + R.length
  | [], _ => by simp [psi, tokL]
  | false :: ts, R => by
    show (psi ts (0 :: R)).length = (1 :: tokL ts).length + R.length
    rw [psi_len ts]; simp; omega
  | true :: ts, R => by
    show (psi ts (0 :: 1 :: 1 :: R)).length = (0 :: 1 :: 0 :: tokL ts).length + R.length
    rw [psi_len ts]; simp; omega

theorem tokL_rep_comm (k : Nat) (P : List Sym) :
    tokL (List.replicate k true) ++ 0 :: 1 :: 0 :: P = 0 :: 1 :: 0 :: (tokL (List.replicate k true) ++ P) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; simp [tokL, ih]

theorem tokL_rep_succ (k : Nat) (Y : List Sym) :
    tokL (List.replicate k true) ++ 0 :: 1 :: 0 :: Y = tokL (List.replicate (k + 1) true) ++ Y := by
  rw [List.replicate_succ', tokL_append]; simp [tokL]

theorem tokL_rep_len (k : Nat) : (tokL (List.replicate k true)).length = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; simp [tokL, ih]; omega

theorem free_rep (k : Nat) (l : List Sym) : free (tokL (List.replicate k true) ++ l) = free l := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; simp [tokL, ih]

theorem hd0_psi : ∀ (ts : List Bool) (R : List Sym), hd0 R = 0 → hd0 (psi ts R) = 0
  | [], _, h => h
  | false :: ts, R, _ => hd0_psi ts (0 :: R) rfl
  | true :: ts, R, _ => hd0_psi ts (0 :: 1 :: 1 :: R) rfl

/-- Eats never stand next to each other. -/
def iso : List Bool → Bool
  | [] => true
  | t :: l => (t || l.headD true) && iso l

theorem iso_of_free : ∀ (ts : List Bool) (y : List Sym), free (tokL ts ++ y) = true → iso ts = true
  | [], _, _ => rfl
  | true :: ts, y, h => by
    have h' : free (tokL ts ++ y) = true := by simpa [tokL] using h
    simp [iso, iso_of_free ts y h']
  | false :: ts, y, h => by
    have h1 : free (tokL ts ++ y) = true := free_cons_tail (by simpa [tokL] using h)
    have h2 : ts.headD true = true := by
      cases ts with
      | nil => rfl
      | cons t ts =>
        cases t with
        | true => rfl
        | false => simp [tokL, free_one] at h
    simp only [iso, iso_of_free ts y h1, h2, Bool.or_true, Bool.and_self]

/-- The three shapes of a token list with no two eats together: all blocks, one eat first, or
    a last eat that is not first (with a block before it). -/
theorem forms : ∀ ts : List Bool, iso ts = true →
    (∃ k, ts = List.replicate k true) ∨ (∃ k, ts = false :: List.replicate k true) ∨
      (∃ pre m, ts = pre ++ true :: false :: List.replicate m true)
  | [], _ => Or.inl ⟨0, rfl⟩
  | t :: ts, h => by
    simp only [iso, Bool.and_eq_true] at h
    rcases forms ts h.2 with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨pre, m, rfl⟩
    · cases t
      · exact Or.inr (Or.inl ⟨k, rfl⟩)
      · exact Or.inl ⟨k + 1, rfl⟩
    · cases t
      · simp at h
      · exact Or.inr (Or.inr ⟨[], k, rfl⟩)
    · exact Or.inr (Or.inr ⟨t :: pre, m, rfl⟩)

/-- A left sweep over a tape whose cells before a `1 1` hold no `1 1`: it eats down to the
    `1 1`, or halts on its first cell, or turns. -/
theorem lparse : ∀ (n : Nat) (x : List Sym), x.length ≤ n → free (x ++ [1]) = true →
    ∃ ts, x = tokL ts ∨ x = tokL ts ++ [0] ∨ ∃ x', x = tokL ts ++ 0 :: 0 :: x'
  | _, [], _, _ => ⟨[], Or.inl rfl⟩
  | n, a :: x, hn, hf => by
    rcases sym_cases a with rfl | rfl
    · cases x with
      | nil => exact ⟨[], Or.inr (Or.inl rfl)⟩
      | cons b x =>
        rcases sym_cases b with rfl | rfl
        · exact ⟨[], Or.inr (Or.inr ⟨x, rfl⟩)⟩
        · cases x with
          | nil => simp [free_one] at hf
          | cons c x =>
            rcases sym_cases c with rfl | rfl
            · match n, hn with
              | n + 1, hn =>
                obtain ⟨ts, h⟩ := lparse n x (by simp at hn; omega)
                  (by simpa [free_one] using hf)
                refine ⟨true :: ts, ?_⟩
                rcases h with rfl | rfl | ⟨x', rfl⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr ⟨x', rfl⟩)
            · simp [free_one] at hf
    · match n, hn with
      | n + 1, hn =>
        obtain ⟨ts, h⟩ := lparse n x (by simp at hn; omega) (free_cons_tail hf)
        refine ⟨false :: ts, ?_⟩
        rcases h with rfl | rfl | ⟨x', rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨x', rfl⟩)

/-! ## A lexicographic value, and the extent of a right half-tape -/

/-- The first `k` cells of `l` as a binary number, the first cell highest. -/
def val : Nat → List Sym → Nat
  | 0, _ => 0
  | k + 1, l => (hd0 l).val * 2 ^ k + val k l.tail

theorem val_lt : ∀ (k : Nat) (l : List Sym), val k l < 2 ^ k
  | 0, _ => by simp [val]
  | k + 1, l => by
    have h1 := val_lt k l.tail
    have h2 : (hd0 l).val ≤ 1 := by have := (hd0 l).isLt; omega
    simp only [val, Nat.pow_succ]
    have : (hd0 l).val * 2 ^ k ≤ 2 ^ k := by
      calc (hd0 l).val * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ h2
        _ = 2 ^ k := Nat.one_mul _
    omega

theorem val_up : ∀ (p : List Sym) (K : Nat) (u u' : List Sym), p.length < K →
    val K (p ++ 0 :: u) < val K (p ++ 1 :: u')
  | [], K, u, u', hK => by
    match K, hK with
    | k + 1, _ =>
      simp only [val, List.nil_append, hd0_cons, List.tail_cons]
      have := val_lt k u
      simp; omega
  | a :: p, K, u, u', hK => by
    match K, hK with
    | k + 1, hK =>
      simp only [val, List.cons_append, hd0_cons, List.tail_cons]
      have := val_up p k u u' (by simp at hK; omega)
      omega

/-- The length of a half-tape up to its last 1. -/
def len1 : List Sym → Nat
  | [] => 0
  | a :: l => if len1 l = 0 then (if a = 1 then 1 else 0) else len1 l + 1

theorem len1_cons_le (a : Sym) (l : List Sym) : len1 (a :: l) ≤ len1 l + 1 := by
  simp only [len1]; split <;> (try split) <;> omega

theorem len1_one (l : List Sym) : len1 (1 :: l) = len1 l + 1 := by
  simp only [len1]; split <;> simp_all

theorem len1_zero_pos {l : List Sym} (h : 0 < len1 l) : len1 (0 :: l) = len1 l + 1 := by
  simp only [len1]; split <;> simp_all

theorem len1_append_le : ∀ (l1 l2 : List Sym), len1 (l1 ++ l2) ≤ l1.length + len1 l2
  | [], _ => by simp
  | a :: l1, l2 => by
    have := len1_cons_le a (l1 ++ l2)
    have := len1_append_le l1 l2
    simp only [List.cons_append, List.length_cons]; omega

theorem len1_append_one : ∀ (l1 l2 : List Sym), len1 (l1 ++ 1 :: l2) = l1.length + 1 + len1 l2
  | [], l2 => by simp [len1_one]; omega
  | a :: l1, l2 => by
    have h := len1_append_one l1 l2
    simp only [List.cons_append, List.length_cons]
    simp only [len1]
    rw [h]; simp; omega

theorem len1_eq_zero : ∀ {l : List Sym}, len1 l = 0 → allZero l = true
  | [], _ => rfl
  | a :: l, h => by
    simp only [len1] at h
    split at h
    · rename_i h0
      split at h
      · simp at h
      · rename_i ha
        rcases sym_cases a with rfl | rfl
        · simp [allZero, len1_eq_zero h0]
        · exact absurd rfl ha
    · simp at h

theorem len1_pos {l : List Sym} (h : allZero l = false) : 0 < len1 l := by
  rcases Nat.eq_zero_or_pos (len1 l) with h0 | h0
  · rw [len1_eq_zero h0] at h; cases h
  · exact h0


theorem allZero_cons {a : Sym} {l : List Sym} (h : allZero (a :: l) = true) :
    a = 0 ∧ allZero l = true := by
  simp only [allZero, Bool.and_eq_true, decide_eq_true_eq] at h; exact h

theorem allZero_tail {l : List Sym} (h : allZero l = true) : hd0 l = 0 ∧ allZero l.tail = true := by
  cases l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l => exact allZero_cons h

/-- The left sweep eats a `1 1`. -/
theorem pend (ts : List Bool) (L R : List Sym) (h : AV e L (0 :: 0 :: psi ts R)) :
    AV e (tokL ts ++ 1 :: 1 :: L) R :=
  lsweep ts _ R (eat _ _ (eat _ _ h))

/-- The left sweep halts on a `0 1 1`. -/
theorem phalt (ts : List Bool) (L R : List Sym) : AV e ((tokL ts ++ [0]) ++ 1 :: 1 :: L) R := by
  rw [List.append_assoc]; exact lsweep ts _ R (hlt _ _)

/-- A half-tape holds no `1 1`, or splits at its first `1 1`. -/
theorem decomp : ∀ l : List Sym,
    free l = true ∨ ∃ x L', l = x ++ 1 :: 1 :: L' ∧ free (x ++ [1]) = true
  | [] => Or.inl rfl
  | a :: l => by
    by_cases h11 : a = 1 ∧ hd0 l = 1
    · obtain ⟨rfl, hl⟩ := h11
      cases l with
      | nil => simp at hl
      | cons b l =>
        change b = 1 at hl; subst hl
        exact Or.inr ⟨[], l, rfl, rfl⟩
    · rcases decomp l with hf | ⟨x, L', rfl, hf⟩
      · left
        rcases sym_cases a with rfl | rfl
        · simpa using hf
        · have : hd0 l ≠ 1 := fun h => h11 ⟨rfl, h⟩
          rw [free_one]; simp [this, hf]
      · right
        refine ⟨a :: x, L', rfl, ?_⟩
        rcases sym_cases a with rfl | rfl
        · simpa using hf
        · cases x with
          | nil => exact absurd ⟨rfl, rfl⟩ h11
          | cons b x =>
            have hb : b ≠ 1 := fun h => h11 ⟨rfl, h⟩
            show free (1 :: (b :: x ++ [1])) = true
            rw [free_one, Bool.and_eq_true]
            exact ⟨by show (!decide (b = 1)) = true; simp [hb], hf⟩

theorem fin4_cases (q : Fin 4) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
  revert q; decide

/-! ## Every run halts or enters `N`, given the machine's own lemmas -/

/-- The phase lemma each machine proves: `A` on a slot whose left side splits at its first
    `1 1`, with every slot beyond that `1 1` known to settle, reaches a halt or `N`. -/
def Phase (e : Bool) : Prop :=
  ∀ L : List Sym, (∀ R, AV e L (0 :: R)) →
    ∀ x R, free (x ++ [1]) = true → AV e (x ++ 1 :: 1 :: L) (0 :: R)

/-- `A` on a slot reaches a halt or `N`, by induction on the left side, one phase at a time. -/
theorem main (phase : Phase e) : ∀ (n : Nat) (l R : List Sym), l.length ≤ n → AV e l (0 :: R)
  | n, l, R, hn => by
    rcases decomp l with hf | ⟨x, L', rfl, hf⟩
    · apply g_N
      show (decide ((0 : Sym) = 0) && free l) = true
      simp [hf]
    · match n, hn with
      | n + 1, hn =>
        exact phase L' (fun R' => main phase n L' R' (by simp at hn; omega)) x R hf
      | 0, hn => simp at hn

theorem a_any (phase : Phase e) (P R : List Sym) : Al e P (0 :: R) := by
  cases P with
  | nil => exact main phase _ [] R (Nat.le_refl _)
  | cons p P =>
    rcases sym_cases p with rfl | rfl
    · exact main phase _ P R (Nat.le_refl _)
    · exact al1 _ _

theorem cl_any (phase : Phase e) (P R : List Sym) (h : Dr e (0 :: P.tail) R) : Cl e P R := by
  cases P with
  | nil => exact cl0 [] R h
  | cons p P =>
    rcases sym_cases p with rfl | rfl
    · exact cl0 P R h
    · exact cl1 P _ (a_any phase P _)

/-- The lemma each machine proves about `C`, `D` and `B` moving right. -/
def Right (e : Bool) : Prop :=
  ∀ (n : Nat) (R P : List Sym), R.length ≤ n → Cr e P R ∧ Dr e P R ∧ Br e P R

theorem all_reach (right_any : Right e) (q : Fin 4) (t : Tape 2) : G e q t := by
  obtain ⟨l, h, r⟩ := t
  rcases fin4_cases q with rfl | rfl | rfl | rfl
  · rcases sym_cases h with rfl | rfl
    · exact Rank.Reaches.back (step_A0 l r) (right_any _ (hd0 l :: 1 :: r) l.tail (Nat.le_refl _)).2.2
    · exact g_A1 l r
  · exact (right_any _ (h :: r) l (Nat.le_refl _)).2.2
  · exact (right_any _ (h :: r) l (Nat.le_refl _)).1
  · exact (right_any _ (h :: r) l (Nat.le_refl _)).2.1

theorem reaches_all (right_any : Right e) :
    ∀ c : Config 4 2, Rank.Reaches (machine e) (stopAt (N e)) c
  | .halted _ => ⟨0, rfl⟩
  | .running q t => all_reach right_any q t

/-! ## Nothing in `N` halts, given that `N` is closed -/

/-- `N` is closed: from a configuration in it, one step lands in it again. -/
def Closed (e : Bool) : Prop :=
  ∀ (q : Fin 4) (t : Tape 2), N e q t = true →
    ∃ q' t', step (machine e) (.running q t) = .running q' t' ∧ N e q' t' = true

theorem N_run (N_step : Closed e) : ∀ (k : Nat) (q : Fin 4) (t : Tape 2), N e q t = true →
    ∃ q' t', run (machine e) k (.running q t) = .running q' t' ∧ N e q' t' = true
  | 0, q, t, h => ⟨q, t, rfl, h⟩
  | k + 1, q, t, h => by
    obtain ⟨q', t', hst, h'⟩ := N_step q t h
    obtain ⟨q'', t'', hr, h''⟩ := N_run N_step k q' t' h'
    refine ⟨q'', t'', ?_, h''⟩
    show run (machine e) k (step (machine e) (.running q t)) = _
    rw [hst]; exact hr

theorem nonhalt (N_step : Closed e) (q : Fin 4) (t : Tape 2) (h : N e q t = true) :
    ¬ HaltsFrom (machine e) q t := by
  rintro ⟨k, hk⟩
  obtain ⟨q', t', hr, _⟩ := N_run N_step k q t h
  rw [hr] at hk
  exact absurd hk Bool.false_ne_true

end Decidability.M4N2.Zigzags.T22T23
