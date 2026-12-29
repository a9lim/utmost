import Utmost.Local
import Utmost.Cell

namespace Decidability.M4N2.Zigzags.T23

open Utmost

/-- Standard-format TM (4, 2): `1LB---_1LC0RC_0RD0LA_0RC1RB` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

abbrev Sym := Fin 2

/-- The head of a half-tape, blank beyond its end. -/
def hd0 (l : List Sym) : Sym := l.headD 0

theorem sym_cases (x : Sym) : x = 0 ∨ x = 1 := by
  revert x; decide

/-! ## The closed set -/

/-- No two adjacent 1s. -/
def free : List Sym → Bool
  | [] => true
  | a :: l => (a != 1 || hd0 l != 1) && free l

/-- Every cell blank. -/
def allZero : List Sym → Bool
  | [] => true
  | a :: l => a == 0 && allZero l

/-- `Q`, no `11` left of the head (by state), and the right escape: `C` or `D` on a 0 with
    nothing but blanks to its right. -/
def N (q : Fin 4) (t : Tape 2) : Bool :=
  match q with
  | ⟨0, _⟩ => t.head == 0 && free t.left
  | ⟨1, _⟩ => free t.left
  | ⟨2, _⟩ => free (t.head :: t.left) || (t.head == 0 && allZero t.right)
  | _ => (hd0 t.left == 0 && free t.left) || (t.head == 0 && allZero t.right)

/-! ## Steps -/

/-- The run from `(q, t)` halts or enters `N`. -/
def G (q : Fin 4) (t : Tape 2) : Prop :=
  Rank.Reaches machine (stopAt N) (.running q t)

/-- One step back. -/
theorem hs {q q' : Fin 4} {t t' : Tape 2} (hst : step machine (.running q t) = .running q' t')
    (h : G q' t') : G q t := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + 1, ?_⟩
  show stopAt N (run machine k (step machine (.running q t))) = true
  rw [hst]
  exact hk

theorem g_N {q : Fin 4} {t : Tape 2} (h : N q t = true) : G q t := ⟨0, h⟩

theorem step_A0 (l r : List Sym) :
    step machine (.running 0 ⟨l, 0, r⟩) = .running 1 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem g_A1 (l r : List Sym) : G 0 ⟨l, 1, r⟩ := ⟨1, rfl⟩

theorem step_B0 (l r : List Sym) :
    step machine (.running 1 ⟨l, 0, r⟩) = .running 2 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem step_B1 (l r : List Sym) :
    step machine (.running 1 ⟨l, 1, r⟩) = .running 2 ⟨0 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_C0 (l r : List Sym) :
    step machine (.running 2 ⟨l, 0, r⟩) = .running 3 ⟨0 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_C1 (l r : List Sym) :
    step machine (.running 2 ⟨l, 1, r⟩) = .running 0 ⟨l.tail, hd0 l, 0 :: r⟩ := by
  cases l <;> rfl

theorem step_D0 (l r : List Sym) :
    step machine (.running 3 ⟨l, 0, r⟩) = .running 2 ⟨0 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_D1 (l r : List Sym) :
    step machine (.running 3 ⟨l, 1, r⟩) = .running 1 ⟨1 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

/-! ## Views

`Al l r`: `A` on the first cell of `l` (nearest first), `r` to its right, and so for `Bl`,
`Cl`. `Br l w`: `B` on the first cell of `w`, `l` to its left, and so for `Cr`, `Dr`. `AV L R`:
`A` on a 0 (a *slot*), `L` to its left and `R` to its right. -/

def Al (l r : List Sym) : Prop := G 0 ⟨l.tail, hd0 l, r⟩
def Bl (l r : List Sym) : Prop := G 1 ⟨l.tail, hd0 l, r⟩
def Cl (l r : List Sym) : Prop := G 2 ⟨l.tail, hd0 l, r⟩
def Br (l w : List Sym) : Prop := G 1 ⟨l, hd0 w, w.tail⟩
def Cr (l w : List Sym) : Prop := G 2 ⟨l, hd0 w, w.tail⟩
def Dr (l w : List Sym) : Prop := G 3 ⟨l, hd0 w, w.tail⟩
def AV (L R : List Sym) : Prop := G 0 ⟨L, 0, R⟩

theorem al0 (l r : List Sym) (h : Bl l (1 :: r)) : Al (0 :: l) r := hs (step_A0 l r) h
theorem al1 (l r : List Sym) : Al (1 :: l) r := g_A1 l r
theorem bl0 (l r : List Sym) (h : Cl l (1 :: r)) : Bl (0 :: l) r := hs (step_B0 l r) h
theorem bl1 (l r : List Sym) (h : Cr (0 :: l) r) : Bl (1 :: l) r := hs (step_B1 l r) h
theorem cl0 (l r : List Sym) (h : Dr (0 :: l) r) : Cl (0 :: l) r := hs (step_C0 l r) h
theorem cl1 (l r : List Sym) (h : Al l (0 :: r)) : Cl (1 :: l) r := hs (step_C1 l r) h
theorem br0 (l w : List Sym) (h : Cl l (1 :: w)) : Br l (0 :: w) := hs (step_B0 l w) h
theorem br1 (l w : List Sym) (h : Cr (0 :: l) w) : Br l (1 :: w) := hs (step_B1 l w) h
theorem cr0 (l w : List Sym) (h : Dr (0 :: l) w) : Cr l (0 :: w) := hs (step_C0 l w) h
theorem cr1 (l w : List Sym) (h : Al l (0 :: w)) : Cr l (1 :: w) := hs (step_C1 l w) h
theorem dr0 (l w : List Sym) (h : Cr (0 :: l) w) : Dr l (0 :: w) := hs (step_D0 l w) h
theorem dr1 (l w : List Sym) (h : Br (1 :: l) w) : Dr l (1 :: w) := hs (step_D1 l w) h

/-- `B` on a blank read past the end of a list. -/
theorem br0' (l w : List Sym) (hw : hd0 w = 0) (h : Cl l (1 :: w.tail)) : Br l w := by
  have := br0 l w.tail h
  cases w with
  | nil => exact this
  | cons a w => change a = 0 at hw; subst hw; exact this

/-! ## Tokens

A left sweep, `A` on a slot, reads the cells to its left in tokens: a 1 is eaten (`eat`),
`0 1 0` is a block (`blk`), `0 1 1` halts (`hlt`) and `0 0` turns (`turn`). A token list is
nearest first, `false` an eat and `true` a block. -/

theorem eat (L R : List Sym) (h : AV L (0 :: R)) : AV (1 :: L) R :=
  al0 _ _ (bl1 _ _ (cr1 _ _ h))

theorem blk (L R : List Sym) (h : AV L (0 :: 1 :: 1 :: R)) : AV (0 :: 1 :: 0 :: L) R :=
  al0 _ _ (bl0 _ _ (cl1 _ _ h))

theorem hlt (L R : List Sym) : AV (0 :: 1 :: 1 :: L) R :=
  al0 _ _ (bl0 _ _ (cl1 _ _ (al1 _ _)))

theorem turn (L R : List Sym) (h : Cr (0 :: 1 :: 0 :: L) R) : AV (0 :: 0 :: L) R :=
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

theorem lsweep : ∀ (ts : List Bool) (L R : List Sym), AV L (psi ts R) → AV (tokL ts ++ L) R
  | [], _, _, h => h
  | false :: ts, L, R, h => eat _ _ (lsweep ts L (0 :: R) h)
  | true :: ts, L, R, h => blk _ _ (lsweep ts L (0 :: 1 :: 1 :: R) h)

/-! The right sweep, `C` moving right: `0 0` passes, `0 1 1` passes as `0 1 0`, `1` turns left
(`t1`), `0 1 0` turns left as `0 0 1` (`t0`), and blanks for ever escape. A right token list is
nearest first, `false` for `0 0` and `true` for `0 1 1`. -/

def tokR : List Bool → List Sym
  | [] => []
  | false :: ss => 0 :: 0 :: tokR ss
  | true :: ss => 0 :: 1 :: 1 :: tokR ss

/-- What a right sweep over `ss` leaves behind it, pushed onto `P`. -/
def chi : List Bool → List Sym → List Sym
  | [], P => P
  | false :: ss, P => chi ss (0 :: 0 :: P)
  | true :: ss, P => chi ss (0 :: 1 :: 0 :: P)

theorem rsweep : ∀ (ss : List Bool) (P R : List Sym), Cr (chi ss P) R → Cr P (tokR ss ++ R)
  | [], _, _, h => h
  | false :: ss, P, R, h => cr0 _ _ (dr0 _ _ (rsweep ss (0 :: 0 :: P) R h))
  | true :: ss, P, R, h => cr0 _ _ (dr1 _ _ (br1 _ _ (rsweep ss (0 :: 1 :: 0 :: P) R h)))

theorem t1 (P R : List Sym) (h : Al P (0 :: R)) : Cr P (1 :: R) := cr1 _ _ h

theorem t0 (P R : List Sym) (hR : hd0 R = 0) (h : AV P (0 :: 1 :: R.tail)) :
    Cr P (0 :: 1 :: R) :=
  cr0 _ _ (dr1 _ _ (br0' _ _ hR (cl1 _ _ h)))

theorem esc (P R : List Sym) (hR : allZero R = true) : Cr P R := by
  apply g_N
  cases R with
  | nil =>
    show (free ((0 : Sym) :: P) || ((0 : Sym) == 0 && allZero [])) = true
    simp [allZero]
  | cons a R =>
    simp only [allZero, Bool.and_eq_true, beq_iff_eq] at hR
    obtain ⟨rfl, hR⟩ := hR
    show (free ((0 : Sym) :: P) || ((0 : Sym) == 0 && allZero R)) = true
    simp [hR]

/-! ## Lists -/

@[simp] theorem hd0_nil : hd0 [] = 0 := rfl
@[simp] theorem hd0_cons (a : Sym) (l : List Sym) : hd0 (a :: l) = a := rfl
@[simp] theorem free_nil : free [] = true := rfl
@[simp] theorem free_zero (l : List Sym) : free (0 :: l) = free l := by
  simp [free]

theorem free_one (l : List Sym) : free (1 :: l) = (hd0 l != 1 && free l) := by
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
  | _ :: l1, _, h => free_of_append (free_cons_tail h)

@[simp] theorem free_cons_zero (a : Sym) (l : List Sym) : free (a :: 0 :: l) = free l := by
  rcases sym_cases a with rfl | rfl <;> simp [free]

@[simp] theorem tokL_append : ∀ (a b : List Bool), tokL (a ++ b) = tokL a ++ tokL b
  | [], _ => rfl
  | false :: a, b => by simp [tokL, tokL_append a b]
  | true :: a, b => by simp [tokL, tokL_append a b]

@[simp] theorem tokR_append : ∀ (a b : List Bool), tokR (a ++ b) = tokR a ++ tokR b
  | [], _ => rfl
  | false :: a, b => by simp [tokR, tokR_append a b]
  | true :: a, b => by simp [tokR, tokR_append a b]

theorem psi_append : ∀ (a b : List Bool) (R : List Sym), psi (a ++ b) R = psi b (psi a R)
  | [], _, _ => rfl
  | false :: a, b, R => psi_append a b (0 :: R)
  | true :: a, b, R => psi_append a b (0 :: 1 :: 1 :: R)

theorem chi_append : ∀ (a b : List Bool) (P : List Sym), chi (a ++ b) P = chi b (chi a P)
  | [], _, _ => rfl
  | false :: a, b, P => chi_append a b (0 :: 0 :: P)
  | true :: a, b, P => chi_append a b (0 :: 1 :: 0 :: P)

theorem psi_out : ∀ (ts : List Bool) (R : List Sym), psi ts R = psi ts [] ++ R
  | [], _ => rfl
  | false :: ts, R => by
    show psi ts (0 :: R) = psi ts [0] ++ R
    rw [psi_out ts (0 :: R), psi_out ts [0]]; simp
  | true :: ts, R => by
    show psi ts (0 :: 1 :: 1 :: R) = psi ts [0, 1, 1] ++ R
    rw [psi_out ts (0 :: 1 :: 1 :: R), psi_out ts [0, 1, 1]]; simp

theorem chi_out : ∀ (ss : List Bool) (P : List Sym), chi ss P = chi ss [] ++ P
  | [], _ => rfl
  | false :: ss, P => by
    show chi ss (0 :: 0 :: P) = chi ss [0, 0] ++ P
    rw [chi_out ss (0 :: 0 :: P), chi_out ss [0, 0]]; simp
  | true :: ss, P => by
    show chi ss (0 :: 1 :: 0 :: P) = chi ss [0, 1, 0] ++ P
    rw [chi_out ss (0 :: 1 :: 0 :: P), chi_out ss [0, 1, 0]]; simp

theorem psi_len : ∀ (ts : List Bool) (R : List Sym), (psi ts R).length = (tokL ts).length + R.length
  | [], _ => by simp [psi, tokL]
  | false :: ts, R => by
    show (psi ts (0 :: R)).length = (1 :: tokL ts).length + R.length
    rw [psi_len ts]; simp; omega
  | true :: ts, R => by
    show (psi ts (0 :: 1 :: 1 :: R)).length = (0 :: 1 :: 0 :: tokL ts).length + R.length
    rw [psi_len ts]; simp; omega

theorem chi_len : ∀ (ss : List Bool) (P : List Sym), (chi ss P).length = (tokR ss).length + P.length
  | [], _ => by simp [chi, tokR]
  | false :: ss, P => by
    show (chi ss (0 :: 0 :: P)).length = (0 :: 0 :: tokR ss).length + P.length
    rw [chi_len ss]; simp; omega
  | true :: ss, P => by
    show (chi ss (0 :: 1 :: 0 :: P)).length = (0 :: 1 :: 1 :: tokR ss).length + P.length
    rw [chi_len ss]; simp; omega

theorem tokR_rep_comm (k : Nat) (R : List Sym) :
    tokR (List.replicate k true) ++ 0 :: 1 :: 1 :: R = 0 :: 1 :: 1 :: (tokR (List.replicate k true) ++ R) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; simp [tokR, ih]

theorem tokL_rep_comm (k : Nat) (P : List Sym) :
    tokL (List.replicate k true) ++ 0 :: 1 :: 0 :: P = 0 :: 1 :: 0 :: (tokL (List.replicate k true) ++ P) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; simp [tokL, ih]

theorem psi_rep : ∀ (k : Nat) (R : List Sym), psi (List.replicate k true) R = tokR (List.replicate k true) ++ R
  | 0, _ => rfl
  | k + 1, R => by
    rw [List.replicate_succ]
    show psi (List.replicate k true) (0 :: 1 :: 1 :: R) = _
    rw [psi_rep k, tokR_rep_comm]; rfl

theorem chi_rep : ∀ (k : Nat) (P : List Sym), chi (List.replicate k true) P = tokL (List.replicate k true) ++ P
  | 0, _ => rfl
  | k + 1, P => by
    rw [List.replicate_succ]
    show chi (List.replicate k true) (0 :: 1 :: 0 :: P) = _
    rw [chi_rep k, tokL_rep_comm]; rfl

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

theorem free_chi : ∀ (ss : List Bool) (P : List Sym), free (chi ss P) = free P
  | [], _ => rfl
  | false :: ss, P => by show free (chi ss (0 :: 0 :: P)) = free P; rw [free_chi ss]; simp
  | true :: ss, P => by show free (chi ss (0 :: 1 :: 0 :: P)) = free P; rw [free_chi ss]; simp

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

/-- A right sweep: it escapes, or reads tokens up to a `1` or a `0 1 0`. -/
theorem rparse : ∀ (n : Nat) (R : List Sym), R.length ≤ n →
    ∃ ss R₂, R = tokR ss ++ R₂ ∧ (allZero R₂ = true ∨ (∃ R', R₂ = 1 :: R') ∨
      (∃ R', R₂ = 0 :: 1 :: R' ∧ hd0 R' = 0))
  | _, [], _ => ⟨[], [], rfl, Or.inl rfl⟩
  | n, a :: R, hn => by
    rcases sym_cases a with rfl | rfl
    · cases R with
      | nil => exact ⟨[], [0], rfl, Or.inl rfl⟩
      | cons b R =>
        rcases sym_cases b with rfl | rfl
        · match n, hn with
          | n + 2, hn =>
            obtain ⟨ss, R₂, rfl, h⟩ := rparse n R (by simp at hn; omega)
            by_cases hz : allZero (tokR ss ++ R₂) = true
            · exact ⟨[], 0 :: 0 :: (tokR ss ++ R₂), rfl, Or.inl (by simp [allZero, hz])⟩
            · exact ⟨false :: ss, R₂, rfl, h⟩
          | 1, hn => simp at hn
          | 0, hn => simp at hn
        · cases R with
          | nil => exact ⟨[], [0, 1], rfl, Or.inr (Or.inr ⟨[], rfl, rfl⟩)⟩
          | cons c R =>
            rcases sym_cases c with rfl | rfl
            · exact ⟨[], 0 :: 1 :: 0 :: R, rfl, Or.inr (Or.inr ⟨0 :: R, rfl, rfl⟩)⟩
            · match n, hn with
              | n + 3, hn =>
                obtain ⟨ss, R₂, rfl, h⟩ := rparse n R (by simp at hn; omega)
                exact ⟨true :: ss, R₂, rfl, h⟩
              | 2, hn => simp at hn
              | 1, hn => simp at hn
              | 0, hn => simp at hn
    · exact ⟨[], 1 :: R, rfl, Or.inr (Or.inl ⟨R, rfl⟩)⟩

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

/-! ## Cycles

A *cycle* runs from `A` on a slot through a left sweep, its turn, a right sweep and its turn, to
the next `A`. The left sweep's tokens have no two eats together (`iso`), so they have one of the
shapes of `forms`, and each shape fixes where the right sweep goes. -/

/-- Case (i): the last eat is not the first token. The right sweep crosses the blocks after it,
    then the eat's `0` with the first cell of the block before it, and turns on that block's `1`. -/
theorem cyc_c (pre : List Bool) (m : Nat) (Y R : List Sym)
    (h : AV (0 :: (tokL (List.replicate (m + 1) true) ++ Y)) (0 :: 1 :: psi pre R)) :
    AV (tokL (pre ++ true :: false :: List.replicate m true) ++ 0 :: 0 :: Y) R := by
  apply lsweep
  apply turn
  have e1 : psi (pre ++ true :: false :: List.replicate m true) R
      = tokR (List.replicate m true ++ [false]) ++ 1 :: 1 :: psi pre R := by
    rw [psi_append]
    show psi (List.replicate m true) (0 :: 0 :: 1 :: 1 :: psi pre R) = _
    rw [psi_rep, tokR_append]; simp [tokR]
  rw [e1]
  apply rsweep
  have e2 : chi (List.replicate m true ++ [false]) (0 :: 1 :: 0 :: Y)
      = 0 :: 0 :: (tokL (List.replicate (m + 1) true) ++ Y) := by
    rw [chi_append, chi_rep, tokL_rep_succ]; rfl
  rw [e2]
  exact t1 _ _ h

/-- Case (ii), all blocks: the right sweep crosses them and goes on into `R`. -/
theorem cyc_a (k : Nat) (Y R : List Sym)
    (h : Cr (tokL (List.replicate (k + 1) true) ++ Y) R) :
    AV (tokL (List.replicate k true) ++ 0 :: 0 :: Y) R := by
  apply lsweep; apply turn; rw [psi_rep]; apply rsweep; rw [chi_rep, tokL_rep_succ]; exact h

/-- Case (ii), an eat first: the right sweep crosses the blocks, then the eat's `0` with the
    slot's right neighbour (a 0), and goes on into the rest. -/
theorem cyc_b (k : Nat) (Y R : List Sym)
    (h : Cr (0 :: 0 :: (tokL (List.replicate (k + 1) true) ++ Y)) R) :
    AV (tokL (false :: List.replicate k true) ++ 0 :: 0 :: Y) (0 :: R) := by
  apply lsweep; apply turn
  have e1 : psi (false :: List.replicate k true) (0 :: R)
      = tokR (List.replicate k true ++ [false]) ++ R := by
    show psi (List.replicate k true) (0 :: 0 :: R) = _
    rw [psi_rep, tokR_append]; simp [tokR]
  rw [e1]; apply rsweep
  have e2 : chi (List.replicate k true ++ [false]) (0 :: 1 :: 0 :: Y)
      = 0 :: 0 :: (tokL (List.replicate (k + 1) true) ++ Y) := by
    rw [chi_append, chi_rep, tokL_rep_succ]; rfl
  rw [e2]; exact h

/-- The left sweep eats a `1 1`. -/
theorem pend (ts : List Bool) (L R : List Sym) (h : AV L (0 :: 0 :: psi ts R)) :
    AV (tokL ts ++ 1 :: 1 :: L) R :=
  lsweep ts _ R (eat _ _ (eat _ _ h))

/-- The left sweep halts on a `0 1 1`. -/
theorem phalt (ts : List Bool) (L R : List Sym) : AV ((tokL ts ++ [0]) ++ 1 :: 1 :: L) R := by
  rw [List.append_assoc]; exact lsweep ts _ R (hlt _ _)

/-- What a right sweep leaves behind it at a turn on `0 1 0` past the last 1: some blocks, then
    nothing more, or a `0 0`. -/
def cleanForm (x : List Sym) : Prop :=
  ∃ a z, x = tokL (List.replicate a true) ++ z ∧ (0 < a ∨ ∃ z', z = 0 :: 0 :: z')

theorem cleanForm_chi : ∀ (ss : List Bool) (P : List Sym), cleanForm P → cleanForm (chi ss P)
  | [], _, h => h
  | false :: ss, P, _ => cleanForm_chi ss _ ⟨0, 0 :: 0 :: P, rfl, Or.inr ⟨P, rfl⟩⟩
  | true :: ss, P, ⟨a, z, hP, ha⟩ => by
    refine cleanForm_chi ss _ ⟨a + 1, z, ?_, Or.inl (Nat.succ_pos a)⟩
    rw [hP, List.replicate_succ]; rfl

theorem allZero_cons {a : Sym} {l : List Sym} (h : allZero (a :: l) = true) :
    a = 0 ∧ allZero l = true := by
  simp only [allZero, Bool.and_eq_true, beq_iff_eq] at h; exact h

theorem allZero_tail {l : List Sym} (h : allZero l = true) : hd0 l = 0 ∧ allZero l.tail = true := by
  cases l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l => exact allZero_cons h

/-! ## A phase

Fix the nearest `1 1` left of the slot and what lies beyond it, `L`. Until the left sweep eats
that `1 1` it never reads past it, so the configurations of the phase are `A` on a slot with
`x ++ 1 :: 1 :: L` to its left, `x` holding no `1 1` and not ending in 1 (`free (x ++ [1])`).
`hEnd` is what happens after the phase. -/

section Phase

variable (L : List Sym) (hEnd : ∀ R, AV L (0 :: R))

include hEnd

/-- The glider: `x = 0 0 1 …` with `0 1 0` to the right of the slot turns at once and turns back
    on that `0 1 0`, one cell to the right (`0 1 0 1 …` and `0 1 …`); then the left sweep reads a
    block and an eat, so case (i), and the next `A` is back in the first shape at least two cells
    left of where it was. -/
theorem glider : ∀ (n : Nat) (y R : List Sym), y.length ≤ n →
    free ((0 :: 0 :: 1 :: y) ++ [1]) = true → hd0 R = 0 →
    AV ((0 :: 0 :: 1 :: y) ++ 1 :: 1 :: L) (0 :: 1 :: R) := by
  intro n
  induction n with
  | zero =>
    intro y R hy hf _
    have : y = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [free_one] at hf
  | succ n ih =>
    intro y R hy hf hR
    show AV (0 :: 0 :: (1 :: (y ++ 1 :: 1 :: L))) (0 :: 1 :: R)
    apply turn; apply t0 _ _ hR
    have hfy : free (y ++ [1]) = true := by
      have : free (1 :: (y ++ [1])) = true := by simpa using hf
      exact free_cons_tail this
    obtain ⟨ts, hts⟩ := lparse y.length y (Nat.le_refl _) hfy
    rcases hts with rfl | rfl | ⟨x', rfl⟩
    · exact pend (true :: false :: ts) L _ (hEnd _)
    · have := phalt (true :: false :: ts) L (0 :: 1 :: R.tail)
      simpa [tokL, List.append_assoc] using this
    · have hiso : iso (true :: false :: ts) = true := by
        apply iso_of_free _ (0 :: 0 :: x' ++ [1])
        have : free (1 :: (tokL ts ++ 0 :: 0 :: x' ++ [1])) = true := by simpa using hf
        simpa [tokL, List.append_assoc] using this
      rcases forms _ hiso with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨pre, m, hk⟩
      · have : false ∈ List.replicate k true := by rw [← hk]; simp
        simp at this
      · simp at hk
      · have e : 0 :: 1 :: 0 :: 1 :: ((tokL ts ++ 0 :: 0 :: x') ++ 1 :: 1 :: L)
            = tokL (pre ++ true :: false :: List.replicate m true) ++ 0 :: 0 :: (x' ++ 1 :: 1 :: L) := by
          rw [← hk]; simp [tokL, List.append_assoc]
        rw [e]
        apply cyc_c
        have hlen := congrArg (fun l => (tokL l).length) hk
        simp only [tokL_append, List.length_append, tokL, List.length_cons, tokL_rep_len] at hlen
        have hx' : free (x' ++ [1]) = true := by
          have : free (tokL ts ++ 0 :: 0 :: (x' ++ [1])) = true := by
            simpa [List.append_assoc] using hfy
          simpa using free_of_append this
        have := ih (0 :: (tokL (List.replicate m true) ++ x')) (psi pre (0 :: 1 :: R.tail))
          (by simp [tokL_rep_len] at hy ⊢; omega)
          (by simp [List.append_assoc, free_rep, hx'])
          (hd0_psi pre _ rfl)
        rw [List.replicate_succ]
        simpa [tokL, List.append_assoc] using this

/-- The clean bouncer after a growth: blocks `0 1 0` behind the slot, then `z`, and only `0 1`
    to the right. Each `0 0` that heads `z` becomes one more block, the slot moving one cell to
    the right; anything else ends the phase, halts, or breaks into the glider. -/
theorem clean : ∀ (n a : Nat) (z R₃ : List Sym), z.length ≤ n →
    free ((tokL (List.replicate a true) ++ z) ++ [1]) = true →
    (0 < a ∨ ∃ z', z = 0 :: 0 :: z') → allZero R₃ = true →
    AV ((tokL (List.replicate a true) ++ z) ++ 1 :: 1 :: L) (0 :: 1 :: R₃) := by
  intro n
  induction n with
  | zero =>
    intro a z R₃ hz _ _ _
    have : z = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [List.append_nil]; exact pend _ L _ (hEnd _)
  | succ n ih =>
    intro a z R₃ hz hf ha hR
    have hfz : free (z ++ [1]) = true := by
      rw [List.append_assoc, free_rep] at hf; exact hf
    match z, hz, hf, ha, hfz with
    | [], _, _, _, _ => rw [List.append_nil]; exact pend _ L _ (hEnd _)
    | [b], hz, hf, ha, hfz =>
      rcases sym_cases b with rfl | rfl
      · exact phalt _ L _
      · simp [free_one] at hfz
    | b :: c :: z', hz, hf, ha, hfz =>
      rcases sym_cases b with rfl | rfl
      · rcases sym_cases c with rfl | rfl
        · -- a growth
          rw [List.append_assoc, List.cons_append, List.cons_append]
          apply cyc_a
          apply t0 _ _ (allZero_tail hR).1
          have := ih (a + 1) z' R₃.tail (by simp at hz; omega)
            (by rw [List.append_assoc, free_rep]
                simpa using hfz)
            (Or.inl (Nat.succ_pos a)) (allZero_tail hR).2
          rw [List.append_assoc] at this; exact this
        · cases z' with
          | nil => simp [free_one] at hfz
          | cons d z' =>
            rcases sym_cases d with rfl | rfl
            · -- one more block
              have e : tokL (List.replicate a true) ++ 0 :: 1 :: 0 :: z'
                  = tokL (List.replicate (a + 1) true) ++ z' := tokL_rep_succ a z'
              rw [e]
              refine ih (a + 1) z' R₃ (by simp at hz; omega) ?_ (Or.inl (Nat.succ_pos a)) hR
              rw [← e]; exact hf
            · simp [free_one] at hfz
      · -- an eat after the blocks: case (i), into the glider
        have ha' : 0 < a := by
          rcases ha with ha | ⟨z'', hz''⟩
          · exact ha
          · simp at hz''
        have hfz' : free ((c :: z') ++ [1]) = true := free_cons_tail hfz
        obtain ⟨ts, hts⟩ := lparse _ (c :: z') (Nat.le_refl _) hfz'
        rcases hts with hts | hts | ⟨x', hts⟩
        · have e : (tokL (List.replicate a true) ++ 1 :: c :: z') ++ 1 :: 1 :: L
              = tokL (List.replicate a true ++ false :: ts) ++ 1 :: 1 :: L := by
            rw [hts]; simp [tokL, List.append_assoc]
          rw [e]; exact pend _ L _ (hEnd _)
        · have e : (tokL (List.replicate a true) ++ 1 :: c :: z') ++ 1 :: 1 :: L
              = (tokL (List.replicate a true ++ false :: ts) ++ [0]) ++ 1 :: 1 :: L := by
            rw [hts]; simp [tokL, List.append_assoc]
          rw [e]; exact phalt _ L _
        · have hfull : tokL (List.replicate a true) ++ 1 :: c :: z'
              = tokL (List.replicate a true ++ false :: ts) ++ 0 :: 0 :: x' := by
            rw [hts]; simp [tokL, List.append_assoc]
          rw [hfull] at hf
          have hiso := iso_of_free _ _ (by rw [List.append_assoc] at hf; exact hf)
          rcases forms _ hiso with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨pre, m, hk⟩
          · have : false ∈ List.replicate k true := by rw [← hk]; simp
            simp at this
          · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
            simp [List.replicate_succ] at hk
          · rw [hfull, hk, List.append_assoc, List.cons_append, List.cons_append]
            apply cyc_c
            have hx' : free (x' ++ [1]) = true := by
              have : free (tokL (List.replicate a true ++ false :: ts) ++ 0 :: 0 :: (x' ++ [1])) = true := by
                simpa [List.append_assoc] using hf
              simpa using free_of_append this
            have := glider L hEnd _ (0 :: (tokL (List.replicate m true) ++ x'))
              (psi pre (0 :: 1 :: R₃)) (Nat.le_refl _)
              (by simp [List.append_assoc, free_rep, hx'])
              (hd0_psi pre _ rfl)
            rw [List.replicate_succ]
            simpa [tokL, List.append_assoc] using this

end Phase

end Decidability.M4N2.Zigzags.T23
