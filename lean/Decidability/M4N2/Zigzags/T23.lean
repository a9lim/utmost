import Utmost.Local
import Utmost.Cell

/-!
# `1LB---_1LC0RC_0RD0LA_0RC1RB`: a zigzag that eats garbage, by hand

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 4,119,629,530), T23 of the
zigzags (`decidability/targets/4x2-zigzags.md`, sections 1 to 8). `A`: 0 → 1LB, 1 halts.
`B`: 0 → 1LC, 1 → 0RC. `C`: 0 → 0RD, 1 → 0LA. `D`: 0 → 0RC, 1 → 1RB.

**The stopping set** `N` (`Utmost/Local.lean`'s `machineDecidedBy_of_stop`): no `1 1` left of
the head, by state (`Q`), or `C`, `D` on a 0 with blanks to the right (the right escape). It is
closed and halts nowhere (`N_step`, `nonhalt`). What is proved is that every run halts or
enters it (`reaches_all`).

**Cycles.** `A` is entered only by `C1 → 0LA`, which leaves a 0 on its right, so `A` stands
on a *slot*: a 0 with a 0 to its right. A left sweep reads the cells to its left in tokens: a
`1` is eaten, `0 1 0` is a block, `0 1 1` halts, `0 0` turns (`eat`, `blk`, `hlt`, `turn`). The
right sweep that follows reads `0 0` and `0 1 1` (written back as `0 1 0`) and turns on a `1`
(`t1`) or a `0 1 0` (`t0`, which moves its 1 one cell right); blanks for ever escape (`esc`).

**A phase** is the time the left sweeps take to reach the nearest `1 1` left of the slot. The
cells between are `x`, with no `1 1`; eats in `x` are never adjacent, so a left sweep's tokens
are all blocks, an eat and then blocks, or end in an eat after a block (`forms`), and each shape
fixes where the next right sweep turns (`cyc_a`, `cyc_b`, `cyc_c`). The phase runs in up to three
stages, each with its own measure:

- *pre* (`pre`): the cells from the `1 1` to the last 1 or the slot never reach past a bound
  `K`, and at each cycle those cells rise strictly in lexicographic order, the first change a 0
  turned to 1 at the left turn (`val`, `val_up`). It ends when a `t0` moves the last 1.
- *clean* (`clean`): blocks `0 1 0` behind the slot and only `0 1` to its right. Each `0 0`
  that follows the blocks becomes one more block; anything else ends the phase, halts, or, an
  eat after the blocks, breaks into the glider.
- *glider* (`glider`): `0 0 1 …` behind the slot and `0 1 0` ahead turns at once and back, one
  cell right; the cycle after that is case (i) and lands two cells left of where it began.

A phase ends by eating its `1 1` (then the next phase starts further left, or the left side has
no `1 1` and the run is in `Q`), by halting, or by the escape (`phase`, `main`). Configurations
not on a slot reach one, halt or escape within a right sweep (`right_any`, `all_reach`).
-/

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
  | a :: l => (!decide (a = 1) || !decide (hd0 l = 1)) && free l

/-- Every cell blank. -/
def allZero : List Sym → Bool
  | [] => true
  | a :: l => decide (a = 0) && allZero l

/-- `Q`, no `11` left of the head (by state), and the right escape: `C` or `D` on a 0 with
    nothing but blanks to its right. -/
def N (q : Fin 4) (t : Tape 2) : Bool :=
  match q with
  | ⟨0, _⟩ => decide (t.head = 0) && free t.left
  | ⟨1, _⟩ => free t.left
  | ⟨2, _⟩ => free (t.head :: t.left) || (decide (t.head = 0) && allZero t.right)
  | _ => (decide (hd0 t.left = 0) && free t.left) || (decide (t.head = 0) && allZero t.right)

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
    show (free ((0 : Sym) :: P) || (decide ((0 : Sym) = 0) && allZero [])) = true
    simp [allZero]
  | cons a R =>
    simp only [allZero, Bool.and_eq_true, decide_eq_true_eq] at hR
    obtain ⟨rfl, hR⟩ := hR
    show (free ((0 : Sym) :: P) || (decide ((0 : Sym) = 0) && allZero R)) = true
    simp [hR]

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
  simp only [allZero, Bool.and_eq_true, decide_eq_true_eq] at h; exact h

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

section Phase2

variable (L : List Sym) (hEnd : ∀ R, AV L (0 :: R))

include hEnd

/-- The right sweep after a case (ii) turn, `C` on `Rr` with `P = U ++ 0 :: 1 :: 0 :: x'` behind
    it (the left turn wrote the `1`). It escapes, or turns on a `1`, or on a `0 1 0`: past the
    last 1 into the clean bouncer, otherwise back to a configuration whose cells up to the left
    turn's `1` are those before it, and whose extent `IH` is told is no larger. -/
theorem rtail (K : Nat) (x' U : List Sym)
    (hPc : cleanForm (U ++ 0 :: 1 :: 0 :: x'))
    (hPf : free ((U ++ 0 :: 1 :: 0 :: x') ++ [1]) = true)
    (IH : ∀ S Rn, (S ++ 1 :: 0 :: x').length + 1 + len1 (0 :: Rn) ≤ K →
      free ((S ++ 1 :: 0 :: x') ++ [1]) = true →
      AV ((S ++ 1 :: 0 :: x') ++ 1 :: 1 :: L) (0 :: Rn))
    (Rr : List Sym) (hK : (U ++ 0 :: 1 :: 0 :: x').length + len1 Rr ≤ K) :
    Cr ((U ++ 0 :: 1 :: 0 :: x') ++ 1 :: 1 :: L) Rr := by
  obtain ⟨ss, R₂, rfl, hR₂⟩ := rparse _ Rr (Nat.le_refl _)
  apply rsweep
  rw [chi_out]
  have hfc : free (chi ss [] ++ ((U ++ 0 :: 1 :: 0 :: x') ++ [1])) = true := by
    rw [← chi_out, free_chi]; exact hPf
  rcases hR₂ with hz | ⟨R', rfl⟩ | ⟨R', rfl, hR'⟩
  · exact esc _ _ hz
  · apply t1
    obtain ⟨c, S, hcS⟩ : ∃ c S, chi ss [] ++ U ++ [0] = c :: S := by
      cases h : chi ss [] ++ U ++ [0] with
      | nil => simp at h
      | cons c S => exact ⟨c, S, rfl⟩
    have e : chi ss [] ++ ((U ++ 0 :: 1 :: 0 :: x') ++ 1 :: 1 :: L)
        = c :: ((S ++ 1 :: 0 :: x') ++ 1 :: 1 :: L) := by
      rw [← List.cons_append, ← List.cons_append, ← hcS]; simp
    rw [e]
    rcases sym_cases c with rfl | rfl
    · have hl := congrArg List.length hcS
      simp only [List.length_append, chi_len, List.length_cons, List.length_nil] at hl
      have h1 := len1_append_one (tokR ss) R'
      have h2 := len1_cons_le 0 R'
      have hf' : free ((S ++ 1 :: 0 :: x') ++ [1]) = true := by
        have e2 : chi ss [] ++ ((U ++ 0 :: 1 :: 0 :: x') ++ [1]) = 0 :: ((S ++ 1 :: 0 :: x') ++ [1]) := by
          rw [← List.cons_append, ← List.cons_append, ← hcS]; simp
        rw [e2] at hfc; exact free_cons_tail hfc
      exact IH S R' (by simp at hK ⊢; omega) hf'
    · exact al1 _ _
  · apply t0 _ _ hR'
    by_cases hz : allZero R' = true
    · obtain ⟨a, z, hc, ha⟩ := cleanForm_chi ss _ hPc
      have e : chi ss [] ++ ((U ++ 0 :: 1 :: 0 :: x') ++ 1 :: 1 :: L)
          = (tokL (List.replicate a true) ++ z) ++ 1 :: 1 :: L := by
        rw [← hc, chi_out ss (U ++ 0 :: 1 :: 0 :: x')]; simp
      rw [e]
      refine clean L hEnd _ a z R'.tail (Nat.le_refl _) ?_ ha (allZero_tail hz).2
      rw [← hc, chi_out, List.append_assoc]; exact hfc
    · cases R' with
      | nil => exact absurd rfl hz
      | cons b T =>
        change b = 0 at hR'
        subst hR'
        have hT : allZero T = false := by
          cases h : allZero T
          · rfl
          · exact absurd (by simp [allZero, h]) hz
        have hT1 := len1_pos hT
        have e3 : tokR ss ++ 0 :: 1 :: 0 :: T = (tokR ss ++ [0]) ++ 1 :: (0 :: T) := by simp
        have h1 : len1 (tokR ss ++ 0 :: 1 :: 0 :: T) = (tokR ss).length + 1 + 1 + len1 (0 :: T) := by
          rw [e3, len1_append_one]; simp
        have h2 := len1_zero_pos hT1
        have h3 : len1 (0 :: 1 :: T) = len1 T + 2 := by
          rw [len1_zero_pos (by rw [len1_one]; omega), len1_one]
        have e : chi ss [] ++ ((U ++ 0 :: 1 :: 0 :: x') ++ 1 :: 1 :: L)
            = ((chi ss [] ++ U ++ [0]) ++ 1 :: 0 :: x') ++ 1 :: 1 :: L := by simp
        rw [e]
        refine IH _ (1 :: T) ?_ ?_
        · rw [h3]
          simp only [List.length_append, List.length_cons, List.length_nil, chi_len] at hK ⊢
          omega
        · have e2 : ((chi ss [] ++ U ++ [0]) ++ 1 :: 0 :: x') ++ [1]
              = chi ss [] ++ ((U ++ 0 :: 1 :: 0 :: x') ++ [1]) := by simp
          rw [e2]; exact hfc

/-- Before the first growth: the cells from the `1 1` to the last 1 or the slot never reach past
    `K`, and the cells below `K` rise strictly in lexicographic order at each cycle, the first
    change a 0 turned to 1 at the left turn. -/
theorem pre (K : Nat) : ∀ (μ : Nat) (x R : List Sym),
    2 ^ K - val K (x.reverse ++ 0 :: 0 :: R) ≤ μ → x.length + 1 + len1 (0 :: R) ≤ K →
    free (x ++ [1]) = true → AV (x ++ 1 :: 1 :: L) (0 :: R) := by
  intro μ
  induction μ with
  | zero =>
    intro x R hμ _ _
    exfalso
    have := val_lt K (x.reverse ++ 0 :: 0 :: R); omega
  | succ μ ih =>
    intro x R hμ hK hf
    obtain ⟨ts, hts⟩ := lparse _ x (Nat.le_refl _) hf
    rcases hts with rfl | rfl | ⟨x', rfl⟩
    · exact pend ts L _ (hEnd _)
    · exact phalt ts L _
    · have hf' : free (tokL ts ++ 0 :: 0 :: (x' ++ [1])) = true := by
        simpa [List.append_assoc] using hf
      have hiso := iso_of_free ts _ hf'
      have hx' : free (x' ++ [1]) = true := by simpa using free_of_append hf'
      have hw : (tokL ts ++ 0 :: 0 :: x').reverse ++ 0 :: 0 :: R
          = (x'.reverse ++ [0]) ++ 0 :: ((tokL ts).reverse ++ 0 :: 0 :: R) := by simp
      have IH : ∀ S Rn, (S ++ 1 :: 0 :: x').length + 1 + len1 (0 :: Rn) ≤ K →
          free ((S ++ 1 :: 0 :: x') ++ [1]) = true →
          AV ((S ++ 1 :: 0 :: x') ++ 1 :: 1 :: L) (0 :: Rn) := by
        intro S Rn hK' hf''
        apply ih _ _ _ hK' hf''
        have h1 : (S ++ 1 :: 0 :: x').reverse ++ 0 :: 0 :: Rn
            = (x'.reverse ++ [0]) ++ 1 :: (S.reverse ++ 0 :: 0 :: Rn) := by simp
        have h2 := val_up (x'.reverse ++ [0]) K ((tokL ts).reverse ++ 0 :: 0 :: R)
          (S.reverse ++ 0 :: 0 :: Rn) (by simp at hK ⊢; omega)
        have h3 := val_lt K ((x'.reverse ++ [0]) ++ 1 :: (S.reverse ++ 0 :: 0 :: Rn))
        rw [hw] at hμ; rw [h1]; omega
      rcases forms ts hiso with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨pre, m, rfl⟩
      · rw [List.append_assoc, List.cons_append, List.cons_append]
        apply cyc_a
        have e : tokL (List.replicate (k + 1) true) ++ (x' ++ 1 :: 1 :: L)
            = (tokL (List.replicate k true) ++ 0 :: 1 :: 0 :: x') ++ 1 :: 1 :: L := by
          rw [← tokL_rep_succ]; simp
        rw [e]
        refine rtail L hEnd K x' (tokL (List.replicate k true)) ?_ ?_ IH (0 :: R) ?_
        · exact ⟨k + 1, x', tokL_rep_succ k x', Or.inl (Nat.succ_pos k)⟩
        · rw [List.append_assoc, free_rep]; simpa [free_one] using hx'
        · simp [tokL_rep_len] at hK ⊢; omega
      · rw [List.append_assoc, List.cons_append, List.cons_append]
        apply cyc_b
        by_cases hz : allZero R = true
        · exact esc _ _ hz
        · have hR1 := len1_zero_pos (len1_pos (by simpa using hz))
          have e : 0 :: 0 :: (tokL (List.replicate (k + 1) true) ++ (x' ++ 1 :: 1 :: L))
              = ((0 :: 0 :: tokL (List.replicate k true)) ++ 0 :: 1 :: 0 :: x') ++ 1 :: 1 :: L := by
            rw [← tokL_rep_succ]; simp
          rw [e]
          refine rtail L hEnd K x' (0 :: 0 :: tokL (List.replicate k true)) ?_ ?_ IH R ?_
          · exact ⟨0, _, rfl, Or.inr ⟨_, rfl⟩⟩
          · simp only [List.cons_append, free_zero]
            rw [List.append_assoc, free_rep]; simpa [free_one] using hx'
          · simp [tokL, tokL_rep_len] at hK ⊢; omega
      · rw [List.append_assoc, List.cons_append, List.cons_append]
        apply cyc_c
        have e : 0 :: (tokL (List.replicate (m + 1) true) ++ (x' ++ 1 :: 1 :: L))
            = ((0 :: tokL (List.replicate m true) ++ [0]) ++ 1 :: 0 :: x') ++ 1 :: 1 :: L := by
          rw [← tokL_rep_succ]; simp
        rw [e]
        apply IH
        · have h1 := len1_cons_le 0 (1 :: psi pre (0 :: R))
          have h2 := len1_cons_le 1 (psi pre (0 :: R))
          have h3 := len1_append_le (psi pre []) (0 :: R)
          rw [← psi_out] at h3
          have h4 := psi_len pre []
          simp [tokL, tokL_rep_len] at hK h4 ⊢
          omega
        · have e2 : ((0 :: tokL (List.replicate m true) ++ [0]) ++ 1 :: 0 :: x') ++ [1]
              = 0 :: (tokL (List.replicate m true) ++ 0 :: 1 :: 0 :: (x' ++ [1])) := by simp
          rw [e2, free_zero, free_rep]; simpa [free_one] using hx'

/-- Every configuration of the phase halts, enters `N`, or ends the phase. -/
theorem phase (x R : List Sym) (hf : free (x ++ [1]) = true) : AV (x ++ 1 :: 1 :: L) (0 :: R) :=
  pre L hEnd (x.length + 1 + len1 (0 :: R)) _ x R (Nat.le_refl _) (Nat.le_refl _) hf

end Phase2

/-! ## Every run halts or enters `N` -/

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

/-- `A` on a slot reaches a halt or `N`. -/
theorem main : ∀ (n : Nat) (l R : List Sym), l.length ≤ n → AV l (0 :: R)
  | n, l, R, hn => by
    rcases decomp l with hf | ⟨x, L', rfl, hf⟩
    · apply g_N
      show (decide ((0 : Sym) = 0) && free l) = true
      simp [hf]
    · match n, hn with
      | n + 1, hn =>
        exact phase L' (fun R' => main n L' R' (by simp at hn; omega)) x R hf
      | 0, hn => simp at hn

theorem a_any (P R : List Sym) : Al P (0 :: R) := by
  cases P with
  | nil => exact main _ [] R (Nat.le_refl _)
  | cons p P =>
    rcases sym_cases p with rfl | rfl
    · exact main _ P R (Nat.le_refl _)
    · exact al1 _ _

theorem cl_any (P R : List Sym) (h : Dr (0 :: P.tail) R) : Cl P R := by
  cases P with
  | nil => exact cl0 [] R h
  | cons p P =>
    rcases sym_cases p with rfl | rfl
    · exact cl0 P R h
    · exact cl1 P _ (a_any P _)

/-- `C`, `D` or `B` moving right reaches a halt or `N`. -/
theorem right_any : ∀ (n : Nat) (R P : List Sym), R.length ≤ n → Cr P R ∧ Dr P R ∧ Br P R
  | n, R, P, hn => by
    -- `B` on the first cell of `w`, with a 1 just behind it.
    have hB1 : ∀ (Q W : List Sym), W.length ≤ n → (∀ P', Cr P' W.tail) → Br (1 :: Q) W := by
      intro Q W _ hC
      cases W with
      | nil => exact br0 _ [] (cl1 _ _ (a_any _ _))
      | cons w W =>
        rcases sym_cases w with rfl | rfl
        · exact br0 _ _ (cl1 _ _ (a_any _ _))
        · exact br1 _ _ (hC _)
    cases R with
    | nil =>
      refine ⟨esc _ _ rfl, dr0 P [] (esc _ _ rfl), ?_⟩
      exact br0 P [] (cl_any _ _ (dr1 _ _ (hB1 _ [] (Nat.zero_le _) (fun _ => esc _ _ rfl))))
    | cons r R =>
      match n, hn with
      | 0, hn => simp at hn
      | n + 1, hn =>
        have hR : R.length ≤ n := by simp at hn; omega
        have ih := fun P' => right_any n R P' hR
        rcases sym_cases r with rfl | rfl
        · refine ⟨?_, dr0 _ _ (ih _).1, ?_⟩
          · by_cases hz : allZero R = true
            · exact esc _ _ (by simp [allZero, hz])
            · exact cr0 _ _ (ih _).2.1
          · refine br0 _ _ (cl_any _ _ (dr1 _ _ ?_))
            cases R with
            | nil => exact br0 _ [] (cl1 _ _ (a_any _ _))
            | cons w W =>
              rcases sym_cases w with rfl | rfl
              · exact br0 _ _ (cl1 _ _ (a_any _ _))
              · exact br1 _ _ (right_any n W _ (by simp at hR; omega)).1
        · exact ⟨t1 _ _ (a_any _ _), dr1 _ _ (ih _).2.2, br1 _ _ (ih _).1⟩

theorem fin4_cases (q : Fin 4) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
  revert q; decide

theorem all_reach (q : Fin 4) (t : Tape 2) : G q t := by
  obtain ⟨l, h, r⟩ := t
  rcases fin4_cases q with rfl | rfl | rfl | rfl
  · rcases sym_cases h with rfl | rfl
    · exact hs (step_A0 l r) (right_any _ (hd0 l :: 1 :: r) l.tail (Nat.le_refl _)).2.2
    · exact g_A1 l r
  · exact (right_any _ (h :: r) l (Nat.le_refl _)).2.2
  · exact (right_any _ (h :: r) l (Nat.le_refl _)).1
  · exact (right_any _ (h :: r) l (Nat.le_refl _)).2.1

theorem reaches_all : ∀ c : Config 4 2, Rank.Reaches machine (stopAt N) c
  | .halted _ => ⟨0, rfl⟩
  | .running q t => all_reach q t

/-! ## Nothing in `N` halts -/

theorem N_step (q : Fin 4) (t : Tape 2) (h : N q t = true) :
    ∃ q' t', step machine (.running q t) = .running q' t' ∧ N q' t' = true := by
  obtain ⟨l, a, r⟩ := t
  rcases fin4_cases q with rfl | rfl | rfl | rfl <;> rcases sym_cases a with rfl | rfl
  · refine ⟨_, _, step_A0 l r, ?_⟩
    change (decide ((0 : Sym) = 0) && free l) = true at h
    show free l.tail = true
    exact free_tail (by simpa using h)
  · change (decide ((1 : Sym) = 0) && free l) = true at h
    simp at h
  · refine ⟨_, _, step_B0 l r, ?_⟩
    change free l = true at h
    show (free (hd0 l :: l.tail) || (decide (hd0 l = 0) && allZero (1 :: r))) = true
    cases l with
    | nil => rfl
    | cons b l => simp [h]
  · refine ⟨_, _, step_B1 l r, ?_⟩
    change free l = true at h
    show (free (hd0 r :: 0 :: l) || (decide (hd0 r = 0) && allZero r.tail)) = true
    simp [h]
  · refine ⟨_, _, step_C0 l r, ?_⟩
    change (free ((0 : Sym) :: l) || (decide ((0 : Sym) = 0) && allZero r)) = true at h
    show ((decide (hd0 ((0 : Sym) :: l) = 0) && free (0 :: l)) || (decide (hd0 r = 0) && allZero r.tail)) = true
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with h | ⟨_, h⟩
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr (allZero_tail h)
  · refine ⟨_, _, step_C1 l r, ?_⟩
    change (free ((1 : Sym) :: l) || (decide ((1 : Sym) = 0) && allZero r)) = true at h
    show (decide (hd0 l = 0) && free l.tail) = true
    simp only [free_one, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · have : hd0 l = 0 := by
        rcases sym_cases (hd0 l) with h0 | h0
        · exact h0
        · rw [h0] at h1; simp at h1
      simp [this, free_tail h2]
    · simp at h
  · refine ⟨_, _, step_D0 l r, ?_⟩
    change ((decide (hd0 l = 0) && free l) || (decide ((0 : Sym) = 0) && allZero r)) = true at h
    show (free (hd0 r :: 0 :: l) || (decide (hd0 r = 0) && allZero r.tail)) = true
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl (by rw [free_cons_zero]; exact h)
    · exact Or.inr (allZero_tail h)
  · refine ⟨_, _, step_D1 l r, ?_⟩
    change ((decide (hd0 l = 0) && free l) || (decide ((1 : Sym) = 0) && allZero r)) = true at h
    show free (1 :: l) = true
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · rw [free_one]; simp [h1, h2]
    · simp at h

theorem N_run : ∀ (k : Nat) (q : Fin 4) (t : Tape 2), N q t = true →
    ∃ q' t', run machine k (.running q t) = .running q' t' ∧ N q' t' = true
  | 0, q, t, h => ⟨q, t, rfl, h⟩
  | k + 1, q, t, h => by
    obtain ⟨q', t', hst, h'⟩ := N_step q t h
    obtain ⟨q'', t'', hr, h''⟩ := N_run k q' t' h'
    refine ⟨q'', t'', ?_, h''⟩
    show run machine k (step machine (.running q t)) = _
    rw [hst]; exact hr

theorem nonhalt (q : Fin 4) (t : Tape 2) (h : N q t = true) : ¬ HaltsFrom machine q t := by
  rintro ⟨k, hk⟩
  obtain ⟨q', t', hr, _⟩ := N_run k q t h
  rw [hr] at hk
  exact absurd hk Bool.false_ne_true

/-! ## The decider -/

/-- Run `machine` until it halts or enters `N`. -/
def decider : Fin 4 → Tape 2 → Bool :=
  decideByStop machine N reaches_all

/-- `1LB---_1LC0RC_0RD0LA_0RC1RB` halts from a configuration exactly when `decider` says so. -/
theorem decided_table : MachineDecidedBy machine decider :=
  machineDecidedBy_of_stop nonhalt reaches_all

/-- `machine` is the table of code 4,119,629,530, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 4119629530 := by decide +kernel

/-- The same theorem for the machine of the hole's code. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 4119629530) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Zigzags.T23

#print axioms Decidability.M4N2.Zigzags.T23.decided
