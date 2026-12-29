import Utmost.Local
import Utmost.Cell

/-!
# `1LB---_1LC0RC_0RD0LA_0RB1RB`: a zigzag that eats garbage, by hand

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 4,119,629,513), T22 of the
zigzags (`decidability/targets/4x2-zigzags.md`, sections 10 and 11), the sibling of T23
(`Zigzags/T23.lean`) with `D0 → 0RB` in place of `D0 → 0RC`. `A`: 0 → 1LB, 1 halts.
`B`: 0 → 1LC, 1 → 0RC. `C`: 0 → 0RD, 1 → 0LA. `D`: 0 → 0RB, 1 → 1RB.

**The stopping set** `N` (`Utmost/Local.lean`'s `machineDecidedBy_of_stop`): no `1 1` left of
the head, by state (`Q`). It is closed and halts nowhere (`N_step`, `nonhalt`); every run halts or
enters it (`reaches_all`). T22 has no escape: on blanks its right sweep turns back.

**Cycles.** As in T23, `A` stands on a *slot* (a 0 with a 0 to its right), and a left sweep reads
the cells to its left as `1` (eaten), `0 1 0` (a block), `0 1 1` (halt) or `0 0` (turn). The right
sweep reads `0 1 1`, `0 0 1` and `0 0 0 1` (written back as `0 1 0`, `0 0 0`, `0 0 1 0`) and turns
on a `1` (`t1`), on `0 1 0` (`t0`, the 1 moving one cell right) or on four blanks `0 0 0 0` (`tb`,
writing a 1 on the fourth and stopping on the second).

**A phase** is the time the left sweeps take to reach the nearest `1 1` left of the slot, with
`x` the cells between. It has two stages.

- *pre* (`pre`), until the first growth (a `t0` or `tb` past the last 1): the cells from the
  `1 1` to the last 1 or the slot never reach past a bound `K`, and at each cycle they rise
  strictly in lexicographic order, the first change a 0 turned to 1 at the left turn (T23's
  measure, `val`).
- *post* (`post`), from a growth on, with only `0 1` right of the slot: the left sweep reads
  `x = tokL ts ++ 0 0 ++ x₂`, and a *round* takes the run to the same shape `tokL ts₂ ++ x₂`
  without reading `x₂` (sections 11 of the notes). The induction is on `|x₂|`. A round that breaks
  (an eat after a block, case (i)) leaves a wall of blocks and eats on the right, which the next
  cycles move back to the left one token at a time (`wall`, two modes, `L = 0 0 Y` or
  `1 0 0 Y`); the wall ends in one of three short pieces (`res1`, `res2`, `res3`) that resolve
  into tokens.

A phase ends by eating its `1 1` (the next phase starts further left, or the left side has no
`1 1` and the run is in `Q`) or by halting (`phase`, `main`). Configurations not on a slot reach
one or halt within a right sweep (`right_any`, `all_reach`).
-/

namespace Decidability.M4N2.Zigzags.T22

open Utmost

/-- Standard-format TM (4, 2): `1LB---_1LC0RC_0RD0LA_0RB1RB` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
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

/-- `Q`: no `11` left of the head, by state. -/
def N (q : Fin 4) (t : Tape 2) : Bool :=
  match q with
  | ⟨0, _⟩ => decide (t.head = 0) && free t.left
  | ⟨1, _⟩ => free t.left
  | ⟨2, _⟩ => free (t.head :: t.left)
  | _ => decide (hd0 t.left = 0) && free t.left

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
    step machine (.running 3 ⟨l, 0, r⟩) = .running 1 ⟨0 :: l, hd0 r, r.tail⟩ := by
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
theorem dr0 (l w : List Sym) (h : Br (0 :: l) w) : Dr l (0 :: w) := hs (step_D0 l w) h
theorem dr1 (l w : List Sym) (h : Br (1 :: l) w) : Dr l (1 :: w) := hs (step_D1 l w) h

/-- `C` on a blank read past the end of a list. -/
theorem cr0' (l w : List Sym) (hw : hd0 w = 0) (h : Dr (0 :: l) w.tail) : Cr l w := by
  cases w with
  | nil => exact cr0 l [] h
  | cons a w => change a = 0 at hw; subst hw; exact cr0 l w h

/-- `D` on a blank read past the end of a list. -/
theorem dr0' (l w : List Sym) (hw : hd0 w = 0) (h : Br (0 :: l) w.tail) : Dr l w := by
  cases w with
  | nil => exact dr0 l [] h
  | cons a w => change a = 0 at hw; subst hw; exact dr0 l w h

/-- `B` on a blank read past the end of a list. -/
theorem br0' (l w : List Sym) (hw : hd0 w = 0) (h : Cl l (1 :: w.tail)) : Br l w := by
  cases w with
  | nil => exact br0 l [] h
  | cons a w => change a = 0 at hw; subst hw; exact br0 l w h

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

/-! The right sweep, `C` moving right: `0 1 1`, `0 0 1` and `0 0 0 1` pass, written back as
`0 1 0`, `0 0 0` and `0 0 1 0`; `1` turns left (`t1`), `0 1 0` turns left as `0 0 1` (`t0`), and
`0 0 0 0` turns left as `0 0 0 1` with `A` on its second cell (`tb`). -/

/-- The tokens a right sweep passes. -/
inductive RT
  | t011
  | t001
  | t0001

def tokR : List RT → List Sym
  | [] => []
  | .t011 :: ss => 0 :: 1 :: 1 :: tokR ss
  | .t001 :: ss => 0 :: 0 :: 1 :: tokR ss
  | .t0001 :: ss => 0 :: 0 :: 0 :: 1 :: tokR ss

/-- What a right sweep over `ss` leaves behind it, pushed onto `P`. -/
def chi : List RT → List Sym → List Sym
  | [], P => P
  | .t011 :: ss, P => chi ss (0 :: 1 :: 0 :: P)
  | .t001 :: ss, P => chi ss (0 :: 0 :: 0 :: P)
  | .t0001 :: ss, P => chi ss (0 :: 1 :: 0 :: 0 :: P)

theorem rsweep : ∀ (ss : List RT) (P R : List Sym), Cr (chi ss P) R → Cr P (tokR ss ++ R)
  | [], _, _, h => h
  | .t011 :: ss, P, R, h => cr0 _ _ (dr1 _ _ (br1 _ _ (rsweep ss (0 :: 1 :: 0 :: P) R h)))
  | .t001 :: ss, P, R, h => cr0 _ _ (dr0 _ _ (br1 _ _ (rsweep ss (0 :: 0 :: 0 :: P) R h)))
  | .t0001 :: ss, P, R, h =>
    cr0 _ _ (dr0 _ _ (br0 _ _ (cl0 _ _ (dr1 _ _ (br1 _ _ (rsweep ss (0 :: 1 :: 0 :: 0 :: P) R h))))))

theorem t1 (P R : List Sym) (h : Al P (0 :: R)) : Cr P (1 :: R) := cr1 _ _ h

theorem t0 (P R : List Sym) (hR : hd0 R = 0) (h : AV P (0 :: 1 :: R.tail)) :
    Cr P (0 :: 1 :: R) :=
  cr0 _ _ (dr1 _ _ (br0' _ _ hR (cl1 _ _ h)))

/-- Four blanks: the sweep writes a 1 on the fourth and turns, `A` on the second. -/
theorem tb (P R : List Sym) (h0 : hd0 R = 0) (h1 : hd0 R.tail = 0) (h2 : hd0 R.tail.tail = 0)
    (h3 : hd0 R.tail.tail.tail = 0) (h : AV (0 :: P) (0 :: 1 :: R.tail.tail.tail.tail)) :
    Cr P R :=
  cr0' _ _ h0 (dr0' _ _ h1 (br0' _ _ h2 (cl0 _ _ (dr1 _ _ (br0' _ _ h3 (cl1 _ _ h))))))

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


/-! ## The right sweep's tokens -/

@[simp] theorem tokR_append : ∀ (a b : List RT), tokR (a ++ b) = tokR a ++ tokR b
  | [], _ => rfl
  | .t011 :: a, b => by simp [tokR, tokR_append a b]
  | .t001 :: a, b => by simp [tokR, tokR_append a b]
  | .t0001 :: a, b => by simp [tokR, tokR_append a b]

theorem chi_append : ∀ (a b : List RT) (P : List Sym), chi (a ++ b) P = chi b (chi a P)
  | [], _, _ => rfl
  | .t011 :: a, b, P => chi_append a b (0 :: 1 :: 0 :: P)
  | .t001 :: a, b, P => chi_append a b (0 :: 0 :: 0 :: P)
  | .t0001 :: a, b, P => chi_append a b (0 :: 1 :: 0 :: 0 :: P)

theorem chi_out : ∀ (ss : List RT) (P : List Sym), chi ss P = chi ss [] ++ P
  | [], _ => rfl
  | .t011 :: ss, P => by
    show chi ss (0 :: 1 :: 0 :: P) = chi ss [0, 1, 0] ++ P
    rw [chi_out ss (0 :: 1 :: 0 :: P), chi_out ss [0, 1, 0]]; simp
  | .t001 :: ss, P => by
    show chi ss (0 :: 0 :: 0 :: P) = chi ss [0, 0, 0] ++ P
    rw [chi_out ss (0 :: 0 :: 0 :: P), chi_out ss [0, 0, 0]]; simp
  | .t0001 :: ss, P => by
    show chi ss (0 :: 1 :: 0 :: 0 :: P) = chi ss [0, 1, 0, 0] ++ P
    rw [chi_out ss (0 :: 1 :: 0 :: 0 :: P), chi_out ss [0, 1, 0, 0]]; simp

theorem chi_len : ∀ (ss : List RT) (P : List Sym), (chi ss P).length = (tokR ss).length + P.length
  | [], _ => by simp [chi, tokR]
  | .t011 :: ss, P => by
    show (chi ss (0 :: 1 :: 0 :: P)).length = (0 :: 1 :: 1 :: tokR ss).length + P.length
    rw [chi_len ss]; simp; omega
  | .t001 :: ss, P => by
    show (chi ss (0 :: 0 :: 0 :: P)).length = (0 :: 0 :: 1 :: tokR ss).length + P.length
    rw [chi_len ss]; simp; omega
  | .t0001 :: ss, P => by
    show (chi ss (0 :: 1 :: 0 :: 0 :: P)).length = (0 :: 0 :: 0 :: 1 :: tokR ss).length + P.length
    rw [chi_len ss]; simp; omega

theorem free_chi : ∀ (ss : List RT) (P : List Sym), free (chi ss P) = free P
  | [], _ => rfl
  | .t011 :: ss, P => by show free (chi ss (0 :: 1 :: 0 :: P)) = free P; rw [free_chi ss]; simp
  | .t001 :: ss, P => by show free (chi ss (0 :: 0 :: 0 :: P)) = free P; rw [free_chi ss]; simp
  | .t0001 :: ss, P => by
    show free (chi ss (0 :: 1 :: 0 :: 0 :: P)) = free P; rw [free_chi ss]; simp

theorem tokR_rep_comm (k : Nat) (R : List Sym) :
    tokR (List.replicate k RT.t011) ++ 0 :: 1 :: 1 :: R
      = 0 :: 1 :: 1 :: (tokR (List.replicate k RT.t011) ++ R) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; simp [tokR, ih]

theorem psi_rep : ∀ (k : Nat) (R : List Sym),
    psi (List.replicate k true) R = tokR (List.replicate k RT.t011) ++ R
  | 0, _ => rfl
  | k + 1, R => by
    rw [List.replicate_succ]
    show psi (List.replicate k true) (0 :: 1 :: 1 :: R) = _
    rw [psi_rep k, tokR_rep_comm]; rfl

theorem chi_rep : ∀ (k : Nat) (P : List Sym),
    chi (List.replicate k RT.t011) P = tokL (List.replicate k true) ++ P
  | 0, _ => rfl
  | k + 1, P => by
    rw [List.replicate_succ]
    show chi (List.replicate k RT.t011) (0 :: 1 :: 0 :: P) = _
    rw [chi_rep k, tokL_rep_comm]; rfl

/-- Four blanks ahead, as `hd0`s. -/
def Z4 (R : List Sym) : Prop :=
  hd0 R = 0 ∧ hd0 R.tail = 0 ∧ hd0 R.tail.tail = 0 ∧ hd0 R.tail.tail.tail = 0

/-- A right sweep reads tokens up to a `1`, a `0 1 0` or four blanks. -/
theorem rparse : ∀ (n : Nat) (R : List Sym), R.length ≤ n →
    ∃ ss R₂, R = tokR ss ++ R₂ ∧ ((∃ R', R₂ = 1 :: R') ∨
      (∃ R', R₂ = 0 :: 1 :: R' ∧ hd0 R' = 0) ∨ Z4 R₂)
  | _, [], _ => ⟨[], [], rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
  | n, a :: R, hn => by
    rcases sym_cases a with rfl | rfl
    · cases R with
      | nil => exact ⟨[], [0], rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
      | cons b R =>
        rcases sym_cases b with rfl | rfl
        · cases R with
          | nil => exact ⟨[], [0, 0], rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
          | cons c R =>
            rcases sym_cases c with rfl | rfl
            · cases R with
              | nil => exact ⟨[], [0, 0, 0], rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
              | cons d R =>
                rcases sym_cases d with rfl | rfl
                · exact ⟨[], 0 :: 0 :: 0 :: 0 :: R, rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
                · match n, hn with
                  | n + 4, hn =>
                    obtain ⟨ss, R₂, rfl, h⟩ := rparse n R (by simp at hn; omega)
                    exact ⟨.t0001 :: ss, R₂, rfl, h⟩
                  | 3, hn => simp at hn
                  | 2, hn => simp at hn
                  | 1, hn => simp at hn
                  | 0, hn => simp at hn
            · match n, hn with
              | n + 3, hn =>
                obtain ⟨ss, R₂, rfl, h⟩ := rparse n R (by simp at hn; omega)
                exact ⟨.t001 :: ss, R₂, rfl, h⟩
              | 2, hn => simp at hn
              | 1, hn => simp at hn
              | 0, hn => simp at hn
        · cases R with
          | nil => exact ⟨[], [0, 1], rfl, Or.inr (Or.inl ⟨[], rfl, rfl⟩)⟩
          | cons c R =>
            rcases sym_cases c with rfl | rfl
            · exact ⟨[], 0 :: 1 :: 0 :: R, rfl, Or.inr (Or.inl ⟨0 :: R, rfl, rfl⟩)⟩
            · match n, hn with
              | n + 3, hn =>
                obtain ⟨ss, R₂, rfl, h⟩ := rparse n R (by simp at hn; omega)
                exact ⟨.t011 :: ss, R₂, rfl, h⟩
              | 2, hn => simp at hn
              | 1, hn => simp at hn
              | 0, hn => simp at hn
    · exact ⟨[], 1 :: R, rfl, Or.inl ⟨R, rfl⟩⟩

theorem allZero_cons {a : Sym} {l : List Sym} (h : allZero (a :: l) = true) :
    a = 0 ∧ allZero l = true := by
  simp only [allZero, Bool.and_eq_true, decide_eq_true_eq] at h; exact h

theorem allZero_tail {l : List Sym} (h : allZero l = true) : hd0 l = 0 ∧ allZero l.tail = true := by
  cases l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l => exact allZero_cons h

theorem allZero_tail4 {l : List Sym} (h : allZero l = true) :
    allZero l.tail.tail.tail.tail = true :=
  (allZero_tail (allZero_tail (allZero_tail (allZero_tail h).2).2).2).2

/-- Four blanks of an all-blank list. -/
theorem tbz (P R : List Sym) (hR : allZero R = true)
    (h : AV (0 :: P) (0 :: 1 :: R.tail.tail.tail.tail)) : Cr P R := by
  have a0 := allZero_tail hR
  have a1 := allZero_tail a0.2
  have a2 := allZero_tail a1.2
  have a3 := allZero_tail a2.2
  exact tb P R a0.1 a1.1 a2.1 a3.1 h

theorem tb4 (P R : List Sym) (h : AV (0 :: P) (0 :: 1 :: R)) : Cr P (0 :: 0 :: 0 :: 0 :: R) :=
  tb P _ rfl rfl rfl rfl h

theorem len1_cons_pos (a : Sym) {l : List Sym} (h : 0 < len1 l) : len1 (a :: l) = len1 l + 1 := by
  simp only [len1]; split <;> simp_all

theorem len1_append_pos : ∀ (l1 : List Sym) {l2 : List Sym}, 0 < len1 l2 →
    len1 (l1 ++ l2) = l1.length + len1 l2
  | [], _, _ => by simp
  | a :: l1, l2, h => by
    have ih := len1_append_pos l1 h
    simp only [List.cons_append, List.length_cons]
    rw [len1_cons_pos a (by omega), ih]; omega

/-- A list that is not all blank, read past four leading blanks. -/
theorem not_allZero_4 {R : List Sym} (hZ : Z4 R) (hz : allZero R.tail.tail.tail.tail = false) :
    ∃ T, R = 0 :: 0 :: 0 :: 0 :: T ∧ allZero T = false := by
  obtain ⟨h0, h1, h2, h3⟩ := hZ
  match R, h0, h1, h2, h3, hz with
  | a :: b :: c :: d :: T, h0, h1, h2, h3, hz =>
    change a = 0 at h0; change b = 0 at h1; change c = 0 at h2; change d = 0 at h3
    subst h0; subst h1; subst h2; subst h3
    exact ⟨T, rfl, hz⟩
  | [], _, _, _, _, hz => simp [allZero] at hz
  | [_], _, _, _, _, hz => simp [allZero] at hz
  | [_, _], _, _, _, _, hz => simp [allZero] at hz
  | [_, _, _], _, _, _, _, hz => simp [allZero] at hz

theorem iso_tail {t : Bool} {l : List Bool} (h : iso (t :: l) = true) : iso l = true := by
  simp only [iso, Bool.and_eq_true] at h; exact h.2

theorem iso_left : ∀ (a b : List Bool), iso (a ++ b) = true → iso a = true
  | [], _, _ => rfl
  | [t], _, _ => by simp [iso]
  | t :: a0 :: a, b, h => by
    have h1 : (t || a0) = true := by
      simp only [List.cons_append, iso, Bool.and_eq_true, List.headD_cons] at h; exact h.1
    have h2 : iso ((a0 :: a) ++ b) = true := iso_tail h
    have := iso_left (a0 :: a) b h2
    simp only [iso, Bool.and_eq_true, List.headD_cons] at this ⊢
    exact ⟨h1, this⟩

/-- An eat is preceded by a block. -/
theorem iso_mid : ∀ (a : List Bool) (t : Bool), iso (a ++ [t, false]) = true → t = true
  | [], t, h => by
    cases t
    · exact absurd h (by decide)
    · rfl
  | _ :: a, t, h => iso_mid a t (iso_tail h)

/-! ## Cycles

A *cycle* runs from `A` on a slot through a left sweep, its turn, a right sweep and its turn, to
the next `A`. The left sweep's tokens have no two eats together (`iso`), so they have one of the
shapes of `forms`. -/

/-- Case (ii), all blocks: the right sweep crosses them and goes on into `R`. -/
theorem cyc_a (k : Nat) (Y R : List Sym)
    (h : Cr (tokL (List.replicate (k + 1) true) ++ Y) R) :
    AV (tokL (List.replicate k true) ++ 0 :: 0 :: Y) R := by
  apply lsweep; apply turn; rw [psi_rep]; apply rsweep; rw [chi_rep, tokL_rep_succ]; exact h

/-- Case (ii), an eat first: the right sweep crosses the blocks and goes on into the eat's `0`
    and `R`. -/
theorem cyc_b (k : Nat) (Y R : List Sym)
    (h : Cr (tokL (List.replicate (k + 1) true) ++ Y) (0 :: R)) :
    AV (tokL (false :: List.replicate k true) ++ 0 :: 0 :: Y) R := by
  apply lsweep; apply turn
  show Cr (0 :: 1 :: 0 :: Y) (psi (List.replicate k true) (0 :: R))
  rw [psi_rep]; apply rsweep; rw [chi_rep, tokL_rep_succ]; exact h

/-- Case (i): the last eat is not the first token. The right sweep crosses the blocks after it,
    reads the eat's `0` with the block before it as `0 0 1`, and turns on that block's last `1`. -/
theorem cyc_c (pre : List Bool) (m : Nat) (Y R : List Sym)
    (h : AV (0 :: 0 :: (tokL (List.replicate (m + 1) true) ++ Y)) (0 :: psi pre R)) :
    AV (tokL (pre ++ true :: false :: List.replicate m true) ++ 0 :: 0 :: Y) R := by
  apply lsweep
  apply turn
  have e1 : psi (pre ++ true :: false :: List.replicate m true) R
      = tokR (List.replicate m RT.t011 ++ [RT.t001]) ++ 1 :: psi pre R := by
    rw [psi_append]
    show psi (List.replicate m true) (0 :: 0 :: 1 :: 1 :: psi pre R) = _
    rw [psi_rep, tokR_append]; simp [tokR]
  rw [e1]
  apply rsweep
  have e2 : chi (List.replicate m RT.t011 ++ [RT.t001]) (0 :: 1 :: 0 :: Y)
      = 0 :: 0 :: 0 :: (tokL (List.replicate (m + 1) true) ++ Y) := by
    rw [chi_append, chi_rep, tokL_rep_succ]; rfl
  rw [e2]
  exact t1 _ _ h

/-- The left sweep eats a `1 1`. -/
theorem pend (ts : List Bool) (L R : List Sym) (h : AV L (0 :: 0 :: psi ts R)) :
    AV (tokL ts ++ 1 :: 1 :: L) R :=
  lsweep ts _ R (eat _ _ (eat _ _ h))

/-- The left sweep halts on a `0 1 1`. -/
theorem phalt (ts : List Bool) (L R : List Sym) : AV ((tokL ts ++ [0]) ++ 1 :: 1 :: L) R := by
  rw [List.append_assoc]; exact lsweep ts _ R (hlt _ _)

/-- A clean growth: blocks then `0 0`, with only `0 1` to the right. -/
theorem grow (k : Nat) (Y R : List Sym) (hR : hd0 R = 0)
    (h : AV (tokL (List.replicate (k + 1) true) ++ Y) (0 :: 1 :: R.tail)) :
    AV (tokL (List.replicate k true) ++ 0 :: 0 :: Y) (0 :: 1 :: R) :=
  cyc_a k Y _ (t0 _ _ hR h)

/-! ## The wall

After a break (case (i)) from a clean configuration, `L = 0 0 Y` and the right side holds the
left sweep's earlier tokens as a wall `ψ`, nearest the break first. Each cycle moves one token of
it back to the left, in one of two modes: `L = 0 0 Y` (normal) or `L = 1 0 0 Y` (eat mode, after
the wall's first eat). -/

/-- Normal mode, a block: `0 0 1` and `t1`, `Y := 0 1 0 Y`. -/
theorem ws_nb (Y R : List Sym) (h : AV (0 :: 0 :: 0 :: 1 :: 0 :: Y) (0 :: R)) :
    AV (0 :: 0 :: Y) (0 :: 0 :: 1 :: 1 :: R) := by
  apply turn
  exact rsweep [.t001] _ (1 :: R) (t1 _ _ h)

/-- Normal mode, an eat (then a block): `0 0 0 1` and `t1`, into eat mode, `Y := 0 1 0 Y`. -/
theorem ws_ne (Y R : List Sym) (h : AV (1 :: 0 :: 0 :: 0 :: 1 :: 0 :: Y) (0 :: R)) :
    AV (0 :: 0 :: Y) (0 :: 0 :: 0 :: 1 :: 1 :: R) := by
  apply turn
  exact rsweep [.t0001] _ (1 :: R) (t1 _ _ h)

/-- Eat mode, a block: the eat, then as `ws_ne`. -/
theorem ws_eb (Y R : List Sym) (h : AV (1 :: 0 :: 0 :: 0 :: 1 :: 0 :: Y) (0 :: R)) :
    AV (1 :: 0 :: 0 :: Y) (0 :: 0 :: 1 :: 1 :: R) :=
  eat _ _ (ws_ne Y R h)

/-- Eat mode, an eat (then a block): the eat, `tb`, then `0 1 1` and `t1`; `Y := 1 0 1 0 Y`. -/
theorem ws_ee (Y R : List Sym) (h : AV (1 :: 0 :: 0 :: 1 :: 0 :: 1 :: 0 :: Y) (0 :: R)) :
    AV (1 :: 0 :: 0 :: Y) (0 :: 0 :: 0 :: 1 :: 1 :: R) := by
  apply eat
  apply turn
  apply tb4
  apply turn
  exact rsweep [.t011] _ (1 :: R) (t1 _ _ h)

/-- The wall is empty (normal mode): `0 0 1`, then `tb`. -/
theorem wend0 (W R : List Sym) (hR : allZero R = true)
    (h : AV (0 :: 0 :: 0 :: 0 :: 0 :: 1 :: 0 :: W) (0 :: 1 :: R.tail.tail.tail.tail)) :
    AV (0 :: 0 :: W) (0 :: 0 :: 1 :: R) := by
  apply turn
  exact rsweep [.t001] _ R (tbz _ R hR h)

/-- A last eat in normal mode, or an empty wall in eat mode after its eat: `0 0 0 1`, `tb`. -/
theorem wend1 (W R : List Sym) (hR : allZero R = true)
    (h : AV (0 :: 0 :: 1 :: 0 :: 0 :: 0 :: 1 :: 0 :: W) (0 :: 1 :: R.tail.tail.tail.tail)) :
    AV (0 :: 0 :: W) (0 :: 0 :: 0 :: 1 :: R) := by
  apply turn
  exact rsweep [.t0001] _ R (tbz _ R hR h)

/-- A last eat in eat mode, after its eat: `tb`, then `0 1 1` and `tb`. -/
theorem wend2 (W R : List Sym) (hR : allZero R = true)
    (h : AV (0 :: 0 :: 1 :: 0 :: 0 :: 1 :: 0 :: 1 :: 0 :: W) (0 :: 1 :: R.tail.tail.tail.tail)) :
    AV (0 :: 0 :: W) (0 :: 0 :: 0 :: 0 :: 1 :: R) := by
  apply turn
  apply tb4
  apply turn
  exact rsweep [.t011] _ R (tbz _ R hR h)

/-! ## After the first growth

A *clean* configuration has `A` on a slot with only `0 1` and blanks to its right. -/

section Post

variable (L : List Sym)

/-- Every clean configuration whose cells before the barrier are tokens then `Y`. -/
def Hy (Y : List Sym) : Prop :=
  ∀ (ts : List Bool) (R : List Sym), allZero R = true → free ((tokL ts ++ Y) ++ [1]) = true →
    AV ((tokL ts ++ Y) ++ 1 :: 1 :: L) (0 :: 1 :: R)

theorem hy_pre {Y : List Sym} (H : Hy L Y) (us : List Bool) : Hy L (tokL us ++ Y) := by
  intro ts R hR hf
  have e : tokL ts ++ (tokL us ++ Y) = tokL (ts ++ us) ++ Y := by simp
  rw [e] at hf ⊢; exact H _ R hR hf

/-- The piece a normal wall ends in, `0 0 0 0 0 1 0`: two growths, three blocks. -/
theorem res1 {Y : List Sym} (H : Hy L Y) (hY : free (Y ++ [1]) = true) (R : List Sym)
    (hR : allZero R = true) :
    AV (0 :: 0 :: 0 :: 0 :: 0 :: 1 :: 0 :: (Y ++ 1 :: 1 :: L)) (0 :: 1 :: R) := by
  have a0 := allZero_tail hR
  have a1 := allZero_tail a0.2
  refine grow 0 (0 :: 0 :: 0 :: 1 :: 0 :: (Y ++ 1 :: 1 :: L)) R a0.1 ?_
  refine grow 1 (0 :: 1 :: 0 :: (Y ++ 1 :: 1 :: L)) R.tail a1.1 ?_
  exact H (List.replicate 3 true) R.tail.tail a1.2
    (by rw [List.append_assoc, free_rep]; exact hY)

/-- `0 0 1 0 0 0 1 0`: a growth, a break with nothing before it, an empty wall, then `res1`:
    five blocks. -/
theorem res2 {Y : List Sym} (H : Hy L Y) (hY : free (Y ++ [1]) = true) (R : List Sym)
    (hR : allZero R = true) :
    AV (0 :: 0 :: 1 :: 0 :: 0 :: 0 :: 1 :: 0 :: (Y ++ 1 :: 1 :: L)) (0 :: 1 :: R) := by
  have a0 := allZero_tail hR
  refine grow 0 (1 :: 0 :: 0 :: 0 :: 1 :: 0 :: (Y ++ 1 :: 1 :: L)) R a0.1 ?_
  refine cyc_c [] 0 (0 :: 1 :: 0 :: (Y ++ 1 :: 1 :: L)) _ ?_
  refine wend0 _ R.tail a0.2 ?_
  exact res1 L (hy_pre L H [true, true]) (by simpa [tokL] using hY) _
    (allZero_tail4 a0.2)

/-- `0 0 1 0 0 1 0 1 0`: as `res2`, leaving `blk^4 eat blk`. -/
theorem res3 {Y : List Sym} (H : Hy L Y) (hY : free (Y ++ [1]) = true) (R : List Sym)
    (hR : allZero R = true) :
    AV (0 :: 0 :: 1 :: 0 :: 0 :: 1 :: 0 :: 1 :: 0 :: (Y ++ 1 :: 1 :: L)) (0 :: 1 :: R) := by
  have a0 := allZero_tail hR
  refine grow 0 (1 :: 0 :: 0 :: 1 :: 0 :: 1 :: 0 :: (Y ++ 1 :: 1 :: L)) R a0.1 ?_
  refine cyc_c [] 0 (1 :: 0 :: 1 :: 0 :: (Y ++ 1 :: 1 :: L)) _ ?_
  refine wend0 _ R.tail a0.2 ?_
  exact res1 L (hy_pre L H [true, false, true]) (by simpa [tokL] using hY) _
    (allZero_tail4 a0.2)

/-- The wall, read from the end of `pre` (the token nearest the break first), in either mode,
    ends in a clean configuration `tokL ts ++ Y`. -/
theorem wall : ∀ (n : Nat) (pre : List Bool), pre.length ≤ n → iso pre = true →
    ∀ (Y : List Sym), free (Y ++ [1]) = true → Hy L Y → ∀ (R : List Sym), allZero R = true →
    AV (0 :: 0 :: (Y ++ 1 :: 1 :: L)) (0 :: psi pre (0 :: 1 :: R)) ∧
    AV (1 :: 0 :: 0 :: (Y ++ 1 :: 1 :: L)) (0 :: psi pre (0 :: 1 :: R)) := by
  intro n
  induction n with
  | zero =>
    intro pre hp _ Y hY H R hR
    have : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨wend0 _ R hR (res1 L H hY _ (allZero_tail4 hR)),
      eat _ _ (wend1 _ R hR (res2 L H hY _ (allZero_tail4 hR)))⟩
  | succ n ih =>
    intro pre hp hiso Y hY H R hR
    rcases List.eq_nil_or_concat pre with rfl | ⟨pre', t, rfl⟩
    · exact ⟨wend0 _ R hR (res1 L H hY _ (allZero_tail4 hR)),
        eat _ _ (wend1 _ R hR (res2 L H hY _ (allZero_tail4 hR)))⟩
    · rw [List.concat_eq_append] at hp hiso ⊢
      have hp' : pre'.length ≤ n := by simp at hp; omega
      have hiso' : iso pre' = true := iso_left _ _ hiso
      rw [psi_append]
      cases t with
      | true =>
        have hY' : free ((0 :: 1 :: 0 :: Y) ++ [1]) = true := by simpa using hY
        have := ih pre' hp' hiso' (0 :: 1 :: 0 :: Y) hY' (hy_pre L H [true]) R hR
        exact ⟨ws_nb _ _ this.1, ws_eb _ _ this.2⟩
      | false =>
        rcases List.eq_nil_or_concat pre' with rfl | ⟨pre'', t2, rfl⟩
        · exact ⟨wend1 _ R hR (res2 L H hY _ (allZero_tail4 hR)),
            eat _ _ (wend2 _ R hR (res3 L H hY _ (allZero_tail4 hR)))⟩
        · rw [List.concat_eq_append] at hp' hiso' ⊢
          have ht2 : t2 = true := iso_mid pre'' t2 (by simpa using hiso)
          subst ht2
          have hp'' : pre''.length ≤ n := by simp at hp'; omega
          have hiso'' : iso pre'' = true := iso_left _ _ hiso'
          rw [psi_append]
          have hY1 : free ((0 :: 1 :: 0 :: Y) ++ [1]) = true := by simpa using hY
          have hY2 : free ((1 :: 0 :: 1 :: 0 :: Y) ++ [1]) = true := by simpa using hY
          have h1 := ih pre'' (by omega) hiso'' (0 :: 1 :: 0 :: Y) hY1 (hy_pre L H [true]) R hR
          have h2 := ih pre'' (by omega) hiso'' (1 :: 0 :: 1 :: 0 :: Y) hY2
            (hy_pre L H [false, true]) R hR
          exact ⟨ws_ne _ _ h1.2, ws_ee _ _ h2.2⟩

variable (hEnd : ∀ R, AV L (0 :: R))

include hEnd

/-- Rounds: a clean configuration `tokL ts ++ x` reaches a halt, the end of the phase, or a clean
    configuration `tokL ts₂ ++ x₂`, `x₂` what lies beyond `x`'s first turn. -/
theorem post : ∀ (n : Nat) (x : List Sym) (ts : List Bool) (R : List Sym), x.length ≤ n →
    free ((tokL ts ++ x) ++ [1]) = true → allZero R = true →
    AV ((tokL ts ++ x) ++ 1 :: 1 :: L) (0 :: 1 :: R) := by
  intro n
  induction n with
  | zero =>
    intro x ts R hx _ _
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [List.append_nil]; exact pend ts L _ (hEnd _)
  | succ n ih =>
    intro x ts R hx hf hR
    have hfx : free (x ++ [1]) = true := by
      rw [List.append_assoc] at hf; exact free_of_append hf
    obtain ⟨ts', hts⟩ := lparse _ x (Nat.le_refl _) hfx
    rcases hts with rfl | rfl | ⟨x', rfl⟩
    · rw [← tokL_append]; exact pend _ L _ (hEnd _)
    · have := phalt (ts ++ ts') L (0 :: 1 :: R)
      simpa [List.append_assoc] using this
    · have e : (tokL ts ++ (tokL ts' ++ 0 :: 0 :: x')) ++ 1 :: 1 :: L
          = tokL (ts ++ ts') ++ 0 :: 0 :: (x' ++ 1 :: 1 :: L) := by simp
      rw [e]
      have hf2 : free (tokL (ts ++ ts') ++ 0 :: 0 :: (x' ++ [1])) = true := by
        simpa [List.append_assoc] using hf
      have hiso := iso_of_free _ _ hf2
      have hx' : free (x' ++ [1]) = true := by simpa using free_of_append hf2
      have hlen : x'.length ≤ n := by simp at hx; omega
      have IH : Hy L x' := fun us R' hR' hf' => ih x' us R' hlen hf' hR'
      rcases forms _ hiso with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨pre, m, hk⟩
      · rw [hk]
        refine grow k _ R (allZero_tail hR).1 ?_
        have := IH (List.replicate (k + 1) true) R.tail (allZero_tail hR).2
          (by rw [List.append_assoc, free_rep]; exact hx')
        simpa [List.append_assoc] using this
      · rw [hk]
        refine cyc_b k _ _ ?_
        refine rsweep [.t001] _ R ?_
        refine tbz _ R hR ?_
        have b0 := allZero_tail (allZero_tail4 hR)
        have b1 := allZero_tail b0.2
        refine grow 0 (0 :: 0 :: (tokL (List.replicate (k + 1) true) ++ (x' ++ 1 :: 1 :: L)))
          _ b0.1 ?_
        refine grow 1 (tokL (List.replicate (k + 1) true) ++ (x' ++ 1 :: 1 :: L)) _ b1.1 ?_
        have := IH (List.replicate (k + 3) true) _ b1.2
          (by rw [List.append_assoc, free_rep]; exact hx')
        have er : List.replicate (k + 3) true
            = List.replicate 2 true ++ List.replicate (k + 1) true := by
          rw [List.replicate_append_replicate]; congr 1; omega
        rw [er, tokL_append] at this
        simpa [List.append_assoc] using this
      · rw [hk]
        refine cyc_c pre m _ _ ?_
        have hpre : iso pre = true := iso_left pre _ (by rw [← hk]; exact hiso)
        have H : Hy L (tokL (List.replicate (m + 1) true) ++ x') := hy_pre L IH _
        have := (wall L pre.length pre (Nat.le_refl _) hpre
          (tokL (List.replicate (m + 1) true) ++ x')
          (by rw [List.append_assoc, free_rep]; exact hx') H R hR).1
        simpa [List.append_assoc] using this

end Post

/-! ## Before the first growth -/

section Phase

variable (L : List Sym) (hEnd : ∀ R, AV L (0 :: R))

include hEnd

/-- The right sweep after a case (ii) turn, `C` on `Rr` with `P = U ++ 0 :: 1 :: 0 :: x'` behind
    it (the left turn wrote the `1`). It turns on a `1`, a `0 1 0` or four blanks: past the last
    1, a growth, into `post`; otherwise back to a configuration whose cells up to the left turn's
    `1` are those before it, and whose extent `IH` is told is no larger. -/
theorem rtail (K : Nat) (x' U : List Sym)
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
  rcases hR₂ with ⟨R', rfl⟩ | ⟨R', rfl, hR'⟩ | hZ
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
        have e2 : chi ss [] ++ ((U ++ 0 :: 1 :: 0 :: x') ++ [1])
            = 0 :: ((S ++ 1 :: 0 :: x') ++ [1]) := by
          rw [← List.cons_append, ← List.cons_append, ← hcS]; simp
        rw [e2] at hfc; exact free_cons_tail hfc
      exact IH S R' (by simp at hK ⊢; omega) hf'
    · exact al1 _ _
  · apply t0 _ _ hR'
    by_cases hz : allZero R' = true
    · have := post L hEnd _ (chi ss [] ++ U ++ 0 :: 1 :: 0 :: x') [] R'.tail (Nat.le_refl _)
        (by simpa [List.append_assoc, tokL] using hfc) (allZero_tail hz).2
      simpa [List.append_assoc, tokL] using this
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
        have h1 : len1 (tokR ss ++ 0 :: 1 :: 0 :: T)
            = (tokR ss).length + 1 + 1 + len1 (0 :: T) := by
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
  · by_cases hz : allZero R₂.tail.tail.tail.tail = true
    · obtain ⟨h0, h1, h2, h3⟩ := hZ
      apply tb _ _ h0 h1 h2 h3
      have := post L hEnd _ (0 :: (chi ss [] ++ U ++ 0 :: 1 :: 0 :: x')) [] _ (Nat.le_refl _)
        (by simpa [List.append_assoc, tokL] using hfc) hz
      simpa [List.append_assoc, tokL] using this
    · have hz' : allZero R₂.tail.tail.tail.tail = false := by
        cases h : allZero R₂.tail.tail.tail.tail
        · rfl
        · exact absurd h hz
      obtain ⟨T, rfl, hT⟩ := not_allZero_4 hZ hz'
      apply tb4
      have hT1 := len1_pos hT
      have a1 := len1_cons_pos 0 hT1
      have a2 := len1_cons_pos 0 (l := 0 :: T) (by omega)
      have a3 := len1_cons_pos 0 (l := 0 :: 0 :: T) (by omega)
      have a4 := len1_cons_pos 0 (l := 0 :: 0 :: 0 :: T) (by omega)
      have a5 := len1_append_pos (tokR ss) (l2 := 0 :: 0 :: 0 :: 0 :: T) (by omega)
      have a6 : len1 (0 :: 1 :: T) = len1 T + 2 := by
        rw [len1_zero_pos (by rw [len1_one]; omega), len1_one]
      have e : 0 :: (chi ss [] ++ ((U ++ 0 :: 1 :: 0 :: x') ++ 1 :: 1 :: L))
          = ((0 :: chi ss [] ++ U ++ [0]) ++ 1 :: 0 :: x') ++ 1 :: 1 :: L := by simp
      rw [e]
      refine IH _ (1 :: T) ?_ ?_
      · rw [a6]
        simp only [List.length_append, List.length_cons, List.length_nil, chi_len,
          List.cons_append] at hK a5 ⊢
        omega
      · have e2 : ((0 :: chi ss [] ++ U ++ [0]) ++ 1 :: 0 :: x') ++ [1]
            = 0 :: (chi ss [] ++ ((U ++ 0 :: 1 :: 0 :: x') ++ [1])) := by simp
        rw [e2, free_zero]; exact hfc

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
        refine rtail L hEnd K x' (tokL (List.replicate k true)) ?_ IH (0 :: R) ?_
        · rw [List.append_assoc, free_rep]; simpa [free_one] using hx'
        · simp [tokL_rep_len] at hK ⊢; omega
      · rw [List.append_assoc, List.cons_append, List.cons_append]
        apply cyc_b
        have e : tokL (List.replicate (k + 1) true) ++ (x' ++ 1 :: 1 :: L)
            = (tokL (List.replicate k true) ++ 0 :: 1 :: 0 :: x') ++ 1 :: 1 :: L := by
          rw [← tokL_rep_succ]; simp
        rw [e]
        refine rtail L hEnd K x' (tokL (List.replicate k true)) ?_ IH (0 :: 0 :: R) ?_
        · rw [List.append_assoc, free_rep]; simpa [free_one] using hx'
        · have := len1_cons_le 0 (0 :: R)
          simp [tokL, tokL_rep_len] at hK this ⊢; omega
      · rw [List.append_assoc, List.cons_append, List.cons_append]
        apply cyc_c
        have e : 0 :: 0 :: (tokL (List.replicate (m + 1) true) ++ (x' ++ 1 :: 1 :: L))
            = ((0 :: 0 :: tokL (List.replicate m true) ++ [0]) ++ 1 :: 0 :: x')
              ++ 1 :: 1 :: L := by
          rw [← tokL_rep_succ]; simp
        rw [e]
        apply IH
        · have h1 := len1_cons_le 0 (psi pre (0 :: R))
          have h3 := len1_append_le (psi pre []) (0 :: R)
          rw [← psi_out] at h3
          have h4 := psi_len pre []
          simp [tokL, tokL_rep_len] at hK h4 ⊢
          omega
        · have e2 : ((0 :: 0 :: tokL (List.replicate m true) ++ [0]) ++ 1 :: 0 :: x') ++ [1]
              = 0 :: 0 :: (tokL (List.replicate m true) ++ 0 :: 1 :: 0 :: (x' ++ [1])) := by
            simp
          rw [e2, free_zero, free_zero, free_rep]; simpa [free_one] using hx'

/-- Every configuration of the phase halts, enters `N`, or ends the phase. -/
theorem phase (x R : List Sym) (hf : free (x ++ [1]) = true) : AV (x ++ 1 :: 1 :: L) (0 :: R) :=
  pre L hEnd (x.length + 1 + len1 (0 :: R)) _ x R (Nat.le_refl _) (Nat.le_refl _) hf

end Phase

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

/-- `B` on blanks: it writes a 1, steps back and turns on it within six steps. -/
theorem br_nil (P : List Sym) : Br P [] :=
  br0 P [] (cl_any P [1] (dr1 _ [] (br0 _ [] (cl1 _ _ (a_any _ _)))))

theorem dr_nil (P : List Sym) : Dr P [] := dr0 P [] (br_nil _)

theorem cr_nil (P : List Sym) : Cr P [] := cr0 P [] (dr_nil _)

/-- `C`, `D` or `B` moving right reaches a halt or `N`. -/
theorem right_any : ∀ (n : Nat) (R P : List Sym), R.length ≤ n → Cr P R ∧ Dr P R ∧ Br P R
  | _, [], P, _ => ⟨cr_nil P, dr_nil P, br_nil P⟩
  | 0, _ :: _, _, hn => by simp at hn
  | n + 1, r :: R, P, hn => by
    have hR : R.length ≤ n := by simp at hn; omega
    have ih := fun P' => right_any n R P' hR
    rcases sym_cases r with rfl | rfl
    · exact ⟨cr0 _ _ (ih _).2.1, dr0 _ _ (ih _).2.2, br0 _ _ (cl_any _ _ (dr1 _ _ (ih _).2.2))⟩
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
    show free (hd0 l :: l.tail) = true
    cases l with
    | nil => rfl
    | cons b l => exact h
  · refine ⟨_, _, step_B1 l r, ?_⟩
    change free l = true at h
    show free (hd0 r :: 0 :: l) = true
    rw [free_cons_zero]; exact h
  · refine ⟨_, _, step_C0 l r, ?_⟩
    change free ((0 : Sym) :: l) = true at h
    show (decide (hd0 ((0 : Sym) :: l) = 0) && free (0 :: l)) = true
    rw [h]; rfl
  · refine ⟨_, _, step_C1 l r, ?_⟩
    change free ((1 : Sym) :: l) = true at h
    show (decide (hd0 l = 0) && free l.tail) = true
    simp only [free_one, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have : hd0 l = 0 := by
      rcases sym_cases (hd0 l) with h0 | h0
      · exact h0
      · rw [h0] at h1; simp at h1
    simp [this, free_tail h2]
  · refine ⟨_, _, step_D0 l r, ?_⟩
    change (decide (hd0 l = 0) && free l) = true at h
    show free (0 :: l) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [free_zero]; exact h.2
  · refine ⟨_, _, step_D1 l r, ?_⟩
    change (decide (hd0 l = 0) && free l) = true at h
    show free (1 :: l) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    rw [free_one]; simp [h1, h2]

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

/-- `1LB---_1LC0RC_0RD0LA_0RB1RB` halts from a configuration exactly when `decider` says so. -/
theorem decided_table : MachineDecidedBy machine decider :=
  machineDecidedBy_of_stop nonhalt reaches_all

/-- `machine` is the table of code 4,119,629,513, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 4119629513 := by decide +kernel

/-- The same theorem for the machine of the hole's code. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 4119629513) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Zigzags.T22

#print axioms Decidability.M4N2.Zigzags.T22.decided
