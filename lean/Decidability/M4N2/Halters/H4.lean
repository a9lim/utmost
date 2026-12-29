import Utmost.Cell

/-!
# `0LB---_1LC1LB_1RD0RD_1LA1RC`: halting from every configuration

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 837,212,071) that halts from every
start (`decidability/targets/4x2-halters.md`, H4; `4x2-halter-rounds.md`; `4x2-h4.md`).
`A`: 0 → 0LB, 1 halts. `B`: 0 → 1LC, 1 → 1LB. `C`: 0 → 1RD, 1 → 0RD. `D`: 0 → 1LA, 1 → 1RC.

**Rounds.** From `B` on a cell the machine walks left over 1s to the first 0, writes 1 there,
toggles the cell beyond it (`C`), and sweeps right with `D` on every other cell, which must
hold 1, and `C` toggling the cells between. At the first `D` cell holding 0 it writes 1 and
steps back as `A`, which halts if the toggled cell before it holds 1 and otherwise hands over
to `B` two cells left of the stop. `round` is that macro step on tapes, and `round_sound` ties
it to the machine.

**Coordinates.** At a round start `B` reads the head of `u` (the tape read leftwards from the
head) and the right half-tape reads `0 1^j R`. With `d` the number of leading 1s of `u`:

- `d` odd (a *Z-round*, `round_Z`): `u` becomes `zstep u = (10)^m 1 x̄ v` (where
  `u = 1^d 0 x v`, `d = 2m+1`) and `j` grows by one; `R` is untouched.
- `d` even (an *S-round*): the sweep runs through the block. With `R` empty it halts when `j`
  is odd and otherwise leaves `Sform a b v = (10)^a 111 (01)^b v` with right half `0 1`
  (`round_S`, `j = 2a+2`, `d = 2b`); with `R` non-empty the new right half is `0 1 R'` for a
  proper suffix `R'` of `R` (`round_S_gen`).

**The argument.**

1. *Phases end* (`phase_ind`): Z-rounds reach an even `d`. The list length of `u` falls at
   each Z-round except at the left end (`u = 1^d`), after which `(10)^m 11` reaches an even
   `d` within nine Z-rounds (`zsim` checks, `(10)^5` alone for every `m ≥ 5`).
2. *Ladder* (`ladder_checks`): from `Sform a b v` with `a ≤ 7` the run halts or reaches a round
   start with right half `0 1^j`, `j ≥ 2a+3`, before reading `v` (one cell of `v` for
   `a = 2, b = 1`). A simulation on the known prefix (`psim`, `psim_sound`) checks this for
   `b = 1` and `b = 2`, the second standing for every `b ≥ 2`. By 1 such a round start ends
   its phase in a halt or in `Sform a' …` with `a' > a`.
3. *Top* (`top_check`): every tape whose `u` starts `(10)^8 1` halts before the run reads
   further. So `Sform a b v` halts for `a ≥ 8`, and by downward induction for every `a`
   (`sform_halts`); with 1, every round start with `R` empty halts (`phase2`).
4. *Phase I* (`phase1`): with `R` non-empty, by induction on the length of `R` and 1.

Every `B` configuration reaches a round start after one round (`round_shape`), and `A`, `C`, `D`
reach `B` or halt, so the machine halts from every configuration (`halts_all`), and the decider
that always answers `true` is correct. (A rank with `B:[0].*` and `D:.*[0]` exempt also goes
through, `utmost rank SPEC --sweep --exempt 'B:[0].*' --exempt 'D:.*[0]'`, but it isn't needed.)
-/

namespace Decidability.M4N2.Halters.H4

open Utmost

/-- Standard-format TM (4, 2): `0LB---_1LC1LB_1RD0RD_1LA1RC` -/
def machine : TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | _, _ => .halt

/-! ## Steps -/

abbrev Sym := Fin 2

/-- The head of a half-tape, blank beyond its end. -/
def hd0 (l : List Sym) : Sym := l.headD 0

/-- What `C` writes. -/
def tog (x : Sym) : Sym := if x = 1 then 0 else 1

theorem sym_cases (x : Sym) : x = 0 ∨ x = 1 := by
  revert x; decide

theorem eq_zero_of_ne_one {x : Sym} (h : ¬x = 1) : x = 0 := by
  rcases sym_cases x with h' | h'
  · exact h'
  · exact absurd h' h

theorem step_A0 (l r : List Sym) :
    step machine (.running 0 ⟨l, 0, r⟩) = .running 1 ⟨l.tail, hd0 l, 0 :: r⟩ := by
  cases l <;> rfl

theorem step_B0 (l r : List Sym) :
    step machine (.running 1 ⟨l, 0, r⟩) = .running 2 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem step_B1 (l r : List Sym) :
    step machine (.running 1 ⟨l, 1, r⟩) = .running 1 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem step_C (l : List Sym) (s : Sym) (r : List Sym) :
    step machine (.running 2 ⟨l, s, r⟩) = .running 3 ⟨tog s :: l, hd0 r, r.tail⟩ := by
  rcases sym_cases s with rfl | rfl <;> cases r <;> rfl

theorem step_D0 (l r : List Sym) :
    step machine (.running 3 ⟨l, 0, r⟩) = .running 0 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem step_D1 (l r : List Sym) :
    step machine (.running 3 ⟨l, 1, r⟩) = .running 2 ⟨1 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

/-- One step back: a configuration halts if its successor does. -/
theorem hs {q q' : Fin 4} {t t' : Tape 2} (hst : step machine (.running q t) = .running q' t')
    (h : HaltsFrom machine q' t') : HaltsFrom machine q t := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + 1, ?_⟩
  show (run machine k (step machine (.running q t))).isHalted = true
  rw [hst]
  exact hk

theorem halts_A1 (l r : List Sym) : HaltsFrom machine 0 ⟨l, 1, r⟩ := ⟨1, rfl⟩

/-! ## Rounds -/

/-- `B` on `h` walks left over 1s; the half-tapes when it reads a 0. -/
def walk : Sym → List Sym → List Sym → List Sym × List Sym
  | h, [], r => if h = 1 then ([], 1 :: r) else ([], r)
  | h, x :: l, r => if h = 1 then walk x l (1 :: r) else (x :: l, r)

/-- `D` on a 0 with left half `acc`: `A` halts on a 1, and on a 0 hands over to `B`. -/
def stop (acc r : List Sym) : Option (Tape 2) :=
  if hd0 acc = 1 then none else some ⟨acc.tail.tail, hd0 acc.tail, 0 :: 1 :: r⟩

/-- `D` on a 1 with half-tapes `acc` and `r`, sweeping right; `none` is a halt. -/
def sweep : List Sym → List Sym → Option (Tape 2)
  | acc, [] => stop (1 :: 1 :: acc) []
  | acc, [y] => stop (tog y :: 1 :: acc) []
  | acc, y :: z :: r => if z = 1 then sweep (tog y :: 1 :: acc) r else stop (tog y :: 1 :: acc) r

/-- One round from `B`: the next configuration of `B`, or `none` if the machine halts first. -/
def round (t : Tape 2) : Option (Tape 2) :=
  sweep (tog (hd0 (walk t.head t.left t.right).1) :: (walk t.head t.left t.right).1.tail)
    (walk t.head t.left t.right).2

/-- `B` halts from where a round leads (trivially after a halt). -/
def OH : Option (Tape 2) → Prop
  | none => True
  | some t => HaltsFrom machine 1 t

theorem walk_sound : ∀ (h : Sym) (l r : List Sym),
    HaltsFrom machine 1 ⟨(walk h l r).1, 0, (walk h l r).2⟩ → HaltsFrom machine 1 ⟨l, h, r⟩
  | h, [], r, H => by
    by_cases hh : h = 1
    · subst hh
      exact hs (step_B1 _ _) H
    · have h0 := eq_zero_of_ne_one hh
      subst h0
      exact H
  | h, x :: l, r, H => by
    by_cases hh : h = 1
    · subst hh
      exact hs (step_B1 _ _) (walk_sound x l (1 :: r) H)
    · have h0 := eq_zero_of_ne_one hh
      subst h0
      exact H

theorem stop_sound (acc r : List Sym) (H : OH (stop acc r)) :
    HaltsFrom machine 3 ⟨acc, 0, r⟩ := by
  refine hs (step_D0 _ _) ?_
  by_cases h : hd0 acc = 1
  · rw [h]
    exact halts_A1 _ _
  · rw [eq_zero_of_ne_one h]
    unfold stop at H
    rw [if_neg h] at H
    exact hs (step_A0 _ _) H

theorem sweep_sound : ∀ (acc r : List Sym), OH (sweep acc r) → HaltsFrom machine 3 ⟨acc, 1, r⟩
  | acc, [], H => hs (step_D1 _ _) (hs (step_C _ _ _) (stop_sound (1 :: 1 :: acc) [] H))
  | acc, [y], H => hs (step_D1 _ _) (hs (step_C _ _ _) (stop_sound (tog y :: 1 :: acc) [] H))
  | acc, y :: z :: r, H => by
    refine hs (step_D1 _ _) (hs (step_C _ _ _) ?_)
    show HaltsFrom machine 3 ⟨tog y :: 1 :: acc, z, r⟩
    by_cases hz : z = 1
    · subst hz
      exact sweep_sound _ r (by simpa [sweep] using H)
    · rw [eq_zero_of_ne_one hz]
      exact stop_sound _ r (by simpa [sweep, hz] using H)

theorem round_sound (t : Tape 2) (H : OH (round t)) : HaltsFrom machine 1 t := by
  obtain ⟨l, h, r⟩ := t
  apply walk_sound
  exact hs (step_B0 _ _) (hs (step_C _ _ _) (sweep_sound _ _ H))

/-! ## Rounds in coordinates -/

/-- The configuration of `B` on the head of `u`, the rest of `u` to its left. -/
def cfg (u r : List Sym) : Tape 2 := ⟨u.tail, hd0 u, r⟩

/-- The number of leading 1s. -/
def lead1 : List Sym → Nat
  | [] => 0
  | x :: u => if x = 1 then lead1 u + 1 else 0

/-- `(01)^m` in front of `acc`. -/
def pairs : Nat → List Sym → List Sym
  | 0, acc => acc
  | m + 1, acc => 0 :: 1 :: pairs m acc

/-- What a Z-round leaves: `1^(2m+1) 0 x v ↦ (10)^m 1 x̄ v`. -/
def zstep (u : List Sym) : List Sym :=
  1 :: pairs (lead1 u / 2) (tog (hd0 (u.drop (lead1 u + 1))) :: u.drop (lead1 u + 2))

/-- What an S-round with `j = 2a+2` and `d = 2b` leaves: `(10)^a 111 (01)^b v`. -/
def Sform (a b : Nat) (v : List Sym) : List Sym := 1 :: pairs a (1 :: 1 :: pairs b v)

theorem pairs_shift (m : Nat) (acc : List Sym) : pairs m (0 :: 1 :: acc) = pairs (m + 1) acc := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [pairs, ih]

theorem pairs_append (m : Nat) (X v : List Sym) : pairs m (X ++ v) = pairs m X ++ v := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [pairs, ih, List.cons_append]

theorem pairs_add (m k : Nat) (X : List Sym) : pairs (m + k) X = pairs m (pairs k X) := by
  induction m with
  | zero => simp [pairs]
  | succ m ih => rw [Nat.succ_add]; simp only [pairs, ih]

theorem length_pairs (m : Nat) (X : List Sym) : (pairs m X).length = 2 * m + X.length := by
  induction m with
  | zero => simp [pairs]
  | succ m ih => simp only [pairs, List.length_cons, ih]; omega

theorem lead1_one (u : List Sym) : lead1 (1 :: u) = lead1 u + 1 := rfl

theorem lead1_zero (u : List Sym) : lead1 (0 :: u) = 0 := rfl

theorem walk_one_cons (x : Sym) (l r : List Sym) : walk 1 (x :: l) r = walk x l (1 :: r) := rfl

theorem walk_zero (l r : List Sym) : walk 0 l r = (l, r) := by
  cases l <;> rfl

theorem walk_cfg : ∀ (u r : List Sym),
    walk (hd0 u) u.tail r = ((u.drop (lead1 u)).tail, List.replicate (lead1 u) 1 ++ r)
  | [], r => rfl
  | x :: u, r => by
    rcases sym_cases x with rfl | rfl
    · show walk 0 u r = _
      rw [walk_zero, lead1_zero]
      rfl
    · rw [lead1_one]
      cases u with
      | nil => rfl
      | cons y u =>
        show walk 1 (y :: u) r = _
        rw [walk_one_cons]
        exact (walk_cfg (y :: u) (1 :: r)).trans (by
          rw [List.replicate_succ', List.append_assoc]
          rfl)

theorem round_cfg (u r : List Sym) :
    round (cfg u r) = sweep (tog (hd0 (u.drop (lead1 u + 1))) :: u.drop (lead1 u + 2))
      (List.replicate (lead1 u) 1 ++ r) := by
  unfold round cfg
  simp only [walk_cfg, List.tail_drop]

theorem sweep_ones (m : Nat) : ∀ (acc s : List Sym),
    sweep acc (List.replicate (2 * m) 1 ++ s) = sweep (pairs m acc) s := by
  induction m with
  | zero => intro acc s; rfl
  | succ m ih =>
    intro acc s
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
    rw [show (1 :: 1 :: List.replicate (2 * m) 1 : List Sym) ++ s
      = 1 :: 1 :: (List.replicate (2 * m) 1 ++ s) from rfl]
    show (if (1 : Sym) = 1 then sweep (tog 1 :: 1 :: acc) (List.replicate (2 * m) 1 ++ s)
      else stop (tog 1 :: 1 :: acc) (List.replicate (2 * m) 1 ++ s)) = _
    rw [if_pos rfl, ih]
    exact congrArg (sweep · s) (pairs_shift m acc)

theorem lead1_pos {u : List Sym} (h : hd0 u = 1) : 1 ≤ lead1 u := by
  cases u with
  | nil => exact absurd h (by decide)
  | cons x u =>
    simp only [hd0, List.headD] at h
    subst h
    simp [lead1]

theorem round_Z (u r : List Sym) (h : lead1 u % 2 = 1) :
    round (cfg u (0 :: r)) = some (cfg (zstep u) (0 :: 1 :: r)) := by
  rw [round_cfg]
  have hd : lead1 u = 2 * (lead1 u / 2) + 1 := by omega
  rw [hd, List.replicate_succ', List.append_assoc, sweep_ones]
  rw [← hd]
  rfl

theorem round_S (u : List Sym) (j : Nat) (h : lead1 u % 2 = 0) (hj : 1 ≤ j) :
    round (cfg u (0 :: List.replicate j 1)) =
      if j % 2 = 1 then none else
        some (cfg (Sform ((j - 2) / 2) (lead1 u / 2)
          (tog (hd0 (u.drop (lead1 u + 1))) :: u.drop (lead1 u + 2))) [0, 1]) := by
  rw [round_cfg]
  have hd : lead1 u = 2 * (lead1 u / 2) := by omega
  rw [hd, sweep_ones, ← hd]
  generalize tog (hd0 (u.drop (lead1 u + 1))) :: u.drop (lead1 u + 2) = acc
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  show sweep (pairs (lead1 u / 2) acc) (0 :: 1 :: List.replicate j' 1) = _
  show (if (1 : Sym) = 1 then sweep (tog 0 :: 1 :: pairs (lead1 u / 2) acc) (List.replicate j' 1)
    else _) = _
  rw [if_pos rfl]
  obtain ⟨k, hk | hk⟩ : ∃ k, j' = 2 * k ∨ j' = 2 * k + 1 := ⟨j' / 2, by omega⟩
  · subst hk
    rw [if_pos (show (2 * k + 1) % 2 = 1 by omega)]
    rw [show List.replicate (2 * k) (1 : Sym) = List.replicate (2 * k) 1 ++ [] by simp,
      sweep_ones]
    rfl
  · subst hk
    rw [if_neg (show ¬((2 * k + 1 + 1) % 2 = 1) by omega)]
    rw [List.replicate_succ', sweep_ones]
    rw [show (2 * k + 1 + 1 - 2) / 2 = k by omega]
    rfl

theorem sweep_shape : ∀ (acc r : List Sym),
    sweep acc r = none ∨ ∃ l n, 1 ≤ n ∧ sweep acc r = some ⟨l, 1, 0 :: 1 :: r.drop n⟩
  | acc, [] => Or.inl rfl
  | acc, [y] => by
    unfold sweep stop
    by_cases h : hd0 (tog y :: 1 :: acc) = 1
    · exact Or.inl (if_pos h)
    · exact Or.inr ⟨acc, 1, Nat.le_refl 1, if_neg h⟩
  | acc, y :: z :: r => by
    by_cases hz : z = 1
    · rcases sweep_shape (tog y :: 1 :: acc) r with h | ⟨l, n, hn, h⟩
      · exact Or.inl (by simp only [sweep, if_pos hz, h])
      · exact Or.inr ⟨l, n + 2, by omega, by simp only [sweep, if_pos hz, h]; rfl⟩
    · unfold sweep stop
      rw [if_neg hz]
      by_cases h : hd0 (tog y :: 1 :: acc) = 1
      · exact Or.inl (if_pos h)
      · exact Or.inr ⟨acc, 2, by omega, if_neg h⟩

theorem sweep_ones_shape : ∀ (i : Nat) (acc R : List Sym),
    sweep acc (List.replicate i 1 ++ R) = none ∨
      ∃ l n, 1 ≤ n ∧ sweep acc (List.replicate i 1 ++ R) = some ⟨l, 1, 0 :: 1 :: R.drop n⟩
  | 0, acc, R => sweep_shape acc R
  | 1, acc, [] => Or.inr ⟨acc, 1, Nat.le_refl 1, rfl⟩
  | 1, acc, z :: R => by
    by_cases hz : z = 1
    · rcases sweep_shape (tog 1 :: 1 :: acc) R with h | ⟨l, n, hn, h⟩
      · exact Or.inl (by
          show (if z = 1 then sweep (tog 1 :: 1 :: acc) R else stop (tog 1 :: 1 :: acc) R) = none
          rw [if_pos hz, h])
      · refine Or.inr ⟨l, n + 1, by omega, ?_⟩
        show (if z = 1 then sweep (tog 1 :: 1 :: acc) R else stop (tog 1 :: 1 :: acc) R) = _
        rw [if_pos hz, h]
        rfl
    · refine Or.inr ⟨acc, 1, Nat.le_refl 1, ?_⟩
      show (if z = 1 then sweep (tog 1 :: 1 :: acc) R else stop (tog 1 :: 1 :: acc) R) = _
      rw [if_neg hz]
      rfl
  | i + 2, acc, R => by
    have e : List.replicate (i + 2) (1 : Sym) ++ R = 1 :: 1 :: (List.replicate i 1 ++ R) := rfl
    rw [e]
    show (if (1 : Sym) = 1 then sweep (tog 1 :: 1 :: acc) (List.replicate i 1 ++ R)
      else stop (tog 1 :: 1 :: acc) (List.replicate i 1 ++ R)) = none ∨ _
    rw [if_pos rfl]
    exact sweep_ones_shape i _ R

theorem round_S_gen (u R : List Sym) (j : Nat) (h : lead1 u % 2 = 0) (hj : 1 ≤ j) :
    round (cfg u (0 :: (List.replicate j 1 ++ R))) = none ∨
      ∃ l n, 1 ≤ n ∧ round (cfg u (0 :: (List.replicate j 1 ++ R))) = some ⟨l, 1, 0 :: 1 :: R.drop n⟩ := by
  rw [round_cfg]
  have hd : lead1 u = 2 * (lead1 u / 2) := by omega
  rw [hd, sweep_ones, ← hd]
  generalize tog (hd0 (u.drop (lead1 u + 1))) :: u.drop (lead1 u + 2) = acc
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  show sweep (pairs (lead1 u / 2) acc) (0 :: 1 :: (List.replicate j' 1 ++ R)) = none ∨ _
  show (if (1 : Sym) = 1 then sweep (tog 0 :: 1 :: pairs (lead1 u / 2) acc) (List.replicate j' 1 ++ R)
    else _) = none ∨ ∃ l n, 1 ≤ n ∧ (if (1 : Sym) = 1 then
      sweep (tog 0 :: 1 :: pairs (lead1 u / 2) acc) (List.replicate j' 1 ++ R) else _) = _
  rw [if_pos rfl]
  exact sweep_ones_shape j' _ R

theorem round_shape (t : Tape 2) : round t = none ∨ ∃ l r, round t = some ⟨l, 1, 0 :: 1 :: r⟩ := by
  unfold round
  rcases sweep_shape (tog (hd0 (walk t.head t.left t.right).1) :: (walk t.head t.left t.right).1.tail)
    (walk t.head t.left t.right).2 with h | ⟨l, n, _, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨l, _, h⟩

/-! ## Rounds on a known prefix -/

theorem lead1_append : ∀ (P v : List Sym), lead1 P < P.length → lead1 (P ++ v) = lead1 P
  | [], _, h => absurd h (by simp [lead1])
  | x :: P, v, h => by
    rcases sym_cases x with rfl | rfl
    · rfl
    · rw [lead1_one, List.length_cons] at h
      rw [List.cons_append, lead1_one, lead1_one, lead1_append P v (by omega)]

theorem sweep_append : ∀ (acc r v : List Sym),
    sweep (acc ++ v) r = (sweep acc r).map (fun t => ⟨t.left ++ v, t.head, t.right⟩)
  | acc, [], v => by
    simp only [sweep, stop, hd0, List.headD, List.tail]
    simp
  | acc, [y], v => by
    simp only [sweep, stop, hd0, List.headD, List.tail]
    split <;> simp
  | acc, y :: z :: r, v => by
    by_cases hz : z = 1
    · simp only [sweep, if_pos hz]
      rw [← sweep_append (tog y :: 1 :: acc) r v]
      rfl
    · simp only [sweep, if_neg hz, stop, hd0, List.headD, List.tail]
      split <;> simp

/-- The left half-tape of `t` with `v` beyond it. -/
def appL (v : List Sym) (t : Tape 2) : Tape 2 := ⟨t.left ++ v, t.head, t.right⟩

theorem round_append (P v r : List Sym) (h : lead1 P + 2 ≤ P.length) :
    round (cfg (P ++ v) r) = (round (cfg P r)).map (appL v) := by
  rw [round_cfg, round_cfg, lead1_append P v (by omega)]
  rw [List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
  have hne : P.drop (lead1 P + 1) ≠ [] := by
    intro he
    have := congrArg List.length he
    simp only [List.length_drop, List.length_nil] at this
    omega
  have hhd : hd0 (P.drop (lead1 P + 1) ++ v) = hd0 (P.drop (lead1 P + 1)) := by
    cases hP : P.drop (lead1 P + 1) with
    | nil => exact absurd hP hne
    | cons _ _ => rfl
  rw [hhd, show tog (hd0 (P.drop (lead1 P + 1))) :: (P.drop (lead1 P + 2) ++ v)
    = (tog (hd0 (P.drop (lead1 P + 1))) :: P.drop (lead1 P + 2)) ++ v from rfl, sweep_append]
  rfl

theorem zstep_append (P v : List Sym) (h : lead1 P + 2 ≤ P.length) :
    zstep (P ++ v) = zstep P ++ v := by
  unfold zstep
  rw [lead1_append P v (by omega)]
  rw [List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
  have hne : P.drop (lead1 P + 1) ≠ [] := by
    intro he
    have := congrArg List.length he
    simp only [List.length_drop, List.length_nil] at this
    omega
  have hhd : hd0 (P.drop (lead1 P + 1) ++ v) = hd0 (P.drop (lead1 P + 1)) := by
    cases hP : P.drop (lead1 P + 1) with
    | nil => exact absurd hP hne
    | cons _ _ => rfl
  rw [hhd, show tog (hd0 (P.drop (lead1 P + 1))) :: (P.drop (lead1 P + 2) ++ v)
    = (tog (hd0 (P.drop (lead1 P + 1))) :: P.drop (lead1 P + 2)) ++ v from rfl, pairs_append]
  rfl

theorem cfg_append_cons (h : Sym) (l v r : List Sym) : cfg ((h :: l) ++ v) r = appL v ⟨l, h, r⟩ :=
  rfl

/-- Simulate rounds on the known prefix `P` of `u` (all of `u` when `closed`), with `g` a test
    of configurations already known to halt. When `u` goes on past `P` and a round would read
    past it, split on the next cell. -/
def psim (g : List Sym → List Sym → Bool) : Nat → Bool → List Sym → List Sym → Bool
  | 0, _, _, _ => false
  | fuel + 1, closed, P, r =>
    if g P r then true
    else if closed || decide (lead1 P + 2 ≤ P.length) then
      match round (cfg P r) with
      | none => true
      | some t => psim g fuel closed (t.head :: t.left) t.right
    else psim g fuel true P r && psim g fuel false (P ++ [0]) r && psim g fuel false (P ++ [1]) r

/-- What `psim` establishes. -/
def PS (closed : Bool) (P r : List Sym) : Prop :=
  if closed then HaltsFrom machine 1 (cfg P r) else ∀ v, HaltsFrom machine 1 (cfg (P ++ v) r)

theorem psim_sound (g : List Sym → List Sym → Bool)
    (hg : ∀ P r, g P r = true → ∀ v, HaltsFrom machine 1 (cfg (P ++ v) r)) :
    ∀ fuel closed P r, psim g fuel closed P r = true → PS closed P r := by
  intro fuel
  induction fuel with
  | zero => intro closed P r h; exact absurd h (by simp [psim])
  | succ fuel ih =>
    intro closed P r h
    unfold psim at h
    by_cases hgP : g P r = true
    · unfold PS
      split
      · simpa using hg P r hgP []
      · exact hg P r hgP
    rw [if_neg hgP] at h
    by_cases hc : (closed || decide (lead1 P + 2 ≤ P.length)) = true
    · rw [if_pos hc] at h
      cases hclosed : closed with
      | true =>
        subst hclosed
        show HaltsFrom machine 1 (cfg P r)
        apply round_sound
        cases hr : round (cfg P r) with
        | none => trivial
        | some t =>
          rw [hr] at h
          have := ih true (t.head :: t.left) t.right h
          exact this
      | false =>
        subst hclosed
        have hw : lead1 P + 2 ≤ P.length := by simpa using hc
        intro v
        apply round_sound
        rw [round_append P v r hw]
        cases hr : round (cfg P r) with
        | none => trivial
        | some t =>
          rw [hr] at h
          have := ih false (t.head :: t.left) t.right h v
          exact this
    · rw [if_neg hc] at h
      have hclosed : closed = false := by
        cases closed
        · rfl
        · simp at hc
      subst hclosed
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      intro v
      cases v with
      | nil => rw [List.append_nil]; exact ih true P r h1
      | cons x v =>
        rcases sym_cases x with rfl | rfl
        · have := ih false (P ++ [0]) r h2 v
          simpa using this
        · have := ih false (P ++ [1]) r h3 v
          simpa using this

/-! ## Phases end -/

/-- Iterate Z-rounds on the known prefix `P` until the count of leading 1s is even. -/
def zsim : Nat → Bool → List Sym → Bool
  | 0, _, _ => false
  | fuel + 1, closed, P =>
    if decide (lead1 P % 2 = 0) && (closed || decide (lead1 P < P.length)) then true
    else if closed || decide (lead1 P + 2 ≤ P.length) then zsim fuel closed (zstep P) else false

theorem zsim_sound (Q : List Sym → Prop) (hE : ∀ u, lead1 u % 2 = 0 → Q u)
    (hO : ∀ u, lead1 u % 2 = 1 → Q (zstep u) → Q u) :
    ∀ fuel closed P, zsim fuel closed P = true →
      (if closed then Q P else ∀ v, Q (P ++ v)) := by
  intro fuel
  induction fuel with
  | zero => intro closed P h; exact absurd h (by simp [zsim])
  | succ fuel ih =>
    intro closed P h
    unfold zsim at h
    by_cases h1 : (decide (lead1 P % 2 = 0) && (closed || decide (lead1 P < P.length))) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h1
      obtain ⟨he, hc⟩ := h1
      cases closed with
      | true => exact hE P he
      | false =>
        have hl : lead1 P < P.length := by simpa using hc
        intro v
        exact hE _ (by rw [lead1_append P v hl]; exact he)
    · rw [if_neg h1] at h
      by_cases h2 : (closed || decide (lead1 P + 2 ≤ P.length)) = true
      · rw [if_pos h2] at h
        have hodd : lead1 P < P.length ∨ closed = true → lead1 P % 2 = 1 := by
          intro hl
          rcases Nat.mod_two_eq_zero_or_one (lead1 P) with he | ho
          · exfalso
            apply h1
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
            refine ⟨he, ?_⟩
            rcases hl with hl | hl
            · exact Or.inr (by simpa using hl)
            · exact Or.inl hl
          · exact ho
        cases closed with
        | true => exact hO P (hodd (Or.inr rfl)) (ih true _ h)
        | false =>
          have hw : lead1 P + 2 ≤ P.length := by simpa using h2
          intro v
          refine hO _ (by rw [lead1_append P v (by omega)]; exact hodd (Or.inl (by omega))) ?_
          rw [zstep_append P v hw]
          exact ih false _ h v
      · rw [if_neg h2] at h
        exact absurd h (by simp)

theorem zstep_short (u : List Sym) (h : u.length ≤ lead1 u + 1) :
    zstep u = 1 :: pairs (lead1 u / 2) [1] := by
  unfold zstep
  rw [List.drop_eq_nil_of_le h, List.drop_eq_nil_of_le (by omega)]
  rfl

theorem length_zstep (u : List Sym) (h : lead1 u + 2 ≤ u.length) (ho : lead1 u % 2 = 1) :
    (zstep u).length + 1 = u.length := by
  unfold zstep
  simp only [List.length_cons, length_pairs, List.length_drop]
  omega

theorem zsim_checks : zsim 20 false (1 :: pairs 5 []) = true ∧
    ∀ m, m < 5 → zsim 20 true (1 :: pairs m [1]) = true := by
  decide +kernel

/-- Z-rounds reach an even number of leading 1s. -/
theorem phase_ind (Q : List Sym → Prop) (hE : ∀ u, lead1 u % 2 = 0 → Q u)
    (hO : ∀ u, lead1 u % 2 = 1 → Q (zstep u) → Q u) : ∀ u, Q u := by
  have lv : ∀ m, Q (1 :: pairs m [1]) := by
    intro m
    by_cases hm : m < 5
    · have := zsim_sound Q hE hO 20 true _ (zsim_checks.2 m hm)
      simpa using this
    · obtain ⟨k, rfl⟩ : ∃ k, m = 5 + k := ⟨m - 5, by omega⟩
      have := zsim_sound Q hE hO 20 false _ zsim_checks.1 (pairs k [1])
      rw [pairs_add, show pairs 5 (pairs k [1]) = pairs 5 [] ++ pairs k [1] by
        rw [← pairs_append]; rfl]
      exact this
  suffices ∀ n u, u.length ≤ n → Q u from fun u => this _ u (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro u hu
    have : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact hE [] rfl
  | succ n ih =>
    intro u hu
    by_cases he : lead1 u % 2 = 0
    · exact hE u he
    · have ho : lead1 u % 2 = 1 := by omega
      refine hO u ho ?_
      by_cases hw : lead1 u + 2 ≤ u.length
      · exact ih _ (by have := length_zstep u hw ho; omega)
      · rw [zstep_short u (by omega)]
        exact lv _

/-! ## Phase II: `R` empty -/

/-- Every round start with right half `0 1^j`, `j ≥ thr`, halts. -/
def Good (thr : Nat) : Prop :=
  ∀ (l : List Sym) (j : Nat), thr ≤ j → HaltsFrom machine 1 ⟨l, 1, 0 :: List.replicate j 1⟩

/-- `r = 0 1^j` with `j ≥ thr`. -/
def blockGE (thr : Nat) (r : List Sym) : Bool :=
  !r.isEmpty && decide (hd0 r = 0) && r.tail.all (fun x => decide (x = 1)) &&
    decide (thr ≤ r.tail.length)

/-- The test `psim` uses on the ladder. -/
def gd (thr : Nat) (P r : List Sym) : Bool := decide (hd0 P = 1) && blockGE thr r

theorem blockGE_spec {thr : Nat} {r : List Sym} (h : blockGE thr r = true) :
    ∃ j, thr ≤ j ∧ r = 0 :: List.replicate j 1 := by
  cases r with
  | nil => simp [blockGE] at h
  | cons x s =>
    simp only [blockGE, List.isEmpty_cons, Bool.not_false, Bool.true_and, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.tail_cons] at h
    obtain ⟨⟨hx, hs⟩, hl⟩ := h
    refine ⟨s.length, hl, ?_⟩
    simp only [hd0, List.headD] at hx
    subst hx
    congr 1
    exact List.eq_replicate_iff.2 ⟨rfl, fun b hb => hs b hb⟩

theorem gd_sound {thr : Nat} (hG : Good thr) :
    ∀ P r, gd thr P r = true → ∀ v, HaltsFrom machine 1 (cfg (P ++ v) r) := by
  intro P r h v
  simp only [gd, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hP, hb⟩ := h
  obtain ⟨j, hj, rfl⟩ := blockGE_spec hb
  cases P with
  | nil => exact absurd hP (by decide)
  | cons x P =>
    simp only [hd0, List.headD] at hP
    subst hP
    exact hG _ j hj

/-- A round start with right half `0 1^j` halts, given that every `Sform a …` with
    `2a+2 ≥ j` does. -/
theorem phase2_end : ∀ (u : List Sym) (j : Nat), 1 ≤ j → hd0 u = 1 →
    (∀ a b v, j ≤ 2 * a + 2 → 1 ≤ b → HaltsFrom machine 1 (cfg (Sform a b v) [0, 1])) →
    HaltsFrom machine 1 (cfg u (0 :: List.replicate j 1)) := by
  refine phase_ind _ ?_ ?_
  · intro u he j hj hh hyp
    have hpos := lead1_pos hh
    apply round_sound
    rw [round_S u j he hj]
    by_cases hjo : j % 2 = 1
    · rw [if_pos hjo]; trivial
    · rw [if_neg hjo]
      exact hyp _ _ _ (by omega) (by omega)
  · intro u ho hz j hj hh hyp
    apply round_sound
    rw [round_Z u _ ho]
    exact hz (j + 1) (by omega) rfl (fun a b v h1 h2 => hyp a b v (by omega) h2)

theorem ladder_checks : ∀ a, a < 8 →
    psim (gd (2 * a + 3)) 200 false (Sform a 1 []) [0, 1] = true ∧
    psim (gd (2 * a + 3)) 200 false (Sform a 2 []) [0, 1] = true := by
  decide +kernel

theorem top_check : psim (fun _ _ => false) 200 false (1 :: pairs 8 []) [0, 1] = true := by
  decide +kernel

theorem sform_split (a b k : Nat) (v : List Sym) :
    Sform a (b + k) v = Sform a b [] ++ pairs k v := by
  unfold Sform
  rw [pairs_add, show pairs b (pairs k v) = pairs b [] ++ pairs k v by rw [← pairs_append]; rfl]
  rw [show (1 :: 1 :: (pairs b [] ++ pairs k v) : List Sym) = (1 :: 1 :: pairs b []) ++ pairs k v
    from rfl, pairs_append]
  rfl

theorem sform_top (k b : Nat) (v : List Sym) :
    Sform (8 + k) b v = (1 :: pairs 8 []) ++ pairs k (1 :: 1 :: pairs b v) := by
  unfold Sform
  rw [pairs_add, show pairs 8 (pairs k (1 :: 1 :: pairs b v))
    = pairs 8 [] ++ pairs k (1 :: 1 :: pairs b v) by rw [← pairs_append]; rfl]
  rfl

theorem sform_halts : ∀ a b v, 1 ≤ b → HaltsFrom machine 1 (cfg (Sform a b v) [0, 1]) := by
  suffices ∀ n a, 8 ≤ a + n → ∀ b v, 1 ≤ b → HaltsFrom machine 1 (cfg (Sform a b v) [0, 1]) from
    fun a => this 8 a (by omega)
  intro n
  induction n with
  | zero =>
    intro a ha b v _
    have := psim_sound _ (fun _ _ h => absurd h (by simp)) 200 false _ _ top_check
    obtain ⟨k, rfl⟩ : ∃ k, a = 8 + k := ⟨a - 8, by omega⟩
    rw [sform_top k b v]
    exact this _
  | succ n ih =>
    intro a ha b v hb
    by_cases ha8 : 8 ≤ a
    · exact ih a (by omega) b v hb
    have hG : Good (2 * a + 3) := by
      intro l j hj
      exact phase2_end (1 :: l) j (by omega) rfl
        (fun a' b' v' h1 h2 => ih a' (by omega) b' v' h2)
    have hc := ladder_checks a (by omega)
    by_cases hb1 : b = 1
    · subst hb1
      have := psim_sound _ (gd_sound hG) 200 false _ _ hc.1 v
      rw [show Sform a 1 v = Sform a 1 [] ++ v by
        have := sform_split a 1 0 v; simpa [pairs] using this]
      exact this
    · obtain ⟨k, rfl⟩ : ∃ k, b = 2 + k := ⟨b - 2, by omega⟩
      have := psim_sound _ (gd_sound hG) 200 false _ _ hc.2 (pairs k v)
      rw [sform_split]
      exact this

/-- Every round start with `R` empty halts. -/
theorem phase2 (u : List Sym) (j : Nat) (hj : 1 ≤ j) (hh : hd0 u = 1) :
    HaltsFrom machine 1 (cfg u (0 :: List.replicate j 1)) :=
  phase2_end u j hj hh (fun a b v _ hb => sform_halts a b v hb)

/-! ## Phase I and the whole machine -/

theorem phase1 : ∀ (n : Nat) (R : List Sym), R.length ≤ n → ∀ u j, 1 ≤ j → hd0 u = 1 →
    HaltsFrom machine 1 (cfg u (0 :: (List.replicate j 1 ++ R))) := by
  intro n
  induction n with
  | zero =>
    intro R hR u j hj hh
    have : R = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simpa using phase2 u j hj hh
  | succ n ih =>
    intro R hR
    by_cases hR0 : R = []
    · subst hR0
      intro u j hj hh
      simpa using phase2 u j hj hh
    refine phase_ind _ ?_ ?_
    · intro u he j hj hh
      apply round_sound
      rcases round_S_gen u R j he hj with h | ⟨l, k, hk, h⟩
      · rw [h]; trivial
      · rw [h]
        have hlen : (R.drop k).length ≤ n := by
          have : R.length ≠ 0 := fun h0 => hR0 (List.eq_nil_of_length_eq_zero h0)
          simp only [List.length_drop]
          omega
        exact ih (R.drop k) hlen (1 :: l) 1 (Nat.le_refl 1) rfl
    · intro u ho hz j hj hh
      apply round_sound
      rw [round_Z u _ ho]
      exact hz (j + 1) (by omega) rfl

/-- `B` halts from every configuration. -/
theorem halts_B (t : Tape 2) : HaltsFrom machine 1 t := by
  apply round_sound
  rcases round_shape t with h | ⟨l, r, h⟩
  · rw [h]; trivial
  · rw [h]
    exact phase1 _ r (Nat.le_refl _) (1 :: l) 1 (Nat.le_refl 1) rfl

theorem halts_A (t : Tape 2) : HaltsFrom machine 0 t := by
  obtain ⟨l, s, r⟩ := t
  rcases sym_cases s with rfl | rfl
  · exact hs (step_A0 _ _) (halts_B _)
  · exact halts_A1 _ _

theorem halts_D : ∀ (n : Nat) (l : List Sym) (s : Sym) (r : List Sym), r.length ≤ n →
    HaltsFrom machine 3 ⟨l, s, r⟩ := by
  intro n
  induction n with
  | zero =>
    intro l s r hr
    have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rcases sym_cases s with rfl | rfl
    · exact hs (step_D0 _ _) (halts_A _)
    · exact hs (step_D1 _ _) (hs (step_C _ _ _) (hs (step_D0 _ _) (halts_A _)))
  | succ n ih =>
    intro l s r hr
    rcases sym_cases s with rfl | rfl
    · exact hs (step_D0 _ _) (halts_A _)
    · refine hs (step_D1 _ _) (hs (step_C _ _ _) (ih _ _ _ ?_))
      cases r with
      | nil => simp
      | cons x r => simp at hr ⊢; omega

theorem halts_C (t : Tape 2) : HaltsFrom machine 2 t := by
  obtain ⟨l, s, r⟩ := t
  exact hs (step_C _ _ _) (halts_D _ _ _ _ (Nat.le_refl _))

/-- The machine halts from every state and every finite tape. -/
theorem halts_all (q : Fin 4) (t : Tape 2) : HaltsFrom machine q t := by
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by revert q; decide
  rcases this with rfl | rfl | rfl | rfl
  · exact halts_A t
  · exact halts_B t
  · exact halts_C t
  · obtain ⟨l, s, r⟩ := t
    exact halts_D _ _ _ _ (Nat.le_refl _)

/-- The decider: every configuration halts. -/
def decider : Fin 4 → Tape 2 → Bool := fun _ _ => true

/-- `0LB---_1LC1LB_1RD0RD_1LA1RC` halts from a configuration exactly when `decider` says so. -/
theorem decided_table : MachineDecidedBy machine decider :=
  fun q t => ⟨fun _ => halts_all q t, fun _ => rfl⟩

/-- `machine` is the table of code 837,212,071, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 837212071 := by decide +kernel

/-- The same theorem for the machine of the hole's code. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 837212071) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Halters.H4
