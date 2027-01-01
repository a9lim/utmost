import Decidability.M4N2.Zigzags.T22T23

/-!
# `1LB---_1LC0RC_0RD0LA_0RC1RB`: a zigzag that eats garbage, by hand

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 4,119,629,530), T23 of the
zigzags (`decidability/targets/4x2-zigzags.md`, sections 1 to 8). `A`: 0 → 1LB, 1 halts.
`B`: 0 → 1LC, 1 → 0RC. `C`: 0 → 0RD, 1 → 0LA. `D`: 0 → 0RC, 1 → 1RB.

**Shared with T22.** `Zigzags/T22T23.lean` holds what the two proofs have in common, with
this file's table as `machine true`: the stopping set, the single steps but `D0`, the views,
the left sweep and its tokens, the list algebra, and the last layer (`main`, `reaches_all`,
`nonhalt`), which takes this file's `phase`, `right_any` and `N_step`. What is here is the right
sweep and the phase.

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
open T22T23

/-- Standard-format TM (4, 2): `1LB---_1LC0RC_0RD0LA_0RC1RB` -/
abbrev machine : Utmost.TM 4 2 := T22T23.machine true
abbrev N := T22T23.N true
abbrev G := T22T23.G true
abbrev Al := T22T23.Al true
abbrev Bl := T22T23.Bl true
abbrev Cl := T22T23.Cl true
abbrev Br := T22T23.Br true
abbrev Cr := T22T23.Cr true
abbrev Dr := T22T23.Dr true
abbrev AV := T22T23.AV true

theorem step_D0 (l r : List Sym) :
    step machine (.running 3 ⟨l, 0, r⟩) = .running 2 ⟨0 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem dr0 (l w : List Sym) (h : Cr (0 :: l) w) : Dr l (0 :: w) := Rank.Reaches.back (step_D0 l w) h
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

@[simp] theorem tokR_append : ∀ (a b : List Bool), tokR (a ++ b) = tokR a ++ tokR b
  | [], _ => rfl
  | false :: a, b => by simp [tokR, tokR_append a b]
  | true :: a, b => by simp [tokR, tokR_append a b]

theorem chi_append : ∀ (a b : List Bool) (P : List Sym), chi (a ++ b) P = chi b (chi a P)
  | [], _, _ => rfl
  | false :: a, b, P => chi_append a b (0 :: 0 :: P)
  | true :: a, b, P => chi_append a b (0 :: 1 :: 0 :: P)

theorem chi_out : ∀ (ss : List Bool) (P : List Sym), chi ss P = chi ss [] ++ P
  | [], _ => rfl
  | false :: ss, P => by
    show chi ss (0 :: 0 :: P) = chi ss [0, 0] ++ P
    rw [chi_out ss (0 :: 0 :: P), chi_out ss [0, 0]]; simp
  | true :: ss, P => by
    show chi ss (0 :: 1 :: 0 :: P) = chi ss [0, 1, 0] ++ P
    rw [chi_out ss (0 :: 1 :: 0 :: P), chi_out ss [0, 1, 0]]; simp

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

theorem free_chi : ∀ (ss : List Bool) (P : List Sym), free (chi ss P) = free P
  | [], _ => rfl
  | false :: ss, P => by show free (chi ss (0 :: 0 :: P)) = free P; rw [free_chi ss]; simp
  | true :: ss, P => by show free (chi ss (0 :: 1 :: 0 :: P)) = free P; rw [free_chi ss]; simp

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
    · have := phalt (e := true) (true :: false :: ts) L (0 :: 1 :: R.tail)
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

theorem a_any (P R : List Sym) : Al P (0 :: R) := T22T23.a_any (e := true) phase P R

theorem cl_any (P R : List Sym) (h : Dr (0 :: P.tail) R) : Cl P R :=
  T22T23.cl_any (e := true) phase P R h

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

theorem reaches_all : ∀ c : Config 4 2, Rank.Reaches machine (stopAt N) c :=
  T22T23.reaches_all (e := true) right_any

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

theorem nonhalt (q : Fin 4) (t : Tape 2) (h : N q t = true) : ¬ HaltsFrom machine q t :=
  T22T23.nonhalt (e := true) N_step q t h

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
