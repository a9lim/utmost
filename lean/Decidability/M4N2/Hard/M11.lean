import Utmost.Exempt

/-!
# `0LB0LA_1RC1LB_1RD0LA_1RB---` is decided

Machine #11 of `decidability/targets/4x2-open.md`, an integer multiplier.
`A`: 0 → 0LB, 1 → 0LA. `B`: 0 → 1RC, 1 → 1LB. `C`: 0 → 1RD, 1 → 0LA.
`D`: 0 → 1RB, 1 halts.

**What it does.** `B`, `C`, `D` in turn fill blanks with ones, moving right
(a *fill*). What happens at the first 1 the fill meets depends on the state:

- `D` halts.
- `C` erases it, `A` erases the whole fill behind it, and `B` starts a new
  fill two cells further left. The new fill is three cells longer when it
  gets back, so it is in `C` again at the next cell.
- `B` turns, runs left over the fill and starts a new one from the cell
  beyond it. Now the old fill is a block of ones in the way of a fill in `C`,
  and the case above takes one cell of it at a time: `k` ones become a fill of
  `3k + 1` (`block`). This is the multiplication.

With nothing but ones to the left of the head, so that a fill has blanks to
start from, each of the three cases leaves the fill at the next cell of the
right half-tape, so the machine halts or runs through the right half-tape and
fills blanks for ever (`settles_fill`, by induction on the right half-tape).

**The certificate** is the three-part one of `Utmost/Exempt.lean`:

- `machineClosed`: `B`, `C` or `D` on a blank with blanks to its right;
- `machineExempt`: every configuration whose left half-tape is a block of
  ones, with `exempt_settles`, the argument above;
- `machineRank`, a rank that falls at every step between configurations
  outside both. It has to deal with a left half-tape that is not a block of
  ones, which a fill eats two cells at a time.

No rank was found for this machine without an exempt set
(`decidability/targets/4x2-structure.md`, 23.7 and 24). The definitions from
`machine` to `machine_decided_of_exempt` are the output of

```bash
cargo run --release -- rank '0LB0LA_1RC1LB_1RD0LA_1RB---' --exempt 'ABCD:1*[.].*' --lean machine
```

unchanged. `decided` is the result.
-/

namespace Decidability.M4N2.Hard.M11

/-- Standard-format TM (4, 2): `0LB0LA_1RC1LB_1RD0LA_1RB---` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .halt
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 3 2
    [0, 1, 2, 1, 2, 2]
    [0, 1, 1, 1]
    0x111011101110

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `ABCD:1*[.].*`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 2 0xffffffff

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 3 2 1 1 0x1 0x1 0x3f 0xf 0x2eef00000000,
  .ofPacked 4 2 3 2 2 1 0x1 0x1 0xdf9999 0xbb51 0xe0e5e0e5e0e5e100000000000000000000000000000000,
  .ofPacked 4 2 3 2 1 2 0x1 0x1 0x555 0x55 0x85818060000000000000000,
  .ofPacked 4 2 3 2 2 1 0x1 0x1 0xb99999 0x1d91 0x3000305030540000000000000000000000000000000000]

theorem machineRank_check :
    Utmost.Rank.check (machineClosed.exempt machineExempt) machineRank machine = true := by decide +kernel

/-- Halting of `machine` from every state and finite tape is decided, by running it until it
    halts or enters the closed set, given that every configuration of `machineExempt` does one
    of the two. -/
theorem machine_decided_of_exempt
    (hE : ∀ q t, (machineClosed.mark machineExempt).inN q t = true →
      Utmost.Rank.Reaches machine (Utmost.Rank.settled machineClosed) (.running q t)) :
    Utmost.MachineDecidedBy machine
      (Utmost.Rank.decideOfReaches machineClosed machine
        (Utmost.Rank.reaches_of_check_exempt machineClosed_check machineRank_check hE)) :=
  Utmost.machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check hE

open Utmost

/-! ## States, symbols and the classes of the certificate -/

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- The blank. -/
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1

theorem symbol_cases (x : Fin 2) : x = O ∨ x = I := by revert x; decide

theorem state_cases (q : Fin 4) : q = sA ∨ q = sB ∨ q = sC ∨ q = sD := by revert q; decide

/-- The run from `c` halts or enters the closed set. -/
abbrev Settles (c : Config 4 2) : Prop := Rank.Reaches machine (Rank.settled machineClosed) c

theorem settles_of_reaches {c c' : Config 4 2} (h : Reaches machine c c') (h' : Settles c') :
    Settles c :=
  Rank.reaches_of_reaches h h'

theorem settles_of_halts {c : Config 4 2} (h : Halts machine c) : Settles c :=
  Rank.reaches_settled_of_halts machineClosed machine c h

/-- The left automaton has three states: `0` for a blank half-tape, `1` for a
    block of ones next to the head with blanks beyond, `2` for any other. -/
theorem classL_spec (l : List (Fin 2)) :
    machineClosed.classL l < 3 ∧ (machineClosed.classL l = 0 → SameCells l []) ∧
      (machineClosed.classL l ≤ 1 → ∃ k, SameCells l (List.replicate k I)) := by
  induction l with
  | nil => exact ⟨by decide, fun _ => SameCells.refl _, fun _ => ⟨0, SameCells.refl _⟩⟩
  | cons x xs ih =>
    obtain ⟨hlt, h0, h1⟩ := ih
    have hc : machineClosed.classL xs = 0 ∨ machineClosed.classL xs = 1 ∨
        machineClosed.classL xs = 2 := by omega
    show machineClosed.dL (machineClosed.classL xs) x.val < 3 ∧
      (machineClosed.dL (machineClosed.classL xs) x.val = 0 → _) ∧
      (machineClosed.dL (machineClosed.classL xs) x.val ≤ 1 → _)
    rcases hc with hc | hc | hc <;> rcases symbol_cases x with rfl | rfl <;> rw [hc]
    · exact ⟨by decide, fun _ => (h0 hc).blank_cons, fun _ => ⟨0, (h0 hc).blank_cons⟩⟩
    · exact ⟨by decide, fun h => absurd h (by decide), fun _ => ⟨1, (h0 hc).cons I⟩⟩
    · exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · refine ⟨by decide, fun h => absurd h (by decide), fun _ => ?_⟩
      obtain ⟨k, hk⟩ := h1 (by omega)
      exact ⟨k + 1, hk.cons I⟩
    · exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-- A filling state: `B`, `C` or `D`. -/
abbrev Fill (q : Fin 4) : Prop := q = sB ∨ q = sC ∨ q = sD

/-- The closed set holds every filling state on a blank with blanks to its
    right. -/
theorem closed_fill : ∀ (a : Fin 3) (q : Fin 4), q = sB ∨ q = sC ∨ q = sD →
    machineClosed.nonhalt a.val q.val 0 0 = true := by
  decide

/-- The classes `machineExempt` marks: the left half-tape is a block of
    ones. -/
theorem machineExempt_spec : ∀ (a : Fin 3) (q : Fin 4) (s : Fin 2) (b : Fin 2),
    machineExempt a.val q.val s.val b.val = true → a.val ≤ 1 := by
  decide

/-! ## Fills -/

/-- State `q` on the first cell of `R`, with `k` ones and then blanks to its
    left. For a filling state this is a fill of `k` cells that has got to
    `R`. -/
def G (q : Fin 4) (k : Nat) (R : List (Fin 2)) : Config 4 2 :=
  .running q (Tape.atR (List.replicate k I) R)

/-- The filling state after `q`. -/
def nxt (q : Fin 4) : Fin 4 := if q = sB then sC else if q = sC then sD else if q = sD then sB else q

/-- The filling state `i` cells after `q`. -/
def rot : Nat → Fin 4 → Fin 4
  | 0, q => q
  | i + 1, q => rot i (nxt q)

theorem fill_nxt : ∀ q : Fin 4, Fill q → Fill (nxt q) := by decide

theorem nxt3 : ∀ q : Fin 4, nxt (nxt (nxt q)) = q := by decide

theorem fill_rot : ∀ (i : Nat) (q : Fin 4), Fill q → Fill (rot i q)
  | 0, _, h => h
  | i + 1, q, h => fill_rot i (nxt q) (fill_nxt q h)

/-- The states come round every three cells. -/
theorem rot_three : ∀ (j : Nat) (q : Fin 4), rot (3 * j) q = q
  | 0, _ => rfl
  | j + 1, q => by
    show rot (3 * j) (nxt (nxt (nxt q))) = q
    rw [nxt3, rot_three j q]

/-- A filling state on a blank writes a one and moves on in the next. -/
theorem fill_step (q : Fin 4) (hq : Fill q) (k : Nat) (R : List (Fin 2)) :
    Reaches machine (G q k (O :: R)) (G (nxt q) (k + 1) R) := by
  rcases hq with rfl | rfl | rfl
  · exact Reaches.atR_right machine (q := sB) (a := O) (w := I) (q' := sC) rfl _ R
  · exact Reaches.atR_right machine (q := sC) (a := O) (w := I) (q' := sD) rfl _ R
  · exact Reaches.atR_right machine (q := sD) (a := O) (w := I) (q' := sB) rfl _ R

/-- A fill crosses a stretch of blanks. -/
theorem fill_run : ∀ (i : Nat) (q : Fin 4), Fill q → ∀ (k : Nat) (R : List (Fin 2)),
    Reaches machine (G q k (List.replicate i O ++ R)) (G (rot i q) (k + i) R)
  | 0, q, _, k, R => Reaches.refl machine _
  | i + 1, q, hq, k, R => by
    have h := fill_run i (nxt q) (fill_nxt q hq) (k + 1) R
    rw [show k + 1 + i = k + (i + 1) by omega] at h
    exact (fill_step q hq k (List.replicate i O ++ R)).trans h

/-- `A` or `B` on the blank at the left end of the tape, seen from either
    side. -/
theorem atL_nil (R : List (Fin 2)) : Tape.atL ([] : List (Fin 2)) R = Tape.atR [] (O :: R) := rfl

/-- A new fill: `B` on the blank left of the tape writes a one. -/
theorem start_fill (R : List (Fin 2)) :
    Reaches machine (.running sB (Tape.atL [] R)) (G sC 1 R) :=
  Reaches.atR_right machine (q := sB) (a := O) (w := I) (q' := sC) rfl [] R

theorem loopsA : machine.loops .L sA I = true := rfl
theorem loopsB : machine.loops .L sB I = true := rfl

/-- `A` erases a block of ones on its way left. -/
theorem sweepA (k : Nat) (R : List (Fin 2)) :
    Reaches machine (.running sA (Tape.atL (List.replicate k I) R))
      (.running sA (Tape.atL [] (List.replicate k O ++ R))) := by
  have h := Reaches.sweepL machine sA (List.replicate k I) (all_replicate_of loopsA k) [] R
  rw [List.append_nil, List.reverse_replicate, List.map_replicate] at h
  exact h

/-- `B` passes a block of ones on its way left. -/
theorem sweepB (k : Nat) (R : List (Fin 2)) :
    Reaches machine (.running sB (Tape.atL (List.replicate k I) R))
      (.running sB (Tape.atL [] (List.replicate k I ++ R))) := by
  have h := Reaches.sweepL machine sB (List.replicate k I) (all_replicate_of loopsB k) [] R
  rw [List.append_nil, List.reverse_replicate, List.map_replicate] at h
  exact h

/-- `A` on the first cell of a block of ones with blanks beyond: it erases the
    block, and `B` starts a fill two cells beyond it. -/
theorem eraseA (k : Nat) (R : List (Fin 2)) :
    Reaches machine (.running sA (Tape.atL (List.replicate k I) R))
      (G sC 1 (List.replicate (k + 1) O ++ R)) := by
  have s1 := sweepA k R
  have s2 : Reaches machine (.running sA (Tape.atL [] (List.replicate k O ++ R)))
      (.running sB (Tape.atL [] (O :: (List.replicate k O ++ R)))) :=
    Reaches.atR_left machine (q := sA) (a := O) (w := O) (q' := sB) rfl [] _
  exact (s1.trans s2).trans (start_fill _)

/-- A fill in `C` meets a one: the fill is erased and a new one, three cells
    longer, gets to the next cell. -/
theorem eventC (k : Nat) (R : List (Fin 2)) :
    Reaches machine (G sC k (I :: R)) (G (rot (k + 2) sC) (k + 3) R) := by
  have s1 : Reaches machine (G sC k (I :: R))
      (.running sA (Tape.atL (List.replicate k I) (O :: R))) :=
    Reaches.atR_left machine (q := sC) (a := I) (w := O) (q' := sA) rfl _ R
  have s2 := eraseA k (O :: R)
  rw [replicate_append_cons] at s2
  have s3 := fill_run (k + 2) sC (Or.inr (Or.inl rfl)) 1 R
  rw [show 1 + (k + 2) = k + 3 by omega] at s3
  exact (s1.trans s2).trans s3

/-- The multiplication: a fill of `3i + 1` cells in `C` meets a block of `n`
    ones and gets through it as a fill of `3(i + n) + 1` cells in `C`. -/
theorem block : ∀ (n i : Nat) (R : List (Fin 2)),
    Reaches machine (G sC (3 * i + 1) (List.replicate n I ++ R)) (G sC (3 * (i + n) + 1) R)
  | 0, i, R => Reaches.refl machine _
  | n + 1, i, R => by
    have s1 := eventC (3 * i + 1) (List.replicate n I ++ R)
    rw [show 3 * i + 1 + 2 = 3 * (i + 1) by omega, rot_three,
      show 3 * i + 1 + 3 = 3 * (i + 1) + 1 by omega] at s1
    have s2 := block n (i + 1) R
    rw [show i + 1 + n = i + (n + 1) by omega] at s2
    exact s1.trans s2

/-- A fill in `B` meets a one: `B` runs back over the fill and starts a new
    one, which finds the old fill and the one as a block and multiplies it. -/
theorem eventB (k : Nat) (R : List (Fin 2)) :
    Reaches machine (G sB k (I :: R)) (G sC (3 * (k + 1) + 1) R) := by
  have s1 : Reaches machine (G sB k (I :: R))
      (.running sB (Tape.atL (List.replicate k I) (I :: R))) :=
    Reaches.atR_left machine (q := sB) (a := I) (w := I) (q' := sB) rfl _ R
  have s2 := sweepB k (I :: R)
  have s3 := start_fill (List.replicate k I ++ I :: R)
  rw [replicate_append_cons] at s2 s3
  have s4 := block (k + 1) 0 R
  rw [show 0 + (k + 1) = k + 1 by omega] at s4
  exact ((s1.trans s2).trans s3).trans s4

/-! ## Every exempt configuration halts or enters the closed set -/

/-- A fill with blanks beyond it on the left halts or enters the closed set,
    by induction on the right half-tape. -/
theorem settles_fill : ∀ (n : Nat) (R : List (Fin 2)), R.length ≤ n →
    ∀ (q : Fin 4) (k : Nat), Fill q → Settles (G q k R)
  | _, [], _, q, k, hq =>
    ⟨0, closed_fill ⟨machineClosed.classL (List.replicate k I), (classL_spec _).1⟩ q hq⟩
  | 0, _ :: _, h, _, _, _ => absurd h (by simp)
  | n + 1, x :: R, h, q, k, hq => by
    have hR : R.length ≤ n := by
      rw [List.length_cons] at h
      omega
    rcases symbol_cases x with rfl | rfl
    · exact settles_of_reaches (fill_step q hq k R) (settles_fill n R hR _ _ (fill_nxt q hq))
    · rcases hq with rfl | rfl | rfl
      · exact settles_of_reaches (eventB k R) (settles_fill n R hR _ _ (Or.inr (Or.inl rfl)))
      · exact settles_of_reaches (eventC k R)
          (settles_fill n R hR _ _ (fill_rot _ _ (Or.inr (Or.inl rfl))))
      · exact settles_of_halts
          ⟨1, step_atL_halt machine (q := sD) (a := I) rfl (List.replicate k I) R⟩

/-- Any state on any cell, with a block of ones and then blanks to its
    left. -/
theorem settles_ones (q : Fin 4) (k : Nat) (x : Fin 2) (R : List (Fin 2)) :
    Settles (G q k (x :: R)) := by
  rcases state_cases q with rfl | hq
  · rcases symbol_cases x with rfl | rfl
    · -- `A` on a 0: `B` runs left over the ones and starts a fill
      have s1 : Reaches machine (G sA k (O :: R))
          (.running sB (Tape.atL (List.replicate k I) (O :: R))) :=
        Reaches.atR_left machine (q := sA) (a := O) (w := O) (q' := sB) rfl _ R
      exact settles_of_reaches ((s1.trans (sweepB k (O :: R))).trans (start_fill _))
        (settles_fill _ _ (Nat.le_refl _) _ _ (Or.inr (Or.inl rfl)))
    · -- `A` on a 1: it erases everything and `B` starts a fill
      have s1 : Reaches machine (G sA k (I :: R))
          (.running sA (Tape.atL (List.replicate k I) (O :: R))) :=
        Reaches.atR_left machine (q := sA) (a := I) (w := O) (q' := sA) rfl _ R
      exact settles_of_reaches (s1.trans (eraseA k (O :: R)))
        (settles_fill _ _ (Nat.le_refl _) _ _ (Or.inr (Or.inl rfl)))
  · exact settles_fill _ _ (Nat.le_refl _) q k hq

/-- Every configuration in a class of `machineExempt` halts or enters the
    closed set. -/
theorem exempt_settles (q : Fin 4) (t : Tape 2)
    (h : (machineClosed.mark machineExempt).inN q t = true) : Settles (.running q t) := by
  rw [Mitm.mark_inN] at h
  obtain ⟨hlt, _, h1⟩ := classL_spec t.left
  have hr : machineClosed.classR t.right < 2 := by
    have hwf := Mitm.wellFormed_of_check machineClosed_check
    obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    exact machineClosed.classR_lt hR hdR t.right
  obtain ⟨k, hk⟩ := h1 (machineExempt_spec ⟨machineClosed.classL t.left, hlt⟩ q t.head
    ⟨machineClosed.classR t.right, hr⟩ h)
  have same : t.Same (Tape.atR (List.replicate k I) (t.head :: t.right)) :=
    ⟨rfl, hk, SameCells.refl _⟩
  refine (Rank.reaches_settled_congr (Mitm.wellFormed_of_check machineClosed_check) machine
    (c := .running q t) (c' := G q k (t.head :: t.right)) ⟨rfl, same⟩).mpr ?_
  exact settles_ones q k t.head t.right

/-! ## The result -/

/-- Run the machine until it halts or enters `machineClosed`, and say which. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check exempt_settles)

/-- `0LB0LA_1RC1LB_1RD0LA_1RB---` halts from a configuration exactly when
    `decider` says so. -/
theorem decided : MachineDecidedBy machine decider :=
  machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check exempt_settles

end Decidability.M4N2.Hard.M11
