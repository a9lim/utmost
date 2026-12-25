import Utmost.Exempt

/-!
# `1LB---_1LC1RD_1LA0RC_1RB0RB` is decided

Machine #36 of `decidability/targets/4x2-open.md`: it multiplies by 3/2, once
for each one of the left half-tape. `A`: 0 → 1LB, 1 halts. `B`: 0 → 1LC,
1 → 1RD. `C`: 0 → 1LA, 1 → 0RC. `D`: 0 → 1RB, 1 → 0RB.

**What it does.** `A`, `B`, `C` in turn fill blanks with ones, moving left (a
*fill*, `F`). At the first one the fill meets, with `k` ones behind it and
blanks beyond them:

- `A` halts;
- `C` erases it and the whole fill, turns at the first blank and fills
  again: the fill is two cells longer and has taken the cell (`eventC`);
- `B` turns. `D` and `B` run right over the fill, `D` erasing every other
  one (`zig`). If `k` is odd, `B` finds the blank past the end, `C` and `A`
  step back and `A` is on a one: halt. If `k = 2j` is even, `D` finds it, and
  the machine comes back as a fill of three in `C` that meets `j` pairs
  `1 0` and then the one `B` turned at. `C` takes a pair and three more
  cells at a time (`absorb`), and the fill is `3j + 5 = 3k/2 + 5` cells, in
  `B`, at the cell beyond that one (`mult`).

So every multiplication uses up a one of the left half-tape, and so does
every other event; a fill halts or reaches the end of the left half-tape and
runs on over blanks (`settles_fill`, by induction on the left half-tape).

**The certificate** is the three-part one of `Utmost/Exempt.lean`:

- `machineClosed`: `A`, `B` or `C` running left over blanks, with or without
  a single one ahead that `C` will reach;
- `machineExempt`: every configuration whose right half-tape is a block of
  ones, with `exempt_settles`, the argument above;
- `machineRank`, a rank that falls at every step between configurations
  outside both. It has to deal with a right half-tape that is not a block of
  ones.

No rank was found for this machine without an exempt set
(`decidability/targets/4x2-structure.md`, 23.7 and 24). The definitions from
`machine` to `machine_decided_of_exempt` are the output of

```bash
cargo run --release -- rank '1LB---_1LC1RD_1LA0RC_1RB0RB' --exempt 'ABCD:.*[.]1*' --lean machine
```

unchanged. `decided` is the result.
-/

namespace Decidability.M4N2.Hard.M36

/-- Standard-format TM (4, 2): `1LB---_1LC1RD_1LA0RC_1RB0RB` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 5 3
    [0, 1, 2, 3, 4, 3, 3, 3, 1, 3]
    [0, 1, 2, 1, 2, 2]
    0x70000000000000070001c003f1c7

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `ABCD:.*[.]1*`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 3 0x6db6db6db6db6db6db6db6db6db6db

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 5 3 1 2 0x1 0x1 0x55555 0x555 0xc30800820010820820820020c30820810000820810800020c30000800000,
  .ofPacked 4 2 5 3 2 1 0x1 0x1 0xfb991b5b19 0x9f9999 0x200000f00200000500600600600e00600e00000e00000000200200200500000000600b00200500a00000000200000000000000200000000000,
  .ofPacked 4 2 5 3 1 3 0x1 0x1 0x9249249 0x9249 0x204000000001000080002000080000000100200000000400000000200000100000000000600000000,
  .ofPacked 4 2 5 3 2 1 0x1 0x1 0x9b1b9b9b99 0xd99999 0x300000000400000000200000300400200400000400000000300400000000000000000000300000000000000400000000000000000000000000]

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

/-- The right automaton has three states: `0` for a blank half-tape, `1` for a
    block of ones next to the head with blanks beyond, `2` for any other. -/
theorem classR_spec (r : List (Fin 2)) :
    machineClosed.classR r < 3 ∧ (machineClosed.classR r = 0 → SameCells r []) ∧
      (machineClosed.classR r ≤ 1 → ∃ k, SameCells r (List.replicate k I)) := by
  induction r with
  | nil => exact ⟨by decide, fun _ => SameCells.refl _, fun _ => ⟨0, SameCells.refl _⟩⟩
  | cons x xs ih =>
    obtain ⟨hlt, h0, h1⟩ := ih
    have hc : machineClosed.classR xs = 0 ∨ machineClosed.classR xs = 1 ∨
        machineClosed.classR xs = 2 := by omega
    show machineClosed.dR (machineClosed.classR xs) x.val < 3 ∧
      (machineClosed.dR (machineClosed.classR xs) x.val = 0 → _) ∧
      (machineClosed.dR (machineClosed.classR xs) x.val ≤ 1 → _)
    rcases hc with hc | hc | hc <;> rcases symbol_cases x with rfl | rfl <;> rw [hc]
    · exact ⟨by decide, fun _ => (h0 hc).blank_cons, fun _ => ⟨0, (h0 hc).blank_cons⟩⟩
    · exact ⟨by decide, fun h => absurd h (by decide), fun _ => ⟨1, (h0 hc).cons I⟩⟩
    · exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · refine ⟨by decide, fun h => absurd h (by decide), fun _ => ?_⟩
      obtain ⟨k, hk⟩ := h1 (by omega)
      exact ⟨k + 1, hk.cons I⟩
    · exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-- A filling state: `A`, `B` or `C`. -/
abbrev Fill (q : Fin 4) : Prop := q = sA ∨ q = sB ∨ q = sC

/-- The closed set holds every filling state on a blank with blanks to its
    left. -/
theorem closed_fill : ∀ (q : Fin 4) (b : Fin 3), q = sA ∨ q = sB ∨ q = sC →
    machineClosed.nonhalt 0 q.val 0 b.val = true := by
  decide

/-- The classes `machineExempt` marks: the right half-tape is a block of
    ones. -/
theorem machineExempt_spec : ∀ (a : Fin 5) (q : Fin 4) (s : Fin 2) (b : Fin 3),
    machineExempt a.val q.val s.val b.val = true → b.val ≤ 1 := by
  decide

/-! ## Fills -/

/-- State `q` on the first cell of `L`, with `k` ones and then blanks to its
    right. For a filling state this is a fill of `k` cells that has got to
    `L`. -/
def F (q : Fin 4) (L : List (Fin 2)) (k : Nat) : Config 4 2 :=
  .running q (Tape.atL L (List.replicate k I))

/-- The filling state after `q`. -/
def nxt (q : Fin 4) : Fin 4 := if q = sA then sB else if q = sB then sC else if q = sC then sA else q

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

/-- One cell after `A`, and then any multiple of three, is `B`. -/
theorem rot_A (i : Nat) : rot (3 * i + 1) sA = sB := by
  show rot (3 * i) (nxt sA) = sB
  rw [rot_three]
  rfl

/-- A filling state on a blank writes a one and moves on in the next. -/
theorem fill_step (q : Fin 4) (hq : Fill q) (L : List (Fin 2)) (k : Nat) :
    Reaches machine (F q (O :: L) k) (F (nxt q) L (k + 1)) := by
  rcases hq with rfl | rfl | rfl
  · exact Reaches.atL_left machine (q := sA) (a := O) (w := I) (q' := sB) rfl L _
  · exact Reaches.atL_left machine (q := sB) (a := O) (w := I) (q' := sC) rfl L _
  · exact Reaches.atL_left machine (q := sC) (a := O) (w := I) (q' := sA) rfl L _

/-- A fill crosses a stretch of blanks. -/
theorem fill_run : ∀ (i : Nat) (q : Fin 4), Fill q → ∀ (L : List (Fin 2)) (k : Nat),
    Reaches machine (F q (List.replicate i O ++ L) k) (F (rot i q) L (k + i))
  | 0, q, _, L, k => Reaches.refl machine _
  | i + 1, q, hq, L, k => by
    have h := fill_run i (nxt q) (fill_nxt q hq) L (k + 1)
    rw [show k + 1 + i = k + (i + 1) by omega] at h
    exact (fill_step q hq (List.replicate i O ++ L) k).trans h

theorem loopsC : machine.loops .R sC I = true := rfl

/-- A fill in `C` meets a one: `C` erases it and the fill, turns at the blank
    past the end, and the new fill, two cells longer, gets to the next
    cell. -/
theorem eventC (L : List (Fin 2)) (k : Nat) :
    Reaches machine (F sC (I :: L) k) (F (rot (k + 1) sA) L (k + 2)) := by
  have s1 : Reaches machine (F sC (I :: L) k)
      (.running sC (Tape.atR (List.replicate (k + 1) O ++ L) [])) := by
    have h := Reaches.sweepR machine sC (List.replicate (k + 1) I)
      (all_replicate_of loopsC (k + 1)) L []
    rw [List.append_nil, List.reverse_replicate, List.map_replicate] at h
    exact h
  have s2 : Reaches machine (.running sC (Tape.atR (List.replicate (k + 1) O ++ L) []))
      (F sA (List.replicate (k + 1) O ++ L) 1) :=
    Reaches.atR_nil_left machine (q := sC) (w := I) (q' := sA) rfl _
  have s3 := fill_run (k + 1) sA (Or.inl rfl) L 1
  rw [show 1 + (k + 1) = k + 2 by omega] at s3
  exact (s1.trans s2).trans s3

/-! ## The multiplication -/

/-- `j` pairs `1 0` in front of `X`: what `D` and `B` leave behind them on
    their way right over `2j` ones. -/
def pairs : Nat → List (Fin 2) → List (Fin 2)
  | 0, X => X
  | j + 1, X => I :: O :: pairs j X

theorem pairs_snoc : ∀ (j : Nat) (X : List (Fin 2)), pairs j (I :: O :: X) = pairs (j + 1) X
  | 0, _ => rfl
  | j + 1, X => by
    show I :: O :: pairs j (I :: O :: X) = I :: O :: pairs (j + 1) X
    rw [pairs_snoc j X]

/-- `D` and `B` run right over `2j` ones; `D` erases every other one. -/
theorem zig : ∀ (j : Nat) (X R : List (Fin 2)),
    Reaches machine (.running sD (Tape.atR X (List.replicate (2 * j) I ++ R)))
      (.running sD (Tape.atR (pairs j X) R))
  | 0, X, R => Reaches.refl machine _
  | j + 1, X, R => by
    have s1 : Reaches machine
        (.running sD (Tape.atR X (I :: I :: (List.replicate (2 * j) I ++ R))))
        (.running sB (Tape.atR (O :: X) (I :: (List.replicate (2 * j) I ++ R)))) :=
      Reaches.atR_right machine (q := sD) (a := I) (w := O) (q' := sB) rfl X _
    have s2 : Reaches machine
        (.running sB (Tape.atR (O :: X) (I :: (List.replicate (2 * j) I ++ R))))
        (.running sD (Tape.atR (I :: O :: X) (List.replicate (2 * j) I ++ R))) :=
      Reaches.atR_right machine (q := sB) (a := I) (w := I) (q' := sD) rfl (O :: X) _
    have s3 := zig j (I :: O :: X) R
    rw [pairs_snoc] at s3
    rw [show 2 * (j + 1) = 2 * j + 2 by omega]
    exact (s1.trans s2).trans s3

/-- `D` on the blank past the end of the tape: `B` writes a second one, `C`
    erases both and turns, and a fill starts two cells out. -/
theorem tail_even (Y : List (Fin 2)) :
    Reaches machine (.running sD (Tape.atR Y [])) (F sA (O :: O :: Y) 1) := by
  have s1 : Reaches machine (.running sD (Tape.atR Y [])) (.running sB (Tape.atR (I :: Y) [])) :=
    Reaches.atR_right machine (q := sD) (a := O) (w := I) (q' := sB) rfl Y []
  have s2 : Reaches machine (.running sB (Tape.atR (I :: Y) []))
      (.running sC (Tape.atL (I :: Y) [I])) :=
    Reaches.atR_nil_left machine (q := sB) (w := I) (q' := sC) rfl _
  have s3 : Reaches machine (.running sC (Tape.atL (I :: Y) [I]))
      (.running sC (Tape.atR (O :: Y) [I])) :=
    Reaches.atL_right machine (q := sC) (a := I) (w := O) (q' := sC) rfl Y _
  have s4 : Reaches machine (.running sC (Tape.atR (O :: Y) [I]))
      (.running sC (Tape.atR (O :: O :: Y) [])) :=
    Reaches.atR_right machine (q := sC) (a := I) (w := O) (q' := sC) rfl _ []
  have s5 : Reaches machine (.running sC (Tape.atR (O :: O :: Y) [])) (F sA (O :: O :: Y) 1) :=
    Reaches.atR_nil_left machine (q := sC) (w := I) (q' := sA) rfl _
  exact (((s1.trans s2).trans s3).trans s4).trans s5

/-- `D` on the last one of the tape: `B` writes a one past it and `C` one on
    the cell `D` erased, and `A` is on the cell before. -/
theorem tail_odd (Y : List (Fin 2)) :
    Reaches machine (.running sD (Tape.atR Y [I])) (F sA Y 2) := by
  have s1 : Reaches machine (.running sD (Tape.atR Y [I])) (.running sB (Tape.atR (O :: Y) [])) :=
    Reaches.atR_right machine (q := sD) (a := I) (w := O) (q' := sB) rfl Y []
  have s2 : Reaches machine (.running sB (Tape.atR (O :: Y) []))
      (.running sC (Tape.atL (O :: Y) [I])) :=
    Reaches.atR_nil_left machine (q := sB) (w := I) (q' := sC) rfl _
  have s3 : Reaches machine (.running sC (Tape.atL (O :: Y) [I])) (F sA Y 2) :=
    Reaches.atL_left machine (q := sC) (a := O) (w := I) (q' := sA) rfl Y _
  exact (s1.trans s2).trans s3

/-- `D` on the first of `k` ones with blanks beyond them comes back as a fill
    in `A`: over the pairs it wrote and two blanks if `k` is even, straight
    onto the last pair if `k` is odd. -/
theorem zig_even (j : Nat) (X : List (Fin 2)) :
    Reaches machine (.running sD (Tape.atR X (List.replicate (2 * j) I)))
      (F sA (O :: O :: pairs j X) 1) := by
  have s1 := zig j X []
  rw [List.append_nil] at s1
  exact s1.trans (tail_even _)

theorem zig_odd (j : Nat) (X : List (Fin 2)) :
    Reaches machine (.running sD (Tape.atR X (List.replicate (2 * j + 1) I)))
      (F sA (pairs j X) 2) := by
  have s1 := zig j X [I]
  rw [show List.replicate (2 * j) I ++ [I] = List.replicate (2 * j + 1) I from
    (List.replicate_succ' ..).symm] at s1
  exact s1.trans (tail_odd _)

/-- A fill of `3i` cells in `C` takes `j` pairs and the one beyond them, three
    cells a pair, and is in `B` at the next cell. -/
theorem absorb : ∀ (j i : Nat) (L : List (Fin 2)),
    Reaches machine (F sC (pairs j (I :: L)) (3 * i)) (F sB L (3 * (i + j) + 2))
  | 0, i, L => by
    have s1 := eventC L (3 * i)
    rw [rot_A] at s1
    exact s1
  | j + 1, i, L => by
    have s1 := eventC (O :: pairs j (I :: L)) (3 * i)
    rw [rot_A] at s1
    have s2 := fill_step sB (Or.inr (Or.inl rfl)) (pairs j (I :: L)) (3 * i + 2)
    have s3 := absorb j (i + 1) L
    rw [show 3 * (i + 1) = 3 * i + 2 + 1 by omega,
      show i + 1 + j = i + (j + 1) by omega] at s3
    exact (s1.trans s2).trans s3

/-- The multiplication: a fill of `2j` cells in `B` meets a one and is a fill
    of `3j + 5` cells in `B` at the next cell. -/
theorem mult (L : List (Fin 2)) (j : Nat) :
    Reaches machine (F sB (I :: L) (2 * j)) (F sB L (3 * (1 + j) + 2)) := by
  have s1 : Reaches machine (F sB (I :: L) (2 * j))
      (.running sD (Tape.atR (I :: L) (List.replicate (2 * j) I))) :=
    Reaches.atL_right machine (q := sB) (a := I) (w := I) (q' := sD) rfl L _
  have s2 := zig_even j (I :: L)
  have s3 := fill_step sA (Or.inl rfl) (O :: pairs j (I :: L)) 1
  have s4 := fill_step sB (Or.inr (Or.inl rfl)) (pairs j (I :: L)) 2
  exact (((s1.trans s2).trans s3).trans s4).trans (absorb j 1 L)

/-- A fill in `A` meets a one: halt. -/
theorem halts_A (L : List (Fin 2)) (k : Nat) : Halts machine (F sA (I :: L) k) :=
  ⟨1, step_atL_halt machine (q := sA) (a := I) rfl L (List.replicate k I)⟩

/-- The pairs `D` and `B` leave, or the one `B` turned at, start with a
    one. -/
theorem pairs_head : ∀ (j : Nat) (L : List (Fin 2)), ∃ Z, pairs j (I :: L) = I :: Z
  | 0, L => ⟨L, rfl⟩
  | j + 1, L => ⟨O :: pairs j (I :: L), rfl⟩

/-- A fill of an odd number of cells in `B` meets a one: halt. -/
theorem halts_odd (L : List (Fin 2)) (j : Nat) : Halts machine (F sB (I :: L) (2 * j + 1)) := by
  have s1 : Reaches machine (F sB (I :: L) (2 * j + 1))
      (.running sD (Tape.atR (I :: L) (List.replicate (2 * j + 1) I))) :=
    Reaches.atL_right machine (q := sB) (a := I) (w := I) (q' := sD) rfl L _
  have s2 := zig_odd j (I :: L)
  obtain ⟨Z, hZ⟩ := pairs_head j L
  rw [hZ] at s2
  exact (s1.trans s2).halts_of (halts_A Z 2)

/-! ## Every exempt configuration halts or enters the closed set -/

/-- A fill halts or runs into blanks on the left, by induction on the left
    half-tape. -/
theorem settles_fill : ∀ (N : Nat) (L : List (Fin 2)), L.length ≤ N →
    ∀ (q : Fin 4) (k : Nat), Fill q → Settles (F q L k)
  | _, [], _, q, k, hq =>
    ⟨0, closed_fill q ⟨machineClosed.classR (List.replicate k I), (classR_spec _).1⟩ hq⟩
  | 0, _ :: _, h, _, _, _ => absurd h (by simp)
  | N + 1, x :: L, h, q, k, hq => by
    have hL : L.length ≤ N := by
      rw [List.length_cons] at h
      omega
    rcases symbol_cases x with rfl | rfl
    · exact settles_of_reaches (fill_step q hq L k) (settles_fill N L hL _ _ (fill_nxt q hq))
    · rcases hq with rfl | rfl | rfl
      · exact settles_of_halts (halts_A L k)
      · have hk : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
        rcases hk with hk | hk <;> rw [hk]
        · exact settles_of_reaches (mult L _) (settles_fill N L hL _ _ (Or.inr (Or.inl rfl)))
        · exact settles_of_halts (halts_odd L _)
      · exact settles_of_reaches (eventC L k)
          (settles_fill N L hL _ _ (fill_rot _ _ (Or.inl rfl)))

/-- `D` on the first of a block of ones with blanks beyond it. -/
theorem settles_D (X : List (Fin 2)) (k : Nat) :
    Settles (.running sD (Tape.atR X (List.replicate k I))) := by
  have hk : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
  rcases hk with hk | hk <;> rw [hk]
  · exact settles_of_reaches (zig_even _ X) (settles_fill _ _ (Nat.le_refl _) _ _ (Or.inl rfl))
  · exact settles_of_reaches (zig_odd _ X) (settles_fill _ _ (Nat.le_refl _) _ _ (Or.inl rfl))

/-- Any state on any cell, with a block of ones and then blanks to its
    right. -/
theorem settles_ones (q : Fin 4) (L : List (Fin 2)) (x : Fin 2) (k : Nat) :
    Settles (.running q (Tape.atL (x :: L) (List.replicate k I))) := by
  rcases state_cases q with rfl | rfl | rfl | rfl
  · exact settles_fill _ (x :: L) (Nat.le_refl _) sA k (Or.inl rfl)
  · exact settles_fill _ (x :: L) (Nat.le_refl _) sB k (Or.inr (Or.inl rfl))
  · exact settles_fill _ (x :: L) (Nat.le_refl _) sC k (Or.inr (Or.inr rfl))
  · rcases symbol_cases x with rfl | rfl
    · -- `D` on a 0 writes a one and `B` goes on
      have s1 : Reaches machine (.running sD (Tape.atL (O :: L) (List.replicate k I)))
          (.running sB (Tape.atR (I :: L) (List.replicate k I))) :=
        Reaches.atL_right machine (q := sD) (a := O) (w := I) (q' := sB) rfl L _
      cases k with
      | zero =>
        -- `B` on the blank past the end: as in `tail_even`
        have s2 : Reaches machine (.running sB (Tape.atR (I :: L) []))
            (.running sC (Tape.atL (I :: L) [I])) :=
          Reaches.atR_nil_left machine (q := sB) (w := I) (q' := sC) rfl _
        exact settles_of_reaches (s1.trans s2)
          (settles_fill _ (I :: L) (Nat.le_refl _) sC 1 (Or.inr (Or.inr rfl)))
      | succ k =>
        have s2 : Reaches machine (.running sB (Tape.atR (I :: L) (List.replicate (k + 1) I)))
            (.running sD (Tape.atR (I :: I :: L) (List.replicate k I))) :=
          Reaches.atR_right machine (q := sB) (a := I) (w := I) (q' := sD) rfl _ _
        exact settles_of_reaches (s1.trans s2) (settles_D _ k)
    · exact settles_D L (k + 1)

/-- Every configuration in a class of `machineExempt` halts or enters the
    closed set. -/
theorem exempt_settles (q : Fin 4) (t : Tape 2)
    (h : (machineClosed.mark machineExempt).inN q t = true) : Settles (.running q t) := by
  rw [Mitm.mark_inN] at h
  obtain ⟨hlt, _, h1⟩ := classR_spec t.right
  have hl : machineClosed.classL t.left < 5 := by
    have hwf := Mitm.wellFormed_of_check machineClosed_check
    obtain ⟨hL, _, hdL, _, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    exact machineClosed.classL_lt hL hdL t.left
  obtain ⟨k, hk⟩ := h1 (machineExempt_spec ⟨machineClosed.classL t.left, hl⟩ q t.head
    ⟨machineClosed.classR t.right, hlt⟩ h)
  have same : t.Same (Tape.atL (t.head :: t.left) (List.replicate k I)) :=
    ⟨rfl, SameCells.refl _, hk⟩
  refine (Rank.reaches_settled_congr (Mitm.wellFormed_of_check machineClosed_check) machine
    (c := .running q t) (c' := .running q (Tape.atL (t.head :: t.left) (List.replicate k I)))
    ⟨rfl, same⟩).mpr ?_
  exact settles_ones q t.left t.head k

/-! ## The result -/

/-- Run the machine until it halts or enters `machineClosed`, and say which. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check exempt_settles)

/-- `1LB---_1LC1RD_1LA0RC_1RB0RB` halts from a configuration exactly when
    `decider` says so. -/
theorem decided : MachineDecidedBy machine decider :=
  machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check exempt_settles

end Decidability.M4N2.Hard.M36
