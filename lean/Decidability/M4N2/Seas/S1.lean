import Utmost.Exempt
import Utmost.Cell

/-!
# `---0LB_1LC0LC_1RD0LA_1RB0RB`: a mark that walks through a sea of blanks

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 64,223,269), the seas lane's S1
(`decidability/targets/4x2-seas.md` §1). `A`: 0 halts, 1 → 0LB. `B`: x → ¬x, L, C.
`C`: 0 → 1RD, 1 → 0LA. `D`: x → ¬x, R, B.

**Seen at `C`.** `B` and `D` flip the cell they read, so from `C` there are two moves:
on a blank `C` writes a 1 and `D`, `B` flip the next two cells, `C` one cell to the right
(`run_right`); on a 1 with 1s to its left `C`, `A`, `B` erase two cells and flip a third,
`C` three cells to the left (`run_left`). On a 1 with a blank to its left `A` halts.

**The frontier map.** At the left end of the tape (`C` on a blank with only blanks to its left
and the word `w` to its right, `F w`), a bounce sweeps right to the first 1 after the first
cell of `w` (`prop`), turns there, erases on the way back what it wrote (`sweep`), and comes
back to the left end:

- `0 y r` becomes `1 0 0 ¬y r` (`caseA`);
- `1 0^a 1 y r` becomes `1 0^(a+3) ¬y r` when `a ≡ 2 (mod 3)` (`bounce2`), `0^(a+3) ¬y r` when
  `a ≡ 0` (`bounce0`), and halts when `a ≡ 1` (`bounce1`).

With `a ≡ 2` the second 1, the *mark*, moves one cell right a bounce, and when it meets the
next 1 the two annihilate (`travel`). The runs that never halt are the cycler `1 0^∞` and the
clean bouncer `1 0^a 1 0^∞`, `a ≡ 2`, the mark walking into blanks for ever (`cycler`,
`bouncer`). Every other case lowers the number of 1s after the first cell of `w`, possibly
after a travel (`frontier_O`, `frontier_I`), so every frontier configuration halts or enters
the closed set (`frontier`).

**The certificate** is the three-part one of `Utmost/Exempt.lean`:

- `machineClosed`, 11 × 9 side states: the cycler's three patterns and the clean bouncer's
  orbit, written by hand (`decidability/docket4x2/seas/S1-closed.txt`);
- `machineExempt`: every state on a blank with only blanks to its left;
- `machineRank`, eight levels that fall at every step between configurations outside both.

The definitions from `machine` to `machine_decided_of_exempt` are the output of

```bash
python3 decidability/docket4x2/seas/emit.py S1
```

unchanged: `utmost rank ---0LB_1LC0LC_1RD0LA_1RB0RB --sweep --exempt 'ABCD:[0].*' --lean machine`
with `--closed P` for each line `P` of `decidability/docket4x2/seas/S1-closed.txt`. The rest proves that every
exempt configuration halts or enters the closed set (`exempt_settles`).
-/

namespace Decidability.M4N2.Seas.S1

/-- Standard-format TM (4, 2): `---0LB_1LC0LC_1RD0LA_1RB0RB` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 11 9
    [0, 1, 2, 3, 4, 5, 6, 7, 4, 5, 4, 5, 4, 5, 8, 9, 4, 5, 2, 10, 6, 7]
    [0, 1, 2, 3, 4, 5, 6, 6, 7, 8, 6, 6, 6, 6, 2, 3, 6, 6]
    0x2800000a0800400000880504220000000000000000020084400004180001030000008000000000020020c000000800000200000000000000000200004000002800000a080000000000000002000140000088010422000000000000000102000440800

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `ABCD:[0].*`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 9 0x7fc01ff007fc01ff

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 11 9 1 4 0x1 0x1 0x1111111111111111111111 0x111111111111111111 0x9aa9a9090465465646433434343a7aa707074334043434544545504334343430000000009aa909a90065465640403434303a7a07a707433434343454454555433434343000000000cccccccc0ccccccccc111111111bbbbbbb0ba8aa8a880aaaa0aaa056556566600000000090a9a9a0046546564643343434307aa7a700433434343454454555433434043000000000cccccccc0ccccccccc111111111bbbbbbb0ba8aa8a888a0aaaaa00565565661000000000bbbbbbbb0bbbbbbbbbbbbbbbbbbbbbbbbb0bbbbbbbbbbbbbbbbbbbcbbcbcbcb000000000cccccccc0ccccccccc111111111bbbbbbb0bbbbbbbbbbbbbbbbbb0cbbcbcbcb0000000009aa9a9090465465646222222222a7aa70707222202222222222220222222222000000000cccccccc0ccccccccc111111111bbbbbbb0ba8aa8a888aaaaaa0a05655656660000000009bb909b90033333331101111101a7a07a707111111111111111111111111111000000000101101010000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 11 9 2 1 0x1 0x3 0x3311131313999f11131399 0x11ddd9559d559d3f15 0x330200000000000000000000003022000000000000000000000000000000000000000000330003000000000000000000002020020000000000000000000000000000000000000000000000000000000000000000001001010001035050000335057100000000000000000000030302000000000000000000000023020000000000000000000000000000000000000000000000000000000000000000001001010024035050000035353000000000000000000004544545704444444444444444c45445454044444444c44444444c40440404040000000000000000000000000000000000005445454044444444c44544545f0044040404000000000033030000000000000000000000302200000000000000000000000000000000000000000000000000000000000000000000100101000103505000477575050000000000000000000000000000000000000000000000302002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 11 9 1 3 0x1 0x1 0x9249249249249249 0x9249249249249 0x82000000000000000020600000000000000000000000000000000080000000000000000020402000000000000000000000000000000000000000000000000026d34c30000000910000000000000000000082180000000000000000482000000000000000000000000000000000000000000000000026d34c02010400812c800000000000000045228809249249249249148a2824924924924924824104100000000000000000000000000026d34c349249248a4512024104100000000100000000000000000020600000000000000000000000000000000000000000000000000026d34c30020800914100000000000000000000000000000000000010c0200000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 11 9 2 1 0x1 0x3 0x11119911999fb913999999 0x19dddd559d99dd3715 0x3000000000000000000000000002000000000000000000000000000000000000000000003000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000000000000003000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000c0050c0000075060000000000000000000005b55f5f005555555754444444c4f55a5a5054444444c44444444c4044040404000000000000000000000000000000000000000000000111141135171131710051010401000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 11 9 1 3 0x1 0x1 0x9249249249249249 0x9249249249249 0x400000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000020000000000000000006232c8000000030b9e64a311241cee19c3bedf7e83a180080000000000000000000000000000000008a45121048e0000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 11 9 2 1 0x1 0x1 0x1919991999139999999999 0x1191d7119155919991 0x3000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000101005000107001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 11 9 1 2 0x1 0x1 0x55555555555 0x555555555 0x400000000000020000000000000000000000000000000000000000f0000cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 11 9 3 1 0x1 0x1 0x20f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f31 0x29349a4d269349a4d269349a4d269349a4d269391 0x28140a05028140a05028140a05028140a05028188241209048241209048205028140a05028140a06209048241209048241209048241209048241209048241209048241209048200000000000000000000028140a05028140a05028140a05028140a05028188241209048241209048205028140a05028140a06209048241209048241209048241209048241209048241209048241209048200000000000000000000028140a05028140a05028140a05028140a05028188241209048241209048205028140a05028140a06209048241209048241209048241209048241209048241209048241209048200000000000000000000028140a05028140a05028140a05028140a05028188241209048241209048205028140a05028140a06209048241209048241209048241209048241209048241209048241209048200000000000000000000028140a05028140a05028140a05028140a05028188241209048241209048205028140a05028140a06209048241209048241209048241209048241209048241209048241209048200000000000000000000028140a05028140a05028140a05028140a05028188241209048241209048205028140a05028140a06209048241209048241209048241209048241209048241209048241209048200000000000000000000028140a05028140a05028140a05028140a05028188241209048241209048205028140a05028140a06209048241209048241209048241209048241209048241209048241209048200000000000000000000028140a05028140a05028140a05028140a05028188241209048241209048205028140a05028140a06209048241209048241209048241209048241209048241209048241209048200000000000000000000028140a05028140a05028140a05028140a05028188241209048241209048205028140a05028140a06209048241209048241209048241209048241209048241209048241209048200000000000000000000028140a05028140a05028140a05028140a05028188241209048241209048205028140a05028140a06209048241209048241209048241209048241209048241209048241209048200000000000000000000028140a05028140a05028140a05028140a05028188241209048241209048205028140a05028140a06209048241209048241209209048241209048241208241209048241209048200000000000000000000]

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

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- The blank. -/
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1

/-- `k` blanks, `k` ones. -/
abbrev zeros (k : Nat) : List (Fin 2) := List.replicate k O
abbrev ones (k : Nat) : List (Fin 2) := List.replicate k I

theorem sym_cases (x : Fin 2) : x = O ∨ x = I := by revert x; decide

theorem state_cases (q : Fin 4) : q = sA ∨ q = sB ∨ q = sC ∨ q = sD := by revert q; decide

/-- The other symbol, what `B` and `D` write. -/
def neg (x : Fin 2) : Fin 2 := ⟨1 - x.val, by omega⟩

theorem mod3 (j : Nat) : (∃ k, j = 3 * k) ∨ (∃ k, j = 3 * k + 1) ∨ (∃ k, j = 3 * k + 2) := by
  have h : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases h with h | h | h
  · exact Or.inl ⟨j / 3, by omega⟩
  · exact Or.inr (Or.inl ⟨j / 3, by omega⟩)
  · exact Or.inr (Or.inr ⟨j / 3, by omega⟩)

theorem rep_snoc (k : Nat) (a : Fin 2) (L : List (Fin 2)) :
    List.replicate k a ++ a :: L = a :: (List.replicate k a ++ L) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.cons_append, ih]

theorem zeros_snoc (k : Nat) (L : List (Fin 2)) : zeros k ++ O :: L = zeros (k + 1) ++ L :=
  rep_snoc k O L

theorem rep_add (a b : Nat) (x : Fin 2) (L : List (Fin 2)) :
    List.replicate (a + b) x ++ L = List.replicate a x ++ (List.replicate b x ++ L) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    show x :: (List.replicate (a + b) x ++ L) = x :: (List.replicate a x ++ (List.replicate b x ++ L))
    rw [ih]

theorem rep_add_nil (a b : Nat) (x : Fin 2) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  have h := rep_add a b x []
  rw [List.append_nil, List.append_nil] at h
  exact h

/-- A half-tape has a first one or is all blanks. -/
theorem split : ∀ X : List (Fin 2),
    (∃ (d : Nat) (L : List (Fin 2)), X = zeros d ++ I :: L) ∨ X = zeros X.length
  | [] => Or.inr rfl
  | x :: X => by
    rcases sym_cases x with rfl | rfl
    · rcases split X with ⟨d, L, h⟩ | h
      · exact Or.inl ⟨d + 1, L, congrArg (O :: ·) h⟩
      · exact Or.inr (congrArg (O :: ·) h)
    · exact Or.inl ⟨0, X, rfl⟩

/-! ## Settling -/

/-- The run from `c` halts or enters the closed set. -/
abbrev Settles (c : Config 4 2) : Prop := Rank.Reaches machine (Rank.settled machineClosed) c

theorem settles_of_run {c c' : Config 4 2} (k : Nat) (e : run machine k c = c')
    (h : Settles c') : Settles c :=
  Rank.reaches_of_reaches ⟨k, e⟩ h

theorem settles_of_halts {c : Config 4 2} (h : Halts machine c) : Settles c :=
  Rank.reaches_settled_of_halts machineClosed machine c h

theorem hwf : machineClosed.wellFormed 2 = true := Mitm.wellFormed_of_check machineClosed_check

/-- Configurations that hold the same cells settle together. -/
theorem settles_same {q : Fin 4} {t t' : Tape 2} (h : t.Same t')
    (h' : Settles (.running q t')) : Settles (.running q t) :=
  (Rank.reaches_settled_congr hwf machine (c := .running q t) (c' := .running q t')
    ⟨rfl, h⟩).2 h'

/-- `C` on a blank at the left end of the tape, with `w` to its right. -/
def F (w : List (Fin 2)) : Prop := Settles (.running sC ⟨[], O, w⟩)

theorem F_same {w w' : List (Fin 2)} (h : SameCells w w') (h' : F w') : F w :=
  settles_same (t' := ⟨[], O, w'⟩) ⟨rfl, SameCells.refl _, h⟩ h'

theorem sameCells_append_left (A : List (Fin 2)) {l l' : List (Fin 2)} (h : SameCells l l') :
    SameCells (A ++ l) (A ++ l') := by
  induction A with
  | nil => exact h
  | cons x A ih => exact ih.cons x

theorem sameCells_hd_tail (l : List (Fin 2)) : SameCells l (l.headD O :: l.tail) := by
  cases l with
  | nil => intro i; cases i <;> rfl
  | cons x l => exact SameCells.refl _

/-- A word and the word with its next cell written out. -/
theorem F_cell (w s : List (Fin 2)) (h : F (w ++ s.headD O :: s.tail)) : F (w ++ s) :=
  F_same (sameCells_append_left w (sameCells_hd_tail s)) h

/-- The same, for the cell after the mark. -/
theorem F_mark (a : Nat) (s : List (Fin 2)) (h : F (I :: (zeros a ++ I :: s.headD O :: s.tail))) :
    F (I :: (zeros a ++ I :: s)) :=
  F_same (sameCells_append_left (I :: zeros a) ((sameCells_hd_tail s).cons I)) h

/-! ## Moves -/

/-- `C` on a blank: it writes a 1, `D` and `B` flip the next two cells, and `C` is one cell to
    the right. -/
theorem run_right (L : List (Fin 2)) (x y : Fin 2) (r : List (Fin 2)) :
    run machine 3 (.running sC ⟨L, O, x :: y :: r⟩) =
      .running sC ⟨I :: L, neg x, neg y :: r⟩ := by
  rcases sym_cases x with rfl | rfl <;> rcases sym_cases y with rfl | rfl <;> rfl

/-- `C` on a 1 with 1s to its left: `C` and `A` erase two cells, `B` flips the third. -/
theorem run_left (L R : List (Fin 2)) :
    run machine 3 (.running sC ⟨I :: I :: I :: L, I, R⟩) =
      .running sC ⟨L, I, O :: O :: O :: R⟩ := rfl

/-- The left sweep ends one 1 from the end: back at the left end with a new first 1. -/
theorem run_end1 (R : List (Fin 2)) :
    run machine 3 (.running sC ⟨[I], I, R⟩) = .running sC ⟨[], O, I :: O :: O :: R⟩ := rfl

/-- Two 1s from the end: back at the left end with blanks. -/
theorem run_end2 (R : List (Fin 2)) :
    run machine 3 (.running sC ⟨[I, I], I, R⟩) = .running sC ⟨[], O, O :: O :: O :: R⟩ := rfl

/-- On the last 1, `A` reads the blank to its left and halts. -/
theorem halts_end0 (R : List (Fin 2)) : Halts machine (.running sC ⟨[], I, R⟩) := ⟨2, rfl⟩

/-- The right sweep: `C` walks over blanks, writing 1s, with the 1 in front of it carried
    along. -/
theorem prop : ∀ (a : Nat) (L r : List (Fin 2)),
    Settles (.running sC ⟨ones a ++ L, O, I :: r⟩) →
      Settles (.running sC ⟨L, O, I :: (zeros a ++ r)⟩)
  | 0, _, _, h => h
  | a + 1, L, r, h => by
    refine settles_of_run 3 (run_right L I O (zeros a ++ r)) ?_
    apply prop a (I :: L) r
    rw [rep_snoc]
    exact h

/-- The left sweep, three cells at a time. -/
theorem sweep : ∀ (k : Nat) (L R : List (Fin 2)),
    Settles (.running sC ⟨L, I, zeros (3 * k) ++ R⟩) →
      Settles (.running sC ⟨ones (3 * k) ++ L, I, R⟩)
  | 0, _, _, h => h
  | k + 1, L, R, h => by
    have e : ones (3 * (k + 1)) ++ L = I :: I :: I :: (ones (3 * k) ++ L) := by
      rw [Nat.mul_succ]; rfl
    rw [e]
    refine settles_of_run 3 (run_left _ R) ?_
    apply sweep k L (O :: O :: O :: R)
    have e' : zeros (3 * k) ++ O :: O :: O :: R = zeros (3 * (k + 1)) ++ R := by
      rw [Nat.mul_succ, rep_add]; rfl
    rw [e']
    exact h

/-! ## Bounces -/

/-- From the left end to the mark `a + 1` cells out and back to its left with `a + 2` ones
    behind the head. -/
theorem bounce (a : Nat) (y : Fin 2) (r : List (Fin 2))
    (h : Settles (.running sC ⟨ones (a + 2), I, neg y :: r⟩)) :
    F (I :: (zeros a ++ I :: y :: r)) := by
  apply prop a [] (I :: y :: r)
  rw [List.append_nil]
  refine settles_of_run 3 (run_right (ones a) I I (y :: r)) ?_
  exact settles_of_run 3 (run_right (I :: ones a) O y r) h

/-- `a ≡ 1`: the left sweep ends on the last 1 and halts. -/
theorem bounce1 (j : Nat) (y : Fin 2) (r : List (Fin 2)) :
    F (I :: (zeros (3 * j + 1) ++ I :: y :: r)) := by
  apply bounce
  have e : ones (3 * j + 1 + 2) = ones (3 * (j + 1)) ++ [] := by
    rw [List.append_nil, show 3 * j + 1 + 2 = 3 * (j + 1) by omega]
  rw [e]
  apply sweep
  exact settles_of_halts (halts_end0 _)

/-- `a ≡ 2`: the mark moves one cell right. -/
theorem bounce2 (j : Nat) (y : Fin 2) (r : List (Fin 2))
    (h : F (I :: (zeros (3 * j + 5) ++ neg y :: r))) :
    F (I :: (zeros (3 * j + 2) ++ I :: y :: r)) := by
  apply bounce
  have e : ones (3 * j + 2 + 2) = ones (3 * (j + 1)) ++ [I] := by
    rw [show 3 * j + 2 + 2 = 3 * (j + 1) + 1 by omega]
    exact rep_add_nil _ 1 I
  rw [e]
  apply sweep
  refine settles_of_run 3 (run_end1 _) ?_
  have e' : I :: O :: O :: (zeros (3 * (j + 1)) ++ neg y :: r) =
      I :: (zeros (3 * j + 5) ++ neg y :: r) := by
    rw [show 3 * j + 5 = 3 * (j + 1) + 1 + 1 by omega]; rfl
  rw [e']
  exact h

theorem bounce2' (a : Nat) (ha : a % 3 = 2) (y : Fin 2) (r : List (Fin 2))
    (h : F (I :: (zeros (a + 3) ++ neg y :: r))) : F (I :: (zeros a ++ I :: y :: r)) := by
  obtain ⟨j, rfl⟩ : ∃ j, a = 3 * j + 2 := ⟨a / 3, by omega⟩
  exact bounce2 j y r h

/-- `a ≡ 0`: back at the left end with blanks in front. -/
theorem bounce0 (j : Nat) (y : Fin 2) (r : List (Fin 2))
    (h : F (zeros (3 * j + 3) ++ neg y :: r)) :
    F (I :: (zeros (3 * j) ++ I :: y :: r)) := by
  apply bounce
  have e : ones (3 * j + 2) = ones (3 * j) ++ [I, I] := rep_add_nil _ 2 I
  rw [e]
  apply sweep
  exact settles_of_run 3 (run_end2 _) h

/-- A blank first cell: the bounce turns at once and leaves a 1 at the left end. -/
theorem caseA (y : Fin 2) (r : List (Fin 2)) (h : F (I :: O :: O :: neg y :: r)) :
    F (O :: y :: r) :=
  settles_of_run 3 (run_right [] O y r) (settles_of_run 3 (run_end1 (neg y :: r)) h)

/-- The mark walks `k` cells to the next 1, and the two annihilate. -/
theorem travel : ∀ (k a : Nat) (r : List (Fin 2)), a % 3 = 2 →
    F (I :: (zeros (a + 3 * k + 4) ++ r)) → F (I :: (zeros a ++ I :: (zeros k ++ I :: r)))
  | 0, a, r, ha, h => by
    apply bounce2' a ha I r
    rw [show neg I = O from rfl, zeros_snoc]
    exact h
  | k + 1, a, r, ha, h => by
    apply bounce2' a ha O (zeros k ++ I :: r)
    apply travel k (a + 3) r (by omega)
    rw [show a + 3 + 3 * k + 4 = a + 3 * (k + 1) + 4 by omega]
    exact h

/-! ## The closed set -/

theorem classR_zeros (k : Nat) : machineClosed.classR (zeros k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show machineClosed.dR (machineClosed.classR (zeros k)) 0 = 0
    rw [ih]
    rfl

/-- The right automaton on blanks after `1 0^(3j+2)`, read from the far end: state 4. -/
theorem classR_mark (j k : Nat) :
    machineClosed.classR (zeros (3 * j + 2) ++ I :: zeros k) = 4 := by
  induction j with
  | zero =>
    show machineClosed.dR (machineClosed.dR (machineClosed.dR
      (machineClosed.classR (zeros k)) 1) 0) 0 = 4
    rw [classR_zeros]
    rfl
  | succ j ih =>
    rw [show 3 * (j + 1) + 2 = 3 * j + 2 + 1 + 1 + 1 by omega]
    show machineClosed.dR (machineClosed.dR (machineClosed.dR
      (machineClosed.classR (zeros (3 * j + 2) ++ I :: zeros k)) 0) 0) 0 = 4
    rw [ih]
    rfl

/-- The cycler: `1 0^∞` at the left end. -/
theorem cycler (k : Nat) : F (I :: zeros k) := by
  refine ⟨0, ?_⟩
  show machineClosed.nonhalt 0 2 0 (machineClosed.dR (machineClosed.classR (zeros k)) 1) = true
  rw [classR_zeros]
  rfl

/-- The clean bouncer: `1 0^(3j+2) 1 0^∞` at the left end. -/
theorem bouncer (j k : Nat) : F (I :: (zeros (3 * j + 2) ++ I :: zeros k)) := by
  refine ⟨0, ?_⟩
  show machineClosed.nonhalt 0 2 0
    (machineClosed.dR (machineClosed.classR (zeros (3 * j + 2) ++ I :: zeros k)) 1) = true
  rw [classR_mark]
  rfl

/-! ## The frontier -/

/-- The 1s of a word. -/
def cnt : List (Fin 2) → Nat
  | [] => 0
  | x :: r => x.val + cnt r

theorem cnt_zeros (k : Nat) (r : List (Fin 2)) : cnt (zeros k ++ r) = cnt r := by
  induction k with
  | zero => rfl
  | succ k ih => show 0 + cnt (zeros k ++ r) = cnt r; rw [ih, Nat.zero_add]

theorem cnt_O (r : List (Fin 2)) : cnt (O :: r) = cnt r := Nat.zero_add _

theorem cnt_I (r : List (Fin 2)) : cnt (I :: r) = cnt r + 1 := Nat.add_comm _ _

/-- Words that start with a blank, given every word with fewer 1s after its first cell. -/
theorem frontier_O (n : Nat) (ih : ∀ w, cnt w.tail < n → F w) :
    ∀ r, cnt r ≤ n → F (O :: r) := by
  intro r hr
  apply F_cell [O] r
  generalize hy : r.headD O = y
  rcases sym_cases y with rfl | rfl
  · -- `0 0 s`: a new mark, which travels to the first 1 of `s`
    apply caseA O r.tail
    rcases split r.tail with ⟨k, s, hs⟩ | hs
    · rw [hs]
      apply travel k 2 s (by decide)
      apply ih
      show cnt (zeros (2 + 3 * k + 4) ++ s) < n
      have : cnt r = cnt r.tail := by
        cases r with
        | nil => rfl
        | cons x r => simp only [List.headD] at hy; subst hy; exact cnt_O r
      rw [hs, cnt_zeros, cnt_I] at this
      rw [cnt_zeros]
      omega
    · rw [hs]
      exact bouncer 0 r.tail.length
  · -- `0 1 s`: the 1 is absorbed
    apply caseA I r.tail
    apply ih
    show cnt (O :: O :: O :: r.tail) < n
    cases r with
    | nil => simp only [List.headD] at hy; exact absurd hy (by decide)
    | cons x r =>
      simp only [List.headD] at hy
      subst hy
      rw [cnt_I] at hr
      simp only [List.tail, cnt_O]
      omega

/-- Words that start with a 1, given every word with fewer 1s after its first cell. -/
theorem frontier_I (n : Nat) (ih : ∀ w, cnt w.tail < n → F w) :
    ∀ r, cnt r ≤ n → F (I :: r) := by
  intro r hr
  rcases split r with ⟨a, s, rfl⟩ | hr0
  · rw [cnt_zeros, cnt_I] at hr
    rcases mod3 a with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · -- `a ≡ 0`
      apply F_mark
      apply bounce0
      generalize hy : s.headD O = y
      have hs : cnt s = y.val + cnt s.tail := by
        cases s with
        | nil => simp only [List.headD] at hy; subst hy; rfl
        | cons x s => simp only [List.headD] at hy; subst hy; rfl
      rcases sym_cases y with rfl | rfl
      · -- the blank after the mark becomes a 1: a new mark at the left end
        rw [show 3 * j + 3 = (3 * j + 2) + 1 by omega]
        show F (O :: (zeros (3 * j + 2) ++ I :: s.tail))
        apply frontier_O n ih
        rw [cnt_zeros, cnt_I]
        simp only [Fin.val_zero] at hs
        omega
      · apply ih
        show cnt (zeros (3 * j + 2) ++ O :: s.tail) < n
        rw [cnt_zeros, cnt_O]
        simp only [Fin.val_one] at hs
        omega
    · -- `a ≡ 1` halts
      apply F_mark
      exact bounce1 j _ _
    · -- `a ≡ 2`: the mark travels to the next 1
      rcases split s with ⟨k, s', rfl⟩ | hs
      · apply travel k (3 * j + 2) s' (by omega)
        apply ih
        show cnt (zeros (3 * j + 2 + 3 * k + 4) ++ s') < n
        rw [cnt_zeros]
        rw [cnt_zeros, cnt_I] at hr
        omega
      · rw [hs]
        exact bouncer j s.length
  · rw [hr0]
    exact cycler r.length

/-- Every configuration at the left frontier halts or enters the closed set. -/
theorem frontier : ∀ (n : Nat) (w : List (Fin 2)), cnt w.tail < n → F w
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, w, h => by
    have ih : ∀ w, cnt w.tail < n → F w := frontier n
    cases w with
    | nil =>
      exact F_same (w' := [O]) (fun i => by cases i <;> rfl) (frontier_O n ih [] (Nat.zero_le _))
    | cons x r =>
      have hr : cnt r ≤ n := Nat.le_of_lt_succ h
      rcases sym_cases x with rfl | rfl
      · exact frontier_O n ih r hr
      · exact frontier_I n ih r hr

theorem frontier_all (w : List (Fin 2)) : F w := frontier _ w (Nat.lt_succ_self _)

/-! ## The exempt classes -/

theorem blank_of_classL : ∀ L : List (Fin 2), machineClosed.classL L = 0 → L = zeros L.length
  | [], _ => rfl
  | x :: L, h => by
    obtain ⟨hL, _, hdL, _, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have hl : machineClosed.classL L < 11 := machineClosed.classL_lt hL hdL L
    have key : ∀ (a : Fin 11) (x : Fin 2), machineClosed.dL a.val x.val = 0 → a.val = 0 ∧ x = O := by
      decide +kernel
    obtain ⟨ha, hx⟩ := key ⟨_, hl⟩ x h
    subst hx
    exact congrArg (O :: ·) (blank_of_classL L ha)

/-- The classes `machineExempt` marks: a blank under the head, the left half-tape of
    class 0. -/
theorem machineExempt_spec : ∀ (a : Fin 11) (q : Fin 4) (s : Fin 2) (b : Fin 9),
    machineExempt a.val q.val s.val b.val = true → a.val = 0 ∧ s = O := by
  decide +kernel

theorem sameCells_zeros (k : Nat) : SameCells (zeros k) [] :=
  sameCells_append_replicate [] k

/-- `D` on a blank at the left end halts four steps later. -/
theorem halts_D (k : Nat) (r : List (Fin 2)) : Halts machine (.running sD ⟨zeros k, O, r⟩) := by
  refine ⟨4, ?_⟩
  cases k with
  | zero =>
    cases r with
    | nil => rfl
    | cons x r => rcases sym_cases x with rfl | rfl <;> rfl
  | succ k =>
    cases r with
    | nil => rfl
    | cons x r => rcases sym_cases x with rfl | rfl <;> rfl

/-- Every configuration in a class of `machineExempt` halts or enters the closed set. -/
theorem exempt_settles (q : Fin 4) (t : Tape 2)
    (h : (machineClosed.mark machineExempt).inN q t = true) : Settles (.running q t) := by
  rw [Mitm.mark_inN] at h
  obtain ⟨hL, hR, hdL, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hl : machineClosed.classL t.left < 11 := machineClosed.classL_lt hL hdL t.left
  have hr : machineClosed.classR t.right < 9 := machineClosed.classR_lt hR hdR t.right
  obtain ⟨ha, hs⟩ := machineExempt_spec ⟨_, hl⟩ q t.head ⟨_, hr⟩ h
  cases t with
  | mk l hd r =>
    have hs' : hd = O := hs
    subst hs'
    have hl' : l = zeros l.length := blank_of_classL l ha
    rw [hl']
    generalize l.length = k
    rcases state_cases q with rfl | rfl | rfl | rfl
    · exact settles_of_halts ⟨1, rfl⟩
    · -- `B` writes a 1 and steps left onto a `C` at the left end
      cases k with
      | zero =>
        exact settles_of_run 1 (c' := .running sC ⟨[], O, I :: r⟩) rfl (frontier_all (I :: r))
      | succ k =>
        refine settles_of_run 1 (c' := .running sC ⟨zeros k, O, I :: r⟩) rfl ?_
        exact settles_same (t' := ⟨[], O, I :: r⟩) ⟨rfl, sameCells_zeros k, SameCells.refl _⟩
          (frontier_all (I :: r))
    · exact settles_same (t' := ⟨[], O, r⟩) ⟨rfl, sameCells_zeros k, SameCells.refl _⟩
        (frontier_all r)
    · exact settles_of_halts (halts_D k r)

/-! ## The result -/

/-- Run the machine until it halts or enters `machineClosed`, and say which. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check exempt_settles)

/-- `---0LB_1LC0LC_1RD0LA_1RB0RB` halts from a configuration exactly when `decider` says so. -/
theorem decided_table : MachineDecidedBy machine decider :=
  machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check exempt_settles

/-- `machine` is the table of code 64,223,269, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 64223269 := by decide +kernel

/-- The same theorem for the machine of the hole's code. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 64223269) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Seas.S1

#print axioms Decidability.M4N2.Seas.S1.decided
