import Utmost

/-!
# Three (4,2) machines whose loops need no input

`---0LB_1RB1RC_1LA0RD_1LA1RD` (machine #2 of
`decidability/targets/4x2-open.md`) holds a block of `n` ones and, on a tape
that is otherwise blank, trades two of them for three until the block is used
up: `n ↦ (3n + 3)/2` when `n` is odd, and a halt when it is even. From every
`n ≥ 1` it halts, after as many rounds as 2 divides `n + 3`. No closed regular
set and lexicographic rank decide it (section 6 of that note), because the
loop costs nothing: each round moves one cell into the blank half-tape.

It is decided here by a three-part certificate (`Utmost/Exempt.lean`):

- `m2Closed`, a closed set of configurations that never halt (state `B` on a
  blank with nothing but blanks to its right);
- `m2Halting`, the configurations `B:1ᵃ[0]0 1ᵇ` with `b ≥ 1` on a tape that
  is otherwise blank, each of which halts (`M2.halting`), by the macro rules
  of the loop and an induction on how often 2 divides the block;
- `m2Rank`, a rank that falls at every step between configurations outside
  both. With anything but blanks left of the loop, each round uses up one of
  the blank cells before it, and that the rank can count.

`m2_decided` is the result: halting of the machine from every state and every
finite tape is decided by running it until it halts or enters `m2Closed`.

The block of definitions below is the output of the command above it,
unchanged; the rest is the proof that the configurations of `m2Halting` halt.
-/

namespace Decidability.M4N2Free

open Utmost

/-! ## States, symbols and blocks -/

abbrev A : Fin 4 := 0
abbrev B : Fin 4 := 1
abbrev C : Fin 4 := 2
abbrev D : Fin 4 := 3

/-- The blank. -/
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1

/-- A block of `k` ones. -/
abbrev ones (k : Nat) : List (Fin 2) := List.replicate k I

theorem symbol_cases (x : Fin 2) : x = O ∨ x = I := by revert x; decide

theorem ones_append_cons (k : Nat) (L : List (Fin 2)) : ones k ++ I :: L = ones (k + 1) ++ L := by
  rw [replicate_append_cons]
  rfl

theorem ones_snoc (k : Nat) : ones k ++ [I] = ones (k + 1) := by
  rw [ones_append_cons, List.append_nil]

/-- If `2ʲ` divides `3x` it divides `x`. -/
theorem two_pow_dvd_of_three_mul : ∀ (j x : Nat), 2 ^ j ∣ 3 * x → 2 ^ j ∣ x
  | 0, x, _ => by rw [Nat.pow_zero]; exact Nat.one_dvd x
  | j + 1, x, ⟨c, hc⟩ => by
    have hu : 3 * x = 2 * (2 ^ j * c) := by
      rw [hc, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
    obtain ⟨d, hd⟩ := two_pow_dvd_of_three_mul j (x / 2) ⟨c, by omega⟩
    exact ⟨d, by rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc, ← hd]; omega⟩

/-! ## Machine #2 -/

-- utmost rank ---0LB_1RB1RC_1LA0RD_1LA1RD --halting 'B:1*[0]01+' --splits 1 --lean m2
/-- Standard-format TM (4, 2): `---0LB_1RB1RC_1LA0RD_1LA1RD` -/
def m2 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

def m2Closed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 3 4
    [0, 1, 2, 1, 2, 2]
    [0, 1, 2, 1, 3, 3, 3, 3]
    0x1000000010000000100

theorem m2Closed_check : m2Closed.check m2 = true := by decide +kernel

/-- The configurations given as halting: `B:1*[0]01+`. -/
def m2Halting : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 4 0x40000000400

def m2Rank : List Utmost.Level := [
  .ofPacked 4 2 3 4 1 4 0x1 0x1 0x111111 0x11111111 0x431144214311441141114110451200006343552243224412413340404514000073531111826211114133404045000000,
  .ofPacked 4 2 3 4 2 1 0x1 0x3 0x31b1f5 0x9d15d539 0x2013c40c2013341c2213211030100000303000002000314025002000304000000000000000000000a500a000f0000000,
  .ofPacked 4 2 3 4 1 2 0x1 0x1 0x555 0x5555 0x50104051514040000000000100008000000000010000000,
  .ofPacked 4 2 3 4 2 1 0x3 0x1 0x9f93d3 0xd11599f9 0x209f010fa0f0046fa6ffaff00060000020000000200045006000a000400000000000000000000000e000a00040000000,
  .ofPacked 4 2 3 4 1 2 0x1 0x1 0x555 0x5555 0xc08000614200400000000040400040000000000040000000,
  .ofPacked 4 2 3 4 2 1 0x1 0x3 0xb1f939 0x1599d955 0x7500040030506077300220506000000000000000004000600000004000000000000000000000001000000000000000,
  .ofPacked 4 2 3 4 1 3 0x1 0x1 0x9249 0x249249 0x350040000182c0088418000000000000000200000400000000000000000200000000000,
  .ofPacked 4 2 3 4 2 1 0x1 0x1 0xb99999 0x9999d599 0x2000000000004009000000005000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 3 4 1 2 0x1 0x1 0x555 0x5555 0x42000000000000000000000000000000000000000]

theorem m2Rank_check :
    Utmost.Rank.check (m2Closed.exempt m2Halting) m2Rank m2 = true := by decide +kernel

/-- Halting of `m2` from every state and finite tape is decided, by running it until it
    halts or enters the closed set, given that every configuration of `m2Halting` halts. -/
theorem m2_decided_of_halting
    (hH : ∀ q t, (m2Closed.mark m2Halting).inN q t = true → Utmost.HaltsFrom m2 q t) :
    Utmost.MachineDecidedBy m2
      (Utmost.Rank.decideOfReaches m2Closed m2
        (Utmost.Rank.reaches_of_check_halting m2Closed_check m2Rank_check hH)) :=
  Utmost.machineDecidedBy_of_rank_halting m2Closed_check m2Rank_check hH

namespace M2

/-! ### The classes of the certificate

The left automaton has three states: `0` for a blank half-tape, `1` for a
block of ones next to the head with blanks beyond, `2` for anything else. The
right automaton has four: `0` blank, `1` a block of ones, `2` a blank and then
a block of ones, `3` anything else. -/

theorem classL_spec (l : List (Fin 2)) :
    (m2Closed.classL l = 0 → SameCells l []) ∧
      (m2Closed.classL l = 1 → ∃ a, SameCells l (ones (a + 1))) ∧ m2Closed.classL l < 3 := by
  induction l with
  | nil => exact ⟨fun _ => SameCells.refl _, fun h => absurd h (by decide), by decide⟩
  | cons x xs ih =>
    obtain ⟨h0, h1, hlt⟩ := ih
    have hc : m2Closed.classL xs = 0 ∨ m2Closed.classL xs = 1 ∨ m2Closed.classL xs = 2 := by omega
    show (m2Closed.dL (m2Closed.classL xs) x.val = 0 → _) ∧
      (m2Closed.dL (m2Closed.classL xs) x.val = 1 → _) ∧ m2Closed.dL (m2Closed.classL xs) x.val < 3
    rcases hc with hc | hc | hc <;> rcases symbol_cases x with rfl | rfl <;> rw [hc]
    · exact ⟨fun _ => (h0 hc).blank_cons, fun h => absurd h (by decide), by decide⟩
    · exact ⟨fun h => absurd h (by decide), fun _ => ⟨0, (h0 hc).cons I⟩, by decide⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), by decide⟩
    · refine ⟨fun h => absurd h (by decide), fun _ => ?_, by decide⟩
      obtain ⟨a, ha⟩ := h1 hc
      exact ⟨a + 1, ha.cons I⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), by decide⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), by decide⟩

theorem classR_spec (r : List (Fin 2)) :
    (m2Closed.classR r = 0 → SameCells r []) ∧
      (m2Closed.classR r = 1 → ∃ b, SameCells r (ones (b + 1))) ∧
      (m2Closed.classR r = 2 → ∃ b, SameCells r (O :: ones (b + 1))) ∧ m2Closed.classR r < 4 := by
  induction r with
  | nil =>
    exact ⟨fun _ => SameCells.refl _, fun h => absurd h (by decide), fun h => absurd h (by decide),
      by decide⟩
  | cons x xs ih =>
    obtain ⟨h0, h1, _, hlt⟩ := ih
    have hc : m2Closed.classR xs = 0 ∨ m2Closed.classR xs = 1 ∨ m2Closed.classR xs = 2 ∨
        m2Closed.classR xs = 3 := by omega
    show (m2Closed.dR (m2Closed.classR xs) x.val = 0 → _) ∧
      (m2Closed.dR (m2Closed.classR xs) x.val = 1 → _) ∧
      (m2Closed.dR (m2Closed.classR xs) x.val = 2 → _) ∧
      m2Closed.dR (m2Closed.classR xs) x.val < 4
    rcases hc with hc | hc | hc | hc <;> rcases symbol_cases x with rfl | rfl <;> rw [hc]
    · exact ⟨fun _ => (h0 hc).blank_cons, fun h => absurd h (by decide),
        fun h => absurd h (by decide), by decide⟩
    · exact ⟨fun h => absurd h (by decide), fun _ => ⟨0, (h0 hc).cons I⟩,
        fun h => absurd h (by decide), by decide⟩
    · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_, by decide⟩
      obtain ⟨b, hb⟩ := h1 hc
      exact ⟨b, hb.cons O⟩
    · refine ⟨fun h => absurd h (by decide), fun _ => ?_, fun h => absurd h (by decide), by decide⟩
      obtain ⟨b, hb⟩ := h1 hc
      exact ⟨b + 1, hb.cons I⟩
    all_goals
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), by decide⟩

/-- The classes `m2Halting` marks: state `B` on a blank, a blank or a block of
    ones to the left, and a blank followed by a block of ones to the right. -/
theorem m2Halting_spec : ∀ (a : Fin 3) (q : Fin 4) (s : Fin 2) (b : Fin 4),
    m2Halting a.val q.val s.val b.val = true →
      (a.val = 0 ∨ a.val = 1) ∧ q = B ∧ s = O ∧ b.val = 2 := by
  decide

/-! ### The macro rules -/

theorem tA0 : m2.trans A O = .halt := rfl
theorem tA1 : m2.trans A I = .step O .L B := rfl
theorem tB0 : m2.trans B O = .step I .R B := rfl
theorem tB1 : m2.trans B I = .step I .R C := rfl
theorem tC0 : m2.trans C O = .step I .L A := rfl
theorem tC1 : m2.trans C I = .step O .R D := rfl
theorem tD0 : m2.trans D O = .step I .L A := rfl
theorem tD1 : m2.trans D I = .step I .R D := rfl

/-- `B:L[0]0 1ᵇ`: state `B` on the first of two blanks, a block of `b` ones
    after them and blanks beyond, and `L` to the left. -/
def S (L : List (Fin 2)) (b : Nat) : Config 4 2 :=
  .running B (Tape.atR L (O :: O :: ones b))

/-- A hole travels left through a block of ones: `A` erases a one, `B` steps
    back onto the hole's right neighbour, and `C` fills the hole, three steps
    for each cell. -/
theorem hole (k : Nat) (X R : List (Fin 2)) :
    Reaches m2 (.running A (Tape.atL (ones (k + 1) ++ X) R))
      (.running A (Tape.atL (I :: X) (ones k ++ R))) := by
  induction k generalizing R with
  | zero => exact Reaches.refl _ _
  | succ k ih =>
    have s1 := Reaches.atL_left m2 tA1 (ones (k + 1) ++ X) R
    have s2 := Reaches.atL_right m2 tB1 (ones k ++ X) (O :: R)
    have s3 := Reaches.atR_left m2 tC0 (I :: (ones k ++ X)) R
    have s4 := ih (I :: R)
    rw [ones_append_cons] at s4
    exact s1.trans (s2.trans (s3.trans s4))

/-- A round: two ones of the block are traded for three on the left. -/
theorem round (L : List (Fin 2)) (b : Nat) :
    Reaches m2 (S L (b + 3)) (S (I :: I :: I :: L) (b + 1)) := by
  have s1 := Reaches.atR_right m2 tB0 L (O :: ones (b + 3))
  have s2 := Reaches.atR_right m2 tB0 (I :: L) (ones (b + 3))
  have s3 := Reaches.atR_right m2 tB1 (I :: I :: L) (ones (b + 2))
  have s4 := Reaches.atR_right m2 tC1 (I :: I :: I :: L) (ones (b + 1))
  have s5 := Reaches.sweepR m2 D (ones (b + 1)) (all_replicate_of (by decide) _)
    (O :: I :: I :: I :: L) []
  rw [List.append_nil, List.reverse_replicate, List.map_replicate] at s5
  have s6 := Reaches.atR_nil_left m2 tD0 (ones (b + 1) ++ O :: I :: I :: I :: L)
  have s7 := hole b (O :: I :: I :: I :: L) [I]
  have s8 := Reaches.atL_left m2 tA1 (O :: I :: I :: I :: L) (ones b ++ [I])
  rw [ones_snoc] at s7 s8
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))

/-- A block of two: `D` finds no one to run over and `A` reads the cell `C`
    erased. -/
theorem halts_two (L : List (Fin 2)) : Halts m2 (S L 2) := by
  have s1 := Reaches.atR_right m2 tB0 L (O :: ones 2)
  have s2 := Reaches.atR_right m2 tB0 (I :: L) (ones 2)
  have s3 := Reaches.atR_right m2 tB1 (I :: I :: L) (ones 1)
  have s4 := Reaches.atR_right m2 tC1 (I :: I :: I :: L) []
  have s5 := Reaches.atR_nil_left m2 tD0 (O :: I :: I :: I :: L)
  exact (s1.trans (s2.trans (s3.trans (s4.trans s5)))).halts_of
    ⟨1, step_atL_halt m2 tA0 (I :: I :: I :: L) [I]⟩

/-- A block of one, with nothing but a block of ones to the left: `C` adds a
    one and the hole runs through everything, so the loop starts again one
    cell further left. -/
theorem reset (a : Nat) : Reaches m2 (S (ones a) 1) (S [] (a + 3)) := by
  have s1 := Reaches.atR_right m2 tB0 (ones a) (O :: ones 1)
  have s2 := Reaches.atR_right m2 tB0 (I :: ones a) (ones 1)
  have s3 := Reaches.atR_right m2 tB1 (I :: I :: ones a) []
  have s4 := Reaches.atR_nil_left m2 tC0 (I :: I :: I :: ones a)
  have s5 := hole (a + 2) [] [I]
  rw [List.append_nil, ones_snoc] at s5
  have s6 := Reaches.atL_left m2 tA1 [] (ones (a + 3))
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))

/-- `k` rounds. -/
theorem rounds (k : Nat) (L : List (Fin 2)) (r : Nat) :
    Reaches m2 (S L (2 * k + (r + 1))) (S (ones (3 * k) ++ L) (r + 1)) := by
  induction k generalizing L with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add]
    exact Reaches.refl _ _
  | succ k ih =>
    have e1 : 2 * (k + 1) + (r + 1) = (2 * k + r) + 3 := by omega
    have e2 : (2 * k + r) + 1 = 2 * k + (r + 1) := by omega
    have e3 : ones (3 * k) ++ I :: I :: I :: L = ones (3 * (k + 1)) ++ L := by
      rw [ones_append_cons, ones_append_cons, ones_append_cons]
      rfl
    rw [e1, ← e3]
    refine (round L (2 * k + r)).trans ?_
    rw [e2]
    exact ih (I :: I :: I :: L)

theorem halts_even (a k : Nat) : Halts m2 (S (ones a) (2 * k + 2)) :=
  (rounds k (ones a) 1).halts_of (halts_two _)

theorem reaches_odd (a k : Nat) :
    Reaches m2 (S (ones a) (2 * k + 1)) (S [] (3 * k + a + 3)) := by
  have h := rounds k (ones a) 0
  rw [List.replicate_append_replicate] at h
  exact h.trans (reset (3 * k + a))

/-! ### The loop ends

From `B:[0]0 1ⁿ` on a blank tape an even `n` halts and an odd `n` leads to
`B:[0]0 1^((3n+3)/2)`, so `n + 3` is multiplied by `3/2` and has lost a factor
of 2. The induction is on a power of 2 that does not divide `n + 3`. -/

theorem halts_blank : ∀ (j n : Nat), ¬ 2 ^ j ∣ n + 4 → Halts m2 (S [] (n + 1))
  | 0, n, h => absurd (by rw [Nat.pow_zero]; exact Nat.one_dvd _) h
  | j + 1, n, h => by
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · -- `n + 1` is odd
      have e : n + 1 = 2 * (n / 2) + 1 := by omega
      rw [e]
      refine (reaches_odd 0 (n / 2)).halts_of ?_
      refine halts_blank j (3 * (n / 2) + 0 + 2) fun hdvd => h ?_
      have h3 : 2 ^ j ∣ 3 * (n / 2 + 2) := by
        have e' : 3 * (n / 2 + 2) = 3 * (n / 2) + 0 + 2 + 4 := by omega
        rw [e']
        exact hdvd
      obtain ⟨d, hd⟩ := two_pow_dvd_of_three_mul j _ h3
      exact ⟨d, by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 d, ← Nat.mul_assoc, ← hd]; omega⟩
    · -- `n + 1` is even
      have e : n + 1 = 2 * (n / 2) + 2 := by omega
      rw [e]
      exact halts_even 0 (n / 2)

/-- Every configuration `B:1ᵃ[0]0 1ᵇ` with `b ≥ 1`, blank elsewhere, halts. -/
theorem S_halts (a b : Nat) : Halts m2 (S (ones a) (b + 1)) := by
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · have e : b + 1 = 2 * (b / 2) + 1 := by omega
    rw [e]
    refine (reaches_odd a (b / 2)).halts_of ?_
    refine halts_blank (3 * (b / 2) + a + 2 + 4) (3 * (b / 2) + a + 2) fun hdvd => ?_
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (Nat.not_le_of_gt Nat.lt_two_pow_self)
  · have e : b + 1 = 2 * (b / 2) + 2 := by omega
    rw [e]
    exact halts_even a (b / 2)

/-- Every configuration in a class of `m2Halting` halts. -/
theorem halting (q : Fin 4) (t : Tape 2)
    (h : (m2Closed.mark m2Halting).inN q t = true) : HaltsFrom m2 q t := by
  rw [Mitm.mark_inN] at h
  obtain ⟨hl0, hl1, hllt⟩ := classL_spec t.left
  obtain ⟨_, _, hr2, hrlt⟩ := classR_spec t.right
  obtain ⟨ha, rfl, hs, hb⟩ :=
    m2Halting_spec ⟨m2Closed.classL t.left, hllt⟩ q t.head ⟨m2Closed.classR t.right, hrlt⟩ h
  obtain ⟨a, hl⟩ : ∃ a, SameCells t.left (ones a) := by
    rcases ha with ha | ha
    · exact ⟨0, hl0 ha⟩
    · obtain ⟨a, h⟩ := hl1 ha
      exact ⟨a + 1, h⟩
  obtain ⟨b, hr⟩ := hr2 hb
  have same : t.Same (Tape.atR (ones a) (O :: O :: ones (b + 1))) := ⟨hs, hl, hr⟩
  exact (haltsFrom_congr m2 B same).mpr (S_halts a b)

end M2

/-- Halting of `---0LB_1RB1RC_1LA0RD_1LA1RD` from every state and every finite
    tape is decided, by running the machine until it halts or enters
    `m2Closed`. -/
theorem m2_decided :
    MachineDecidedBy m2
      (Rank.decideOfReaches m2Closed m2
        (Rank.reaches_of_check_halting m2Closed_check m2Rank_check M2.halting)) :=
  m2_decided_of_halting M2.halting

end Decidability.M4N2Free
