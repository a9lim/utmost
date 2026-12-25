import Utmost

/-!
# (4,2) machines whose loops need no input

Three machines of cell `(4, 2)` have a loop that goes round on a tape that is
otherwise blank and still ends (machines #2, #4 and #27 of
`decidability/targets/4x2-open.md`):

- `---0LB_1RB1RC_1LA0RD_1LA1RD` and `---0LB_1RB1RC_0LD0RD_1LA1RD` hold a block
  of `n` ones and trade two of them for three: `n ↦ (3n + 3)/2` when `n` is
  odd, and a halt when it is even. From every `n ≥ 1` they halt, after as many
  rounds as 2 divides `n + 3`.
- `---1LB_0RC0RB_1LD1RC_1LD1LA` holds a block of `m` ones before its head and
  trades three for five: `m ↦ (5m + 5)/3` when `m` leaves 2 on division by 3,
  as often as 3 divides `2m + 5`; then it halts, or goes on into what is left
  of the tape.

No closed regular set and lexicographic rank decide any of them (section 6 of
that note), because a round costs nothing: it moves one cell into the blank
half-tape.

Each is decided here by a three-part certificate (`Utmost/Exempt.lean`), for
`K` = 2, 4 and 27:

- `mKClosed`, a closed set of configurations that never halt;
- `mKExempt`, a regular set that cuts the loop, with a proof by the macro
  rules of the machine that every configuration in it halts or enters
  `mKClosed`;
- `mKRank`, a rank that falls at every step between configurations outside
  both.

`mK_decided` is the result: halting of the machine from every state and every
finite tape is decided by running it until it halts or enters `mKClosed`.

For #2 and #4 the exempt set is `B:1ᵃ[0]0 1ᵇ` with `b ≥ 1` on a tape that is
otherwise blank, and all of it halts (`Loop.exempt_halts`). With anything but
blanks left of the loop, each round uses up one of the blank cells before it,
and that the rank can count. The two machines differ in one transition, `C`
on a blank, and to the same effect (`Loop.fill`), so the argument is given
once, for any machine with the transitions they share.

For #27 the exempt set is `B:L[1]111` for every left word `L`: there the loop
is free whatever stands before the block, and the set holds configurations
that halt and configurations that never do. The section on that machine says
how its proof goes.

Each block of definitions below is the output of the command above it,
unchanged.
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

/-! ## The 3/2 loop

`S L b` is the configuration `B:L[0]0 1ᵇ`. A machine with the transitions of
`Loop` takes `S L (b + 3)` to `S (111 L) (b + 1)`, halts from `S L 2`, and
takes `S 1ᵃ 1` to `S [] (a + 3)`. -/

/-- `B:L[0]0 1ᵇ`: state `B` on the first of two blanks, a block of `b` ones
    after them and blanks beyond, and `L` to the left. -/
def S (L : List (Fin 2)) (b : Nat) : Config 4 2 :=
  .running B (Tape.atR L (O :: O :: ones b))

/-- The transitions machines #2 and #4 share, and what `C` does on a blank
    with a one behind it: it fills the blank and leaves `A` on the one. -/
structure Loop (M : TM 4 2) : Prop where
  tA0 : M.trans A O = .halt
  tA1 : M.trans A I = .step O .L B
  tB0 : M.trans B O = .step I .R B
  tB1 : M.trans B I = .step I .R C
  tC1 : M.trans C I = .step O .R D
  tD0 : M.trans D O = .step I .L A
  tD1 : M.trans D I = .step I .R D
  fill : ∀ L R : List (Fin 2), Reaches M (.running C (Tape.atR (I :: L) (O :: R)))
    (.running A (Tape.atL (I :: L) (I :: R)))

namespace Loop

variable {M : TM 4 2} (hM : Loop M)
include hM

/-- A hole travels left through a block of ones: `A` erases a one, `B` steps
    back onto the hole's right neighbour, and `C` has the hole filled. -/
theorem hole (k : Nat) (X R : List (Fin 2)) :
    Reaches M (.running A (Tape.atL (ones (k + 1) ++ X) R))
      (.running A (Tape.atL (I :: X) (ones k ++ R))) := by
  induction k generalizing R with
  | zero => exact Reaches.refl _ _
  | succ k ih =>
    have s1 := Reaches.atL_left M hM.tA1 (ones (k + 1) ++ X) R
    have s2 := Reaches.atL_right M hM.tB1 (ones k ++ X) (O :: R)
    have s3 := hM.fill (ones k ++ X) R
    have s4 := ih (I :: R)
    rw [ones_append_cons] at s4
    exact s1.trans (s2.trans (s3.trans s4))

/-- A round: two ones of the block are traded for three on the left. -/
theorem round (L : List (Fin 2)) (b : Nat) :
    Reaches M (S L (b + 3)) (S (I :: I :: I :: L) (b + 1)) := by
  have s1 := Reaches.atR_right M hM.tB0 L (O :: ones (b + 3))
  have s2 := Reaches.atR_right M hM.tB0 (I :: L) (ones (b + 3))
  have s3 := Reaches.atR_right M hM.tB1 (I :: I :: L) (ones (b + 2))
  have s4 := Reaches.atR_right M hM.tC1 (I :: I :: I :: L) (ones (b + 1))
  have hD : M.loops .R D I = true := by
    unfold TM.loops
    rw [hM.tD1]
    rfl
  have hw : M.write D I = I := by
    unfold TM.write
    rw [hM.tD1]
  have s5 := Reaches.sweepR M D (ones (b + 1)) (all_replicate_of hD _)
    (O :: I :: I :: I :: L) []
  rw [List.append_nil, List.reverse_replicate, List.map_replicate, hw] at s5
  have s6 := Reaches.atR_nil_left M hM.tD0 (ones (b + 1) ++ O :: I :: I :: I :: L)
  have s7 := hM.hole b (O :: I :: I :: I :: L) [I]
  have s8 := Reaches.atL_left M hM.tA1 (O :: I :: I :: I :: L) (ones b ++ [I])
  rw [ones_snoc] at s7 s8
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))

/-- A block of two: `D` finds no one to run over and `A` reads the cell `C`
    erased. -/
theorem halts_two (L : List (Fin 2)) : Halts M (S L 2) := by
  have s1 := Reaches.atR_right M hM.tB0 L (O :: ones 2)
  have s2 := Reaches.atR_right M hM.tB0 (I :: L) (ones 2)
  have s3 := Reaches.atR_right M hM.tB1 (I :: I :: L) (ones 1)
  have s4 := Reaches.atR_right M hM.tC1 (I :: I :: I :: L) []
  have s5 := Reaches.atR_nil_left M hM.tD0 (O :: I :: I :: I :: L)
  exact (s1.trans (s2.trans (s3.trans (s4.trans s5)))).halts_of
    ⟨1, step_atL_halt M hM.tA0 (I :: I :: I :: L) [I]⟩

/-- A block of one, with nothing but a block of ones to the left: `C` has a
    one added and the hole runs through everything, so the loop starts again
    one cell further left. -/
theorem reset (a : Nat) : Reaches M (S (ones a) 1) (S [] (a + 3)) := by
  have s1 := Reaches.atR_right M hM.tB0 (ones a) (O :: ones 1)
  have s2 := Reaches.atR_right M hM.tB0 (I :: ones a) (ones 1)
  have s3 := Reaches.atR_right M hM.tB1 (I :: I :: ones a) []
  have s4 := hM.fill (I :: I :: ones a) []
  have s5 := hM.hole (a + 2) [] [I]
  rw [List.append_nil, ones_snoc] at s5
  have s6 := Reaches.atL_left M hM.tA1 [] (ones (a + 3))
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))

/-- `k` rounds. -/
theorem rounds (k : Nat) (L : List (Fin 2)) (r : Nat) :
    Reaches M (S L (2 * k + (r + 1))) (S (ones (3 * k) ++ L) (r + 1)) := by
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
    refine (hM.round L (2 * k + r)).trans ?_
    rw [e2]
    exact ih (I :: I :: I :: L)

theorem halts_even (a k : Nat) : Halts M (S (ones a) (2 * k + 2)) :=
  (hM.rounds k (ones a) 1).halts_of (hM.halts_two _)

theorem reaches_odd (a k : Nat) :
    Reaches M (S (ones a) (2 * k + 1)) (S [] (3 * k + a + 3)) := by
  have h := hM.rounds k (ones a) 0
  rw [List.replicate_append_replicate] at h
  exact h.trans (hM.reset (3 * k + a))

/-- From `B:[0]0 1ⁿ` on a blank tape an even `n` halts and an odd `n` leads to
    `B:[0]0 1^((3n+3)/2)`, so `n + 3` is multiplied by `3/2` and has lost a
    factor of 2. The induction is on a power of 2 that does not divide
    `n + 3`. -/
theorem halts_blank : ∀ (j n : Nat), ¬ 2 ^ j ∣ n + 4 → Halts M (S [] (n + 1))
  | 0, n, h => absurd (by rw [Nat.pow_zero]; exact Nat.one_dvd _) h
  | j + 1, n, h => by
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · -- `n + 1` is odd
      have e : n + 1 = 2 * (n / 2) + 1 := by omega
      rw [e]
      refine (hM.reaches_odd 0 (n / 2)).halts_of ?_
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
      exact hM.halts_even 0 (n / 2)

/-- Every configuration `B:1ᵃ[0]0 1ᵇ` with `b ≥ 1`, blank elsewhere, halts. -/
theorem S_halts (a b : Nat) : Halts M (S (ones a) (b + 1)) := by
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · have e : b + 1 = 2 * (b / 2) + 1 := by omega
    rw [e]
    refine (hM.reaches_odd a (b / 2)).halts_of ?_
    refine hM.halts_blank (3 * (b / 2) + a + 2 + 4) (3 * (b / 2) + a + 2) fun hdvd => ?_
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (Nat.not_le_of_gt Nat.lt_two_pow_self)
  · have e : b + 1 = 2 * (b / 2) + 2 := by omega
    rw [e]
    exact hM.halts_even a (b / 2)

end Loop

/-! ## The classes of the certificate

Both machines get the same side automata, closed set and exempt set. The left
automaton has three states: `0` for a blank half-tape, `1` for a block of ones
next to the head with blanks beyond, `2` for anything else. The right
automaton has four: `0` blank, `1` a block of ones, `2` a blank and then a
block of ones, `3` anything else. -/

/-- The closed set `utmost rank` finds for both machines, over the product of
    its own side automata and those of the pattern `B:1*[0]01+`. -/
def loopClosed : Mitm :=
  Mitm.ofTables 4 2 3 4
    [0, 1, 2, 1, 2, 2]
    [0, 1, 2, 1, 3, 3, 3, 3]
    0x1000000010000000100

/-- The classes of the pattern `B:1*[0]01+` over those automata. -/
def loopExempt : Nat → Nat → Nat → Nat → Bool :=
  Mitm.marksOfBits 4 2 4 0x40000000400

theorem classL_spec (l : List (Fin 2)) :
    (loopClosed.classL l = 0 → SameCells l []) ∧
      (loopClosed.classL l = 1 → ∃ a, SameCells l (ones (a + 1))) ∧ loopClosed.classL l < 3 := by
  induction l with
  | nil => exact ⟨fun _ => SameCells.refl _, fun h => absurd h (by decide), by decide⟩
  | cons x xs ih =>
    obtain ⟨h0, h1, hlt⟩ := ih
    have hc : loopClosed.classL xs = 0 ∨ loopClosed.classL xs = 1 ∨ loopClosed.classL xs = 2 := by
      omega
    show (loopClosed.dL (loopClosed.classL xs) x.val = 0 → _) ∧
      (loopClosed.dL (loopClosed.classL xs) x.val = 1 → _) ∧
      loopClosed.dL (loopClosed.classL xs) x.val < 3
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
    (loopClosed.classR r = 0 → SameCells r []) ∧
      (loopClosed.classR r = 1 → ∃ b, SameCells r (ones (b + 1))) ∧
      (loopClosed.classR r = 2 → ∃ b, SameCells r (O :: ones (b + 1))) ∧
      loopClosed.classR r < 4 := by
  induction r with
  | nil =>
    exact ⟨fun _ => SameCells.refl _, fun h => absurd h (by decide), fun h => absurd h (by decide),
      by decide⟩
  | cons x xs ih =>
    obtain ⟨h0, h1, _, hlt⟩ := ih
    have hc : loopClosed.classR xs = 0 ∨ loopClosed.classR xs = 1 ∨ loopClosed.classR xs = 2 ∨
        loopClosed.classR xs = 3 := by omega
    show (loopClosed.dR (loopClosed.classR xs) x.val = 0 → _) ∧
      (loopClosed.dR (loopClosed.classR xs) x.val = 1 → _) ∧
      (loopClosed.dR (loopClosed.classR xs) x.val = 2 → _) ∧
      loopClosed.dR (loopClosed.classR xs) x.val < 4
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

/-- The classes `loopExempt` marks: state `B` on a blank, a blank or a block
    of ones to the left, and a blank followed by a block of ones to the right. -/
theorem loopExempt_spec : ∀ (a : Fin 3) (q : Fin 4) (s : Fin 2) (b : Fin 4),
    loopExempt a.val q.val s.val b.val = true →
      (a.val = 0 ∨ a.val = 1) ∧ q = B ∧ s = O ∧ b.val = 2 := by
  decide

/-- Every configuration in a class of `loopExempt` halts, on a machine with
    the transitions of `Loop`. -/
theorem Loop.exempt_halts {M : TM 4 2} (hM : Loop M) (q : Fin 4) (t : Tape 2)
    (h : (loopClosed.mark loopExempt).inN q t = true) : HaltsFrom M q t := by
  rw [Mitm.mark_inN] at h
  obtain ⟨hl0, hl1, hllt⟩ := classL_spec t.left
  obtain ⟨_, _, hr2, hrlt⟩ := classR_spec t.right
  obtain ⟨ha, rfl, hs, hb⟩ :=
    loopExempt_spec ⟨loopClosed.classL t.left, hllt⟩ q t.head ⟨loopClosed.classR t.right, hrlt⟩ h
  obtain ⟨a, hl⟩ : ∃ a, SameCells t.left (ones a) := by
    rcases ha with ha | ha
    · exact ⟨0, hl0 ha⟩
    · obtain ⟨a, h⟩ := hl1 ha
      exact ⟨a + 1, h⟩
  obtain ⟨b, hr⟩ := hr2 hb
  have same : t.Same (Tape.atR (ones a) (O :: O :: ones (b + 1))) := ⟨hs, hl, hr⟩
  exact (haltsFrom_congr M B same).mpr (hM.S_halts a b)

/-! ## Machine #2 -/

-- utmost rank ---0LB_1RB1RC_1LA0RD_1LA1RD --exempt 'B:1*[0]01+' --splits 1 --lean m2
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

/-- The configurations exempted from the rank: `B:1*[0]01+`. -/
def m2Exempt : Nat → Nat → Nat → Nat → Bool :=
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
    Utmost.Rank.check (m2Closed.exempt m2Exempt) m2Rank m2 = true := by decide +kernel

/-- Halting of `m2` from every state and finite tape is decided, by running it until it
    halts or enters the closed set, given that every configuration of `m2Exempt` does one
    of the two. -/
theorem m2_decided_of_exempt
    (hE : ∀ q t, (m2Closed.mark m2Exempt).inN q t = true →
      Utmost.Rank.Reaches m2 (Utmost.Rank.settled m2Closed) (.running q t)) :
    Utmost.MachineDecidedBy m2
      (Utmost.Rank.decideOfReaches m2Closed m2
        (Utmost.Rank.reaches_of_check_exempt m2Closed_check m2Rank_check hE)) :=
  Utmost.machineDecidedBy_of_rank_exempt m2Closed_check m2Rank_check hE

/-- `C` on a blank writes a one and steps left as `A`. -/
theorem m2_loop : Loop m2 where
  tA0 := rfl
  tA1 := rfl
  tB0 := rfl
  tB1 := rfl
  tC1 := rfl
  tD0 := rfl
  tD1 := rfl
  fill L R := Reaches.atR_left m2 (q := C) (a := O) (w := I) (q' := A) rfl (I :: L) R

/-- Halting of `---0LB_1RB1RC_1LA0RD_1LA1RD` from every state and every finite
    tape is decided, by running the machine until it halts or enters
    `m2Closed`. -/
theorem m2_decided :
    MachineDecidedBy m2
      (Rank.decideOfReaches m2Closed m2
        (Rank.reaches_of_check_halting m2Closed_check m2Rank_check m2_loop.exempt_halts)) :=
  machineDecidedBy_of_rank_halting m2Closed_check m2Rank_check m2_loop.exempt_halts

/-! ## Machine #4 -/

-- utmost rank ---0LB_1RB1RC_0LD0RD_1LA1RD --exempt 'B:1*[0]01+' --splits 1 --lean m4
/-- Standard-format TM (4, 2): `---0LB_1RB1RC_0LD0RD_1LA1RD` -/
def m4 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

def m4Closed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 3 4
    [0, 1, 2, 1, 2, 2]
    [0, 1, 2, 1, 3, 3, 3, 3]
    0x1000000010000000100

theorem m4Closed_check : m4Closed.check m4 = true := by decide +kernel

/-- The configurations exempted from the rank: `B:1*[0]01+`. -/
def m4Exempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 4 0x40000000400

def m4Rank : List Utmost.Level := [
  .ofPacked 4 2 3 4 1 3 0x1 0x1 0x9249 0x249249 0x6db6db6db6db6db6d871c0006636ca6e46cc66d63070e00066b2498b249266d630700000,
  .ofPacked 4 2 3 4 2 1 0x1 0x1 0x13bb79 0x9f9fd5b3 0x221333136611ff572215221030100000152033402200334025002000305000005200000000000000a300a000f0000000,
  .ofPacked 4 2 3 4 1 3 0x1 0x1 0x9249 0x249249 0xc00100000201400000080000c0000000000000000000000,
  .ofPacked 4 2 3 4 2 1 0x1 0x3 0x1f3b31 0xf1f5bf75 0x20000000664445c4a084a0400000000020000400320001002000a0000000000020000000000000002000200000000000,
  .ofPacked 4 2 3 4 1 2 0x1 0x1 0x555 0x5555 0x4060805040004000808000a0800080008000000080004000,
  .ofPacked 4 2 3 4 2 1 0x1 0x3 0x31f919 0x15919f15 0x213140340031103112310230103000007000400000005100f00000005000000000000000000000001000000000000000,
  .ofPacked 4 2 3 4 1 3 0x1 0x1 0x9249 0x249249 0x49009008049049048008000000800000240400000600000a00000000000400000000000,
  .ofPacked 4 2 3 4 2 1 0x1 0x1 0x9f9999 0x119999d3 0x1884108c00a0108c18ac0aa0108000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 3 4 1 2 0x1 0x1 0x555 0x5555 0x10200000000000000000000000000000000000000,
  .ofPacked 4 2 3 4 2 1 0x1 0x3 0xb39999 0x1599d955 0x577540640030406067300330406000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 3 4 1 3 0x1 0x1 0x9249 0x249249 0x2ac013030410680040810000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 3 4 2 1 0x1 0x1 0xb99999 0x9999d199 0x52000400000004005000000005000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 3 4 1 3 0x1 0x1 0x9249 0x249249 0x80008000018100000000000000000000000000000000000000000000000000000000000]

theorem m4Rank_check :
    Utmost.Rank.check (m4Closed.exempt m4Exempt) m4Rank m4 = true := by decide +kernel

/-- Halting of `m4` from every state and finite tape is decided, by running it until it
    halts or enters the closed set, given that every configuration of `m4Exempt` does one
    of the two. -/
theorem m4_decided_of_exempt
    (hE : ∀ q t, (m4Closed.mark m4Exempt).inN q t = true →
      Utmost.Rank.Reaches m4 (Utmost.Rank.settled m4Closed) (.running q t)) :
    Utmost.MachineDecidedBy m4
      (Utmost.Rank.decideOfReaches m4Closed m4
        (Utmost.Rank.reaches_of_check_exempt m4Closed_check m4Rank_check hE)) :=
  Utmost.machineDecidedBy_of_rank_exempt m4Closed_check m4Rank_check hE

/-- `C` on a blank leaves it and steps left as `D`, which steps back over the
    one, writes a one on the blank and steps left as `A`. -/
theorem m4_loop : Loop m4 where
  tA0 := rfl
  tA1 := rfl
  tB0 := rfl
  tB1 := rfl
  tC1 := rfl
  tD0 := rfl
  tD1 := rfl
  fill L R :=
    (Reaches.atR_left m4 (q := C) (a := O) (w := O) (q' := D) rfl (I :: L) R).trans
      ((Reaches.atL_right m4 (q := D) (a := I) (w := I) (q' := D) rfl L (O :: R)).trans
        (Reaches.atR_left m4 (q := D) (a := O) (w := I) (q' := A) rfl (I :: L) R))

/-- Halting of `---0LB_1RB1RC_0LD0RD_1LA1RD` from every state and every finite
    tape is decided, by running the machine until it halts or enters
    `m4Closed`. -/
theorem m4_decided :
    MachineDecidedBy m4
      (Rank.decideOfReaches m4Closed m4
        (Rank.reaches_of_check_halting m4Closed_check m4Rank_check m4_loop.exempt_halts)) :=
  machineDecidedBy_of_rank_halting m4Closed_check m4Rank_check m4_loop.exempt_halts

/-! ## Machine #27

`---1LB_0RC0RB_1LD1RC_1LD1LA` trades three ones for five. With `B` on a one,
`L` to its left and a block of ones to its right, `B` erases the block, `C`
puts a one two cells beyond its end and `D` refills it on the way back
(`M27.pass`), which leaves `D` on the nearest cell of `L` with a longer block
behind it: the configuration `M27.T L N`. What `D` finds there decides what
comes next.

- A blank: `D` fills it and goes on (`T_zero`). If nothing but blanks is
  left, `D` writes ones for ever; that is the closed set.
- A single one: `A` reads the blank after it and the machine halts.
- Three ones: another pass, with five more in the block (`T_three`).
- Two ones and a blank `0 1 1`: `B` turns on the blank, `C` runs to the far
  end of the block, and `B` restarts three cells in from it (`T_two`,
  `Q_succ`). The blank is still there, with a block of ones before it that
  is as long as the block behind `D` was.

The last case is the loop that needs no input. A block of `m` ones before a
blank is used up three at a time; on the remainder 2 it comes back with
`(5m + 5)/3`, so `2m + 5` is multiplied by `5/3`, and that can happen only as
often as 3 divides `2m + 5` (`settles_block`). On the remainder 1 the machine
halts and on 0 the blank is filled, so the left word has lost its nearest
blank and everything before it. Induction on the left word (`settles_T`) then
shows that every `T L N` halts or enters the closed set.

The exempt set is `B:L[1]111` for every `L`, which one pass takes to
`T L 6`. Unlike the loop of #2 and #4 it holds configurations that halt and
configurations that never do, and with a blank `L` the two are not told apart
by any finite automaton (`decidability/targets/4x2-open.md`, section 6). So
the third part of this certificate is a set whose runs halt *or enter the
closed set*, and the proof says which only up to the induction. -/

/-- If `3ʲ` divides `5x` it divides `x`. -/
theorem three_pow_dvd_of_five_mul : ∀ (j x : Nat), 3 ^ j ∣ 5 * x → 3 ^ j ∣ x
  | 0, x, _ => by rw [Nat.pow_zero]; exact Nat.one_dvd x
  | j + 1, x, ⟨c, hc⟩ => by
    have hu : 5 * x = 3 * (3 ^ j * c) := by
      rw [hc, Nat.pow_succ, Nat.mul_comm (3 ^ j) 3, Nat.mul_assoc]
    obtain ⟨d, hd⟩ := three_pow_dvd_of_five_mul j (x / 3) ⟨c, by omega⟩
    exact ⟨d, by rw [Nat.pow_succ, Nat.mul_comm (3 ^ j) 3, Nat.mul_assoc, ← hd]; omega⟩

-- utmost rank ---1LB_0RC0RB_1LD1RC_1LD1LA --exempt 'B:.*[1]111' --splits 1 --lean m27
/-- Standard-format TM (4, 2): `---1LB_0RC0RB_1LD1RC_1LD1LA` -/
def m27 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

def m27Closed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 2 5
    [0, 1, 1, 1]
    [0, 1, 2, 3, 2, 2, 2, 4, 2, 2]
    0x7c1f00000

theorem m27Closed_check : m27Closed.check m27 = true := by decide +kernel

/-- The configurations exempted from the rank: `B:.*[1]111`. -/
def m27Exempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 5 0x800000000080000

def m27Rank : List Utmost.Level := [
  .ofPacked 4 2 2 5 1 4 0x1 0x1 0x1111 0x1111111111 0x22228222232222222222062542222322276000001111100000222220000003221222202223300000,
  .ofPacked 4 2 2 5 2 1 0x3 0x3 0x3b13 0x1d1d97ddd5 0x11310113501131133334003003333091300000000000000000113330000000300333309130000000,
  .ofPacked 4 2 2 5 1 4 0x1 0x1 0x1111 0x1111111111 0x777109a800213119a9b1000001040051500000000000000000214000000000000105006160000000,
  .ofPacked 4 2 2 5 2 1 0x3 0x1 0x5b13 0x99b9d959f3 0x500040009a970000f002009000009000000000000000000020000000000300200000200000000,
  .ofPacked 4 2 2 5 3 1 0x7 0x7 0x5480eda07 0x2231149c462311f0c462261 0x148000000000000000150004e340000000000680000000000000800000000000180000000000000000000000000000000000000000000920000000000000000000000000000001c00000000000da000000000000000000,
  .ofPacked 4 2 2 5 1 3 0x1 0x1 0x249 0x9249249 0x1000005118002000180000000000000000005000000000000000000000]

theorem m27Rank_check :
    Utmost.Rank.check (m27Closed.exempt m27Exempt) m27Rank m27 = true := by decide +kernel

/-- Halting of `m27` from every state and finite tape is decided, by running it until it
    halts or enters the closed set, given that every configuration of `m27Exempt` does one
    of the two. -/
theorem m27_decided_of_exempt
    (hE : ∀ q t, (m27Closed.mark m27Exempt).inN q t = true →
      Utmost.Rank.Reaches m27 (Utmost.Rank.settled m27Closed) (.running q t)) :
    Utmost.MachineDecidedBy m27
      (Utmost.Rank.decideOfReaches m27Closed m27
        (Utmost.Rank.reaches_of_check_exempt m27Closed_check m27Rank_check hE)) :=
  Utmost.machineDecidedBy_of_rank_exempt m27Closed_check m27Rank_check hE

namespace M27

/-- A block of `k` blanks. -/
abbrev zeros (k : Nat) : List (Fin 2) := List.replicate k O

theorem tA0 : m27.trans A O = .halt := rfl
theorem tA1 : m27.trans A I = .step I .L B := rfl
theorem tB0 : m27.trans B O = .step O .R C := rfl
theorem tB1 : m27.trans B I = .step O .R B := rfl
theorem tC0 : m27.trans C O = .step I .L D := rfl
theorem tC1 : m27.trans C I = .step I .R C := rfl
theorem tD0 : m27.trans D O = .step I .L D := rfl
theorem tD1 : m27.trans D I = .step I .L A := rfl

/-- `D` on the nearest cell of `L`, a block of `N` ones to its right and
    blanks beyond. -/
def T (L : List (Fin 2)) (N : Nat) : Config 4 2 := .running D (Tape.atL L (ones N))

/-- `B` on a one, `L` to its left, `n` ones to its right and blanks beyond. -/
def Rc (L : List (Fin 2)) (n : Nat) : Config 4 2 := .running B (Tape.atL (I :: L) (ones n))

/-- `B` on a blank, `X` to its left, `N + 2` ones to its right and blanks
    beyond. -/
def Q (X : List (Fin 2)) (N : Nat) : Config 4 2 :=
  .running B (Tape.atL (O :: X) (ones (N + 2)))

/-! ### Macro rules -/

/-- A pass: `B` erases the block to its end, `C` puts a one two cells beyond
    it, and `D` refills everything on its way back. -/
theorem pass (L : List (Fin 2)) (n : Nat) : Reaches m27 (Rc L n) (T L (n + 3)) := by
  have hB : m27.loops .R B I = true := rfl
  have hD : m27.loops .L D O = true := rfl
  have s1 : Reaches m27 (Rc L n) (.running B (Tape.atR (zeros (n + 1) ++ L) [])) := by
    have h := Reaches.sweepR m27 B (ones (n + 1)) (all_replicate_of hB _) L []
    rw [List.append_nil, List.reverse_replicate, List.map_replicate] at h
    exact h
  have s2 : Reaches m27 (.running B (Tape.atR (zeros (n + 1) ++ L) []))
      (.running C (Tape.atR (O :: (zeros (n + 1) ++ L)) [])) :=
    Reaches.atR_right m27 tB0 (zeros (n + 1) ++ L) []
  have s3 := Reaches.atR_nil_left m27 tC0 (O :: (zeros (n + 1) ++ L))
  have s4 : Reaches m27 (.running D (Tape.atL (O :: (zeros (n + 1) ++ L)) [I]))
      (T L (n + 3)) := by
    have h := Reaches.sweepL m27 D (zeros (n + 2)) (all_replicate_of hD _) L [I]
    rw [List.reverse_replicate, List.map_replicate] at h
    have h' : Reaches m27 (.running D (Tape.atL (O :: (zeros (n + 1) ++ L)) [I]))
        (.running D (Tape.atL L (ones (n + 2) ++ [I]))) := h
    rw [ones_snoc] at h'
    exact h'
  exact s1.trans (s2.trans (s3.trans s4))

/-- `D` on a blank fills it and steps on. -/
theorem T_zero (L : List (Fin 2)) (N : Nat) : Reaches m27 (T (O :: L) N) (T L (N + 1)) :=
  Reaches.atL_left m27 tD0 L (ones N)

theorem A_halts (L R : List (Fin 2)) : Halts m27 (.running A (Tape.atL (O :: L) R)) :=
  ⟨1, step_atL_halt m27 tA0 L R⟩

/-- A single one before a blank: `A` reads the blank. -/
theorem T_one_halts (L : List (Fin 2)) (N : Nat) : Halts m27 (T (I :: O :: L) N) :=
  (Reaches.atL_left m27 tD1 (O :: L) (ones N)).halts_of (A_halts L _)

/-- The same at the end of the left word. -/
theorem T_one_nil_halts (N : Nat) : Halts m27 (T [I] N) :=
  (Reaches.atL_left m27 tD1 [] (ones N)).halts_of (A_halts [] (I :: ones N))

/-- Three ones: `D`, `A` and `B` step in, and `B` makes a pass. -/
theorem T_three (L : List (Fin 2)) (N : Nat) :
    Reaches m27 (T (I :: I :: I :: L) N) (T L (N + 5)) :=
  (Reaches.atL_left m27 tD1 (I :: I :: L) (ones N)).trans
    ((Reaches.atL_left m27 tA1 (I :: L) (I :: ones N)).trans (pass L (N + 2)))

/-- Two ones before a blank: `D` and `A` step in and `B` reads the blank. -/
theorem T_two (X : List (Fin 2)) (N : Nat) : Reaches m27 (T (I :: I :: O :: X) N) (Q X N) :=
  (Reaches.atL_left m27 tD1 (I :: O :: X) (ones N)).trans
    (Reaches.atL_left m27 tA1 (O :: X) (I :: ones N))

/-- The same at the end of the left word. -/
theorem T_two_nil (N : Nat) : Reaches m27 (T [I, I] N) (Q [] N) :=
  (Reaches.atL_left m27 tD1 [I] (ones N)).trans (Reaches.atL_left m27 tA1 [] (I :: ones N))

/-- From the blank `B` turns, `C` runs to the far end of the block and adds a
    one, and `D`, `A`, `B` step back in, which leaves `B` three cells from
    the end. -/
theorem Q_step (X : List (Fin 2)) (N : Nat) :
    Reaches m27 (Q X N) (.running B (Tape.atL (ones N ++ O :: X) (ones 3))) := by
  have hC : m27.loops .R C I = true := rfl
  have s1 := Reaches.atL_right m27 tB0 X (ones (N + 2))
  have s2 : Reaches m27 (.running C (Tape.atR (O :: X) (ones (N + 2))))
      (.running C (Tape.atR (ones (N + 2) ++ O :: X) [])) := by
    have h := Reaches.sweepR m27 C (ones (N + 2)) (all_replicate_of hC _) (O :: X) []
    rw [List.append_nil, List.reverse_replicate, List.map_replicate] at h
    exact h
  have s3 := Reaches.atR_nil_left m27 tC0 (ones (N + 2) ++ O :: X)
  have s4 : Reaches m27 (.running D (Tape.atL (ones (N + 2) ++ O :: X) [I]))
      (.running A (Tape.atL (I :: (ones N ++ O :: X)) [I, I])) :=
    Reaches.atL_left m27 tD1 (I :: (ones N ++ O :: X)) [I]
  have s5 := Reaches.atL_left m27 tA1 (ones N ++ O :: X) [I, I]
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

/-- With a block of `k + 3` ones behind the blank, the restart is a pass with
    `k` ones before `B`. -/
theorem Q_succ (X : List (Fin 2)) (k : Nat) :
    Reaches m27 (Q X (k + 1)) (T (ones k ++ O :: X) 6) :=
  (Q_step X (k + 1)).trans (pass (ones k ++ O :: X) 3)

/-- With a block of two, `B` comes back to the blank and turns again. -/
theorem Q_zero (X : List (Fin 2)) : Reaches m27 (Q X 0) (T (O :: X) 6) :=
  (Q_step X 0).trans (Q_succ X 0)

/-- `k` passes through a block of ones: three cells for five. -/
theorem block (X : List (Fin 2)) (r : Nat) : ∀ (k n : Nat),
    Reaches m27 (T (ones (3 * k + r) ++ X) n) (T (ones r ++ X) (n + 5 * k))
  | 0, n => by
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    exact Reaches.refl _ _
  | k + 1, n => by
    have e1 : ones (3 * (k + 1) + r) ++ X = I :: I :: I :: (ones (3 * k + r) ++ X) := by
      have e : 3 * (k + 1) + r = (3 * k + r) + 3 := by omega
      rw [e]
      rfl
    have e2 : n + 5 * (k + 1) = (n + 5) + 5 * k := by omega
    rw [e1, e2]
    exact (T_three _ n).trans (block X r k (n + 5))

/-! ### Every `T L N` halts or enters the closed set -/

/-- The run from `c` halts or enters the closed set. -/
abbrev Settles (c : Config 4 2) : Prop := Rank.Reaches m27 (Rank.settled m27Closed) c

theorem settles_of_reaches {c c' : Config 4 2} (h : Reaches m27 c c') (h' : Settles c') :
    Settles c :=
  Rank.reaches_of_reaches h h'

theorem settles_of_halts {c : Config 4 2} (h : Halts m27 c) : Settles c :=
  Rank.reaches_settled_of_halts m27Closed m27 c h

/-- The left automaton has two states: `0` for a blank half-tape and `1` for
    any other. -/
theorem classL_lt (l : List (Fin 2)) : m27Closed.classL l < 2 := by
  induction l with
  | nil => decide
  | cons x xs ih =>
    have hc : m27Closed.classL xs = 0 ∨ m27Closed.classL xs = 1 := by omega
    show m27Closed.dL (m27Closed.classL xs) x.val < 2
    rcases hc with hc | hc <;> rcases symbol_cases x with rfl | rfl <;> rw [hc] <;> decide

/-- The right automaton has five states: `0` blank, `1`, `3` and `4` a block
    of one, two and three ones, and `2` anything else. -/
theorem classR_spec (r : List (Fin 2)) :
    (m27Closed.classR r = 0 → SameCells r []) ∧
      (m27Closed.classR r = 1 → SameCells r (ones 1)) ∧
      (m27Closed.classR r = 3 → SameCells r (ones 2)) ∧
      (m27Closed.classR r = 4 → SameCells r (ones 3)) ∧ m27Closed.classR r < 5 := by
  induction r with
  | nil =>
    exact ⟨fun _ => SameCells.refl _, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), by decide⟩
  | cons x xs ih =>
    obtain ⟨h0, h1, h3, _, hlt⟩ := ih
    have hc : m27Closed.classR xs = 0 ∨ m27Closed.classR xs = 1 ∨ m27Closed.classR xs = 2 ∨
        m27Closed.classR xs = 3 ∨ m27Closed.classR xs = 4 := by omega
    show (m27Closed.dR (m27Closed.classR xs) x.val = 0 → _) ∧
      (m27Closed.dR (m27Closed.classR xs) x.val = 1 → _) ∧
      (m27Closed.dR (m27Closed.classR xs) x.val = 3 → _) ∧
      (m27Closed.dR (m27Closed.classR xs) x.val = 4 → _) ∧
      m27Closed.dR (m27Closed.classR xs) x.val < 5
    rcases hc with hc | hc | hc | hc | hc <;> rcases symbol_cases x with rfl | rfl <;> rw [hc]
    · exact ⟨fun _ => (h0 hc).blank_cons, fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), by decide⟩
    · exact ⟨fun h => absurd h (by decide), fun _ => (h0 hc).cons I,
        fun h => absurd h (by decide), fun h => absurd h (by decide), by decide⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), by decide⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => (h1 hc).cons I, fun h => absurd h (by decide), by decide⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), by decide⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), by decide⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), by decide⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun _ => (h3 hc).cons I, by decide⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), by decide⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), by decide⟩

/-- The closed set holds state `D` on a blank with nothing but blanks to its
    left, whatever is to the right. -/
theorem closed_D_blank : ∀ b : Fin 5, m27Closed.nonhalt 0 3 0 b.val = true := by decide

/-- With a blank left word, `D` writes ones for ever. -/
theorem settles_T_nil (N : Nat) : Settles (T [] N) := by
  refine ⟨0, ?_⟩
  obtain ⟨_, _, _, _, hlt⟩ := classR_spec (ones N)
  exact closed_D_blank ⟨m27Closed.classR (ones N), hlt⟩

/-- The loop that needs no input. A block of `m` ones before a blank, with a
    block of six behind `D`, comes back as a block of `(5m + 5)/3` when `m`
    leaves 2 on division by 3, so `2m + 5` is multiplied by `5/3` and has
    lost a factor of 3. On the other remainders the machine halts, or fills
    the blank and goes on into `X`. The induction is on a power of 3 that
    does not divide `2m + 5`. -/
theorem settles_block (X : List (Fin 2)) (hX : ∀ n, Settles (T X n)) :
    ∀ (j m : Nat), ¬ 3 ^ j ∣ 2 * m + 5 → Settles (T (ones m ++ O :: X) 6)
  | 0, m, h => absurd (by rw [Nat.pow_zero]; exact Nat.one_dvd _) h
  | j + 1, m, h => by
    obtain ⟨k, r, rfl, hr⟩ : ∃ k r, m = 3 * k + r ∧ r < 3 :=
      ⟨m / 3, m % 3, by omega, by omega⟩
    have hb := block (O :: X) r k 6
    have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr' with rfl | rfl | rfl
    · exact settles_of_reaches (hb.trans (T_zero X _)) (hX _)
    · exact settles_of_reaches hb (settles_of_halts (T_one_halts X _))
    · rw [show 6 + 5 * k = 5 * k + 5 + 1 by omega] at hb
      refine settles_of_reaches (hb.trans ((T_two X _).trans (Q_succ X (5 * k + 5)))) ?_
      refine settles_block X hX j (5 * k + 5) fun hdvd => h ?_
      have h5 : 3 ^ j ∣ 5 * (2 * k + 3) := by
        have e : 5 * (2 * k + 3) = 2 * (5 * k + 5) + 5 := by omega
        rw [e]
        exact hdvd
      obtain ⟨d, hd⟩ := three_pow_dvd_of_five_mul j _ h5
      exact ⟨d, by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 3 d, ← Nat.mul_assoc, ← hd]; omega⟩

/-- From `B` on the blank, whatever the block behind it. -/
theorem settles_Q (X : List (Fin 2)) (hX : ∀ n, Settles (T X n)) : ∀ N, Settles (Q X N)
  | 0 => settles_of_reaches ((Q_zero X).trans (T_zero X 6)) (hX 7)
  | k + 1 =>
    settles_of_reaches (Q_succ X k)
      (settles_block X hX (2 * k + 5) k fun hdvd =>
        absurd (Nat.le_of_dvd (by omega) hdvd) (Nat.not_le_of_gt (Nat.lt_pow_self (by decide))))

/-- Every `T L N` halts or enters the closed set. Each case hands over to a
    shorter left word; `b` bounds its length. -/
theorem settles_T : ∀ (b : Nat) (L : List (Fin 2)), L.length ≤ b → ∀ N, Settles (T L N)
  | _, [], _, N => settles_T_nil N
  | 0, _ :: _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | b + 1, x :: L, h, N => by
    have hlen : L.length ≤ b := Nat.le_of_succ_le_succ h
    rcases symbol_cases x with rfl | rfl
    · exact settles_of_reaches (T_zero L N) (settles_T b L hlen (N + 1))
    · match L, hlen with
      | [], _ => exact settles_of_halts (T_one_nil_halts N)
      | y :: L1, h1 =>
        rcases symbol_cases y with rfl | rfl
        · exact settles_of_halts (T_one_halts L1 N)
        · match L1, h1 with
          | [], _ =>
            exact settles_of_reaches (T_two_nil N) (settles_Q [] (fun n => settles_T_nil n) N)
          | z :: L2, h2 =>
            have hlen2 : L2.length ≤ b := Nat.le_of_succ_le (Nat.le_of_succ_le h2)
            rcases symbol_cases z with rfl | rfl
            · exact settles_of_reaches (T_two L2 N)
                (settles_Q L2 (fun n => settles_T b L2 hlen2 n) N)
            · exact settles_of_reaches (T_three L2 N) (settles_T b L2 hlen2 (N + 5))

/-! ### The exempt set -/

/-- The classes `m27Exempt` marks: state `B` on a one with three ones and
    then blanks to its right. -/
theorem m27Exempt_spec : ∀ (a : Fin 2) (q : Fin 4) (s : Fin 2) (b : Fin 5),
    m27Exempt a.val q.val s.val b.val = true → q = B ∧ s = I ∧ b.val = 4 := by
  decide

/-- Every configuration in a class of `m27Exempt` halts or enters the closed
    set: one pass takes it to `T L 6`, with `L` its left half-tape. -/
theorem exempt_settles (q : Fin 4) (t : Tape 2)
    (h : (m27Closed.mark m27Exempt).inN q t = true) : Settles (.running q t) := by
  rw [Mitm.mark_inN] at h
  obtain ⟨_, _, _, hr4, hrlt⟩ := classR_spec t.right
  obtain ⟨rfl, hs, hb⟩ := m27Exempt_spec ⟨m27Closed.classL t.left, classL_lt t.left⟩ q t.head
    ⟨m27Closed.classR t.right, hrlt⟩ h
  have same : t.Same (Tape.atL (I :: t.left) (ones 3)) := ⟨hs, SameCells.refl _, hr4 hb⟩
  refine (Rank.reaches_settled_congr (Mitm.wellFormed_of_check m27Closed_check) m27
    (c := .running B t) (c' := .running B (Tape.atL (I :: t.left) (ones 3))) ⟨rfl, same⟩).mpr ?_
  exact settles_of_reaches (pass t.left 3) (settles_T t.left.length t.left (Nat.le_refl _) 6)

end M27

/-- Halting of `---1LB_0RC0RB_1LD1RC_1LD1LA` from every state and every finite
    tape is decided, by running the machine until it halts or enters
    `m27Closed`. -/
theorem m27_decided :
    MachineDecidedBy m27
      (Rank.decideOfReaches m27Closed m27
        (Rank.reaches_of_check_exempt m27Closed_check m27Rank_check M27.exempt_settles)) :=
  machineDecidedBy_of_rank_exempt m27Closed_check m27Rank_check M27.exempt_settles

end Decidability.M4N2Free
