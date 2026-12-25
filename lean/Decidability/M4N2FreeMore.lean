import Utmost
import Decidability.M4N2Free

/-!
# A fourth (4,2) machine whose loop needs no input

`---0LB_1RB0RC_1LD1RC_1RC0LA` is not among the 49 machines of
`decidability/targets/4x2-open.md`: it is one of the three machines of the
span-10 list that the search behind that note did not reach. It has the same
kind of loop as the machines of `Decidability/M4N2Free.lean`. With `C` on the
blank just right of a block of `b` ones that has a blank before it, and any
word `L` before that:

- `C:L 0 1ᵇ[0] → C:L 111 0 1ᵇ⁻²[0]` for `b ≥ 2`: two ones traded for three
  (`Free4.round`);
- at `b = 1` it halts (`Free4.halts_one`);
- `C:L 0[0] → C:L 11[0]` (`Free4.reset`).

So from `C:1ⁿ[0]` on a tape that is otherwise blank it comes back to the same
shape with `3n/2 + 2` ones when `n` is even and halts when `n` is odd, and it
halts after as many rounds as 2 divides `n + 4` (`Free4.halts_blank`). The
rules were derived by hand in `decidability/targets/4x2-structure.md`
(section 6) and checked by simulation for `n ≤ 64`
(`decidability/open4x2/spans.py --block`). The section on the macro rules
below proves them.

The machine is decided by the three-part certificate of `Utmost/Exempt.lean`:

- `free4Closed`, a closed set of configurations that never halt;
- `free4Exempt`, the configurations `B:[0]00 1ᵏ` on a tape that is otherwise
  blank, which cut the loop (the run from `C:1ⁿ[0]` passes through
  `B:[0]00 1ⁿ⁻¹` on its way to `C:111 0 1ⁿ⁻²[0]`), with a proof that every
  one of them halts or enters `free4Closed` (`free4_exempt_settles`): `k = 0`
  is in the closed set, where `B` runs right for ever, and each `k ≥ 1` halts
  by the rules above and the induction on the power of 2;
- `free4Rank`, a rank that falls at every step between configurations outside
  both.

`free4_decided` is the result: halting of the machine from every state and
every finite tape is decided by running it until it halts or enters
`free4Closed`.

The definitions from `free4` to `free4_decided_of_exempt` are the output of

```bash
cargo run --release -- rank '---0LB_1RB0RC_1LD1RC_1RC0LA' \
    --exempt 'B:[0]001*' --splits 1 --lean free4
```

unchanged. The macro rules, the classes of the certificate and the two
theorems that use them follow.
-/

namespace Decidability.M4N2FreeMore

/-- Standard-format TM (4, 2): `---0LB_1RB0RC_1LD1RC_1RC0LA` -/
def free4 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

def free4Closed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 2 5
    [0, 1, 1, 1]
    [0, 1, 2, 1, 3, 4, 4, 4, 4, 4]
    0x4000000000400

theorem free4Closed_check : free4Closed.check free4 = true := by decide +kernel

/-- The configurations exempted from the rank: `B:[0]001*`. -/
def free4Exempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 5 0x2400

def free4Rank : List Utmost.Level := [
  .ofPacked 4 2 2 5 1 3 0x1 0x1 0x249 0x9249249 0x4e2e9b4d24924924924924135b000024929b6d24da4a44aca83613100000,
  .ofPacked 4 2 2 5 2 1 0x3 0x3 0x3313 0x33bf9f3315 0x30030300103a3116e6c1321319291030300000000000030000320003b30031000100003000000000,
  .ofPacked 4 2 2 5 1 1 0x1 0x1 0xf 0x3ff 0x108000000008800000,
  .ofPacked 4 2 2 5 2 1 0x3 0x3 0xb113 0xd199d15dd5 0x10010100101011110d11111111111030100000000000010000300004010031000300009000000000,
  .ofPacked 4 2 2 5 2 1 0x3 0x3 0x33d3 0x1599191935 0x80200000000000000000000222000200000000000000000000000000000000000000000000000,
  .ofPacked 4 2 2 5 2 1 0x3 0x3 0xb133 0x5199391f15 0x10080200001000010000102001000030000000000000020000000001000030000300003000000000,
  .ofPacked 4 2 2 5 2 1 0x3 0x3 0x13d3 0x1199191135 0x80000000000000040000000220000200000000000000000000000000000000000002000000000,
  .ofPacked 4 2 2 5 2 1 0x3 0x3 0x11d3 0x1199195115 0x200000000004000000220000200000000000000000000000000000000000002000000000,
  .ofPacked 4 2 2 5 2 2 0x9 0xa 0x89060109 0x1a14141166501410111 0x4500040000020000000101010000500101000100020200040202000000450000000000000000000000000400000000000000000000000500000001000000000000000000000000000000000000,
  .ofPacked 4 2 2 5 1 1 0x1 0x1 0xf 0x3ff 0x942f7dfa8004014c4200,
  .ofPacked 4 2 2 5 2 1 0x1 0x1 0x3155 0x1d999999d9 0x2020000002230028c0202002220002000000000000a000000000002000a000000000000000000,
  .ofPacked 4 2 2 5 1 1 0x1 0x1 0xf 0x3ff 0x80000000000000,
  .ofPacked 4 2 2 5 4 1 0xf 0x7 0x66b088302090285 0x909200b84218421341325419e093e9916110421 0xa021000000000186000008860000000000000000000100000214099e0117000900003350a9041106000909940000000f0000000300020004000c000060ef0000021400000000000000000000000000000000000000000000000002040000000000000000000000000000000000000a21000000140000000008050102000000000000080900000000000000002a27000000000000000000000000000000000000,
  .ofPacked 4 2 2 5 1 2 0x1 0x1 0x55 0x55555 0x3801000e40000000000000000000000000,
  .ofPacked 4 2 2 5 2 1 0x3 0x1 0xbb33 0x119955d599 0x10050b00001053010540170001000010500000000000030000000001050033000300003000000000,
  .ofPacked 4 2 2 5 1 3 0x1 0x1 0x249 0x9249249 0x6000c00184031087400c0018c000000000c00000031007400c0018000000,
  .ofPacked 4 2 2 5 3 1 0x7 0x1 0x1180e3631 0xf8f88c46231188c462311 0xce80000000000400000000062000000001c70000000000080000000000400000000046000000000000000000000000000000002c00000000000000000000e7000000000048000000000480000000001200000000000000000000,
  .ofPacked 4 2 2 5 1 2 0x1 0x1 0x55 0x55555 0x10080000,
  .ofPacked 4 2 2 5 2 2 0x5 0x1 0xa060a05 0xa1a24141414141414141 0x600000000040000000005000000002400000000040000000004000000000500000000000000000000000000000400000000000000000055000000000400000000000000000000000000000000000000,
  .ofPacked 4 2 2 5 1 1 0x1 0x1 0xf 0x3ff 0x84210802000401080000,
  .ofPacked 4 2 2 5 2 1 0x1 0x1 0xf531 0x3f99999999 0xf0000f000060000300005000000000d0000000000000030000000003000020000000000000000000,
  .ofPacked 4 2 2 5 1 3 0x1 0x1 0x249 0x9249249 0x40008001000400000000000000000080000003000800000000000000,
  .ofPacked 4 2 2 5 2 1 0x1 0x1 0x1399 0x3599999999 0x1000030000d0000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 2 5 1 1 0x1 0x1 0xf 0x3ff 0x4000000000000000000]

theorem free4Rank_check :
    Utmost.Rank.check (free4Closed.exempt free4Exempt) free4Rank free4 = true := by decide +kernel

/-- Halting of `free4` from every state and finite tape is decided, by running it until it
    halts or enters the closed set, given that every configuration of `free4Exempt` does one
    of the two. -/
theorem free4_decided_of_exempt
    (hE : ∀ q t, (free4Closed.mark free4Exempt).inN q t = true →
      Utmost.Rank.Reaches free4 (Utmost.Rank.settled free4Closed) (.running q t)) :
    Utmost.MachineDecidedBy free4
      (Utmost.Rank.decideOfReaches free4Closed free4
        (Utmost.Rank.reaches_of_check_exempt free4Closed_check free4Rank_check hE)) :=
  Utmost.machineDecidedBy_of_rank_exempt free4Closed_check free4Rank_check hE

/-! ## The macro rules

`Free4.G X b` is the configuration `C:X 1ᵇ[0]`. The machine takes
`G (0 L) (b + 2)` to `G (0 111 L) b`, halts from `G (0 L) 1`, and takes
`G (0 L) 0` to `G (11 L) 0`. When `L` is a block of ones the last is a single
block with nothing before it, and the blank the next round needs before the
block is the first of the blanks beyond the end of the left half-tape
(`Free4.halts_block`). -/

open Utmost
open Decidability.M4N2Free (A B C D O I ones symbol_cases ones_append_cons ones_snoc
  two_pow_dvd_of_three_mul)

namespace Free4

theorem tA0 : free4.trans A O = .halt := rfl
theorem tA1 : free4.trans A I = .step O .L B := rfl
theorem tB0 : free4.trans B O = .step I .R B := rfl
theorem tB1 : free4.trans B I = .step O .R C := rfl
theorem tC0 : free4.trans C O = .step I .L D := rfl
theorem tC1 : free4.trans C I = .step I .R C := rfl
theorem tD0 : free4.trans D O = .step I .R C := rfl
theorem tD1 : free4.trans D I = .step O .L A := rfl

/-- `C:X 1ᵇ[0]`: state `C` on the blank just right of a block of `b` ones,
    with `X` before the block and blanks from the head on. -/
def G (X : List (Fin 2)) (b : Nat) : Config 4 2 := .running C (Tape.atR (ones b ++ X) [])

/-- `C` runs right over a block of ones. -/
theorem sweep (X : List (Fin 2)) (b : Nat) :
    Reaches free4 (.running C (Tape.atR X (ones b))) (G X b) := by
  have hC : free4.loops .R C I = true := rfl
  have h := Reaches.sweepR free4 C (ones b) (all_replicate_of hC _) X []
  rw [List.append_nil, List.reverse_replicate, List.map_replicate] at h
  exact h

/-- `D` on a one with two ones before it: `D`, `A` and `B` erase the three,
    and `C` and `D` write them back, which leaves `D` one cell further left on
    the same tape. -/
theorem walk (X R : List (Fin 2)) :
    Reaches free4 (.running D (Tape.atL (I :: I :: I :: X) R))
      (.running D (Tape.atL (I :: I :: X) (I :: R))) := by
  have s1 := Reaches.atL_left free4 tD1 (I :: I :: X) R
  have s2 := Reaches.atL_left free4 tA1 (I :: X) (O :: R)
  have s3 := Reaches.atL_right free4 tB1 X (O :: O :: R)
  have s4 := Reaches.atR_left free4 tC0 (O :: X) (O :: R)
  have s5 := Reaches.atL_right free4 tD0 X (I :: O :: R)
  have s6 := Reaches.atR_right free4 tC1 (I :: X) (O :: R)
  have s7 := Reaches.atR_left free4 tC0 (I :: I :: X) R
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))

/-- `D` walks left through a block until one one is left before it. -/
theorem walks (k : Nat) (X R : List (Fin 2)) :
    Reaches free4 (.running D (Tape.atL (ones (k + 2) ++ X) R))
      (.running D (Tape.atL (I :: I :: X) (ones k ++ R))) := by
  induction k generalizing R with
  | zero => exact Reaches.refl _ _
  | succ k ih =>
    have s1 := walk (ones k ++ X) R
    have s2 := ih (I :: R)
    rw [ones_append_cons] at s2
    exact s1.trans s2

/-- A round: two ones of the block are traded for three before it. `C` adds
    a one, `D` walks to the near end of the block, `D` and `A` erase its first
    two ones, `B` writes three from the blank before it on and erases a
    third, and `C` runs back to the end. -/
theorem round (L : List (Fin 2)) (b : Nat) :
    Reaches free4 (G (O :: L) (b + 2)) (G (O :: I :: I :: I :: L) b) := by
  have s1 := Reaches.atR_nil_left free4 tC0 (ones (b + 2) ++ O :: L)
  have s2 := walks b (O :: L) [I]
  rw [ones_snoc] at s2
  have s3 := Reaches.atL_left free4 tD1 (I :: O :: L) (ones (b + 1))
  have s4 := Reaches.atL_left free4 tA1 (O :: L) (O :: ones (b + 1))
  have s5 := Reaches.atL_right free4 tB0 L (O :: O :: ones (b + 1))
  have s6 := Reaches.atR_right free4 tB0 (I :: L) (O :: ones (b + 1))
  have s7 := Reaches.atR_right free4 tB0 (I :: I :: L) (ones (b + 1))
  have s8 := Reaches.atR_right free4 tB1 (I :: I :: I :: L) (ones b)
  have s9 := sweep (O :: I :: I :: I :: L) b
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans s9)))))))

/-- A block of one: `C` adds a one, `D` erases it, and `A` reads the blank
    before the block. -/
theorem halts_one (L : List (Fin 2)) : Halts free4 (G (O :: L) 1) := by
  have s1 := Reaches.atR_nil_left free4 tC0 (ones 1 ++ O :: L)
  have s2 := Reaches.atL_left free4 tD1 (O :: L) [I]
  exact (s1.trans s2).halts_of ⟨1, step_atL_halt free4 tA0 L [O, I]⟩

/-- No block: `C` and `D` write a one each, on the head cell and on the blank
    before it. -/
theorem reset (L : List (Fin 2)) : Reaches free4 (G (O :: L) 0) (G (I :: I :: L) 0) := by
  have s1 := Reaches.atR_nil_left free4 tC0 (O :: L)
  have s2 := Reaches.atL_right free4 tD0 L [I]
  have s3 := Reaches.atR_right free4 tC1 (I :: L) []
  exact s1.trans (s2.trans s3)

/-- `k` rounds. -/
theorem rounds (k : Nat) (L : List (Fin 2)) (r : Nat) :
    Reaches free4 (G (O :: L) (2 * k + r)) (G (O :: (ones (3 * k) ++ L)) r) := by
  induction k generalizing L with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add]
    exact Reaches.refl _ _
  | succ k ih =>
    have e1 : 2 * (k + 1) + r = (2 * k + r) + 2 := by omega
    have e3 : ones (3 * k) ++ I :: I :: I :: L = ones (3 * (k + 1)) ++ L := by
      rw [ones_append_cons, ones_append_cons, ones_append_cons]
      rfl
    rw [e1, ← e3]
    exact (round L (2 * k + r)).trans (ih (I :: I :: I :: L))

theorem halts_odd (L : List (Fin 2)) (k : Nat) : Halts free4 (G (O :: L) (2 * k + 1)) :=
  (rounds k L 1).halts_of (halts_one _)

/-- An even block with nothing but a block of `a` ones before its blank: the
    rounds use it up, the reset fills the blank, and what is left is one
    block with nothing before it. -/
theorem reaches_even (a k : Nat) :
    Reaches free4 (G (O :: ones a) (2 * k)) (.running C (Tape.atR (ones (3 * k + a + 2)) [])) := by
  have h := (rounds k (ones a) 0).trans (reset _)
  rw [List.replicate_append_replicate] at h
  exact h

/-- The blank before a block may be the first of the blanks beyond the end of
    the left half-tape. -/
theorem halts_block {n : Nat} (h : Halts free4 (G [O] n)) :
    Halts free4 (.running C (Tape.atR (ones n) [])) :=
  (halts_congr free4 (c := .running C (Tape.atR (ones n) [])) (c' := G [O] n)
    ⟨rfl, rfl, (sameCells_append_replicate (ones n) 1).symm, SameCells.refl _⟩).mpr h

/-- From `C:1ⁿ[0]` on a blank tape an odd `n` halts and an even `n` leads to
    `C:1^(3n/2+2)[0]`, so `n + 4` is multiplied by `3/2` and has lost a factor
    of 2. The induction is on a power of 2 that does not divide `n + 4`. -/
theorem halts_blank : ∀ (j n : Nat), ¬ 2 ^ j ∣ n + 4 → Halts free4 (G [O] n)
  | 0, n, h => absurd (by rw [Nat.pow_zero]; exact Nat.one_dvd _) h
  | j + 1, n, h => by
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      refine (reaches_even 0 k).halts_of (halts_block ?_)
      refine halts_blank j (3 * k + 0 + 2) fun hdvd => h ?_
      have h3 : 2 ^ j ∣ 3 * (k + 2) := by
        have e' : 3 * (k + 2) = 3 * k + 0 + 2 + 4 := by omega
        rw [e']
        exact hdvd
      obtain ⟨d, hd⟩ := two_pow_dvd_of_three_mul j _ h3
      exact ⟨d, by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 d, ← Nat.mul_assoc, ← hd]; omega⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      exact halts_odd [] k

/-- Every configuration `C:1ᵃ 0 1ᵇ[0]`, blank elsewhere, halts. -/
theorem G_halts (a b : Nat) : Halts free4 (G (O :: ones a) b) := by
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · obtain ⟨k, rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
    refine (reaches_even a k).halts_of (halts_block ?_)
    refine halts_blank (3 * k + a + 2 + 4) (3 * k + a + 2) fun hdvd => ?_
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (Nat.not_le_of_gt Nat.lt_two_pow_self)
  · obtain ⟨k, rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    exact halts_odd (ones a) k

/-- From `B:[0]00 1ᵏ⁺¹` on a blank tape `B` writes three ones and erases the
    first one of the block, and `C` runs to its end. -/
theorem start (k : Nat) :
    Reaches free4 (.running B (Tape.atR [] (O :: O :: O :: ones (k + 1)))) (G (O :: ones 3) k) := by
  have s1 := Reaches.atR_right free4 tB0 [] (O :: O :: ones (k + 1))
  have s2 := Reaches.atR_right free4 tB0 [I] (O :: ones (k + 1))
  have s3 := Reaches.atR_right free4 tB0 [I, I] (ones (k + 1))
  have s4 := Reaches.atR_right free4 tB1 [I, I, I] (ones k)
  have s5 := sweep [O, I, I, I] k
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

/-- Every configuration `B:[0]00 1ᵏ` with `k ≥ 1`, blank elsewhere, halts. -/
theorem exempt_halts (k : Nat) :
    Halts free4 (.running B (Tape.atR [] (O :: O :: O :: ones (k + 1)))) :=
  (start k).halts_of (G_halts 3 k)

/-! ### The classes of the certificate -/

/-- The left automaton has two states: `0` for a blank half-tape and `1` for
    any other. -/
theorem classL_spec (l : List (Fin 2)) :
    (free4Closed.classL l = 0 → SameCells l []) ∧ free4Closed.classL l < 2 := by
  induction l with
  | nil => exact ⟨fun _ => SameCells.refl _, by decide⟩
  | cons x xs ih =>
    obtain ⟨h0, hlt⟩ := ih
    have hc : free4Closed.classL xs = 0 ∨ free4Closed.classL xs = 1 := by omega
    show (free4Closed.dL (free4Closed.classL xs) x.val = 0 → _) ∧
      free4Closed.dL (free4Closed.classL xs) x.val < 2
    rcases hc with hc | hc <;> rcases symbol_cases x with rfl | rfl <;> rw [hc]
    · exact ⟨fun _ => (h0 hc).blank_cons, by decide⟩
    all_goals exact ⟨fun h => absurd h (by decide), by decide⟩

/-- The right automaton has five states: `0` blank, `1` a block of ones, `2`
    a blank and then a block of ones, `3` two blanks and then a block of
    ones, and `4` anything else. -/
theorem classR_spec (r : List (Fin 2)) :
    (free4Closed.classR r = 0 → SameCells r []) ∧
      (free4Closed.classR r = 1 → ∃ k, SameCells r (ones (k + 1))) ∧
      (free4Closed.classR r = 2 → ∃ k, SameCells r (O :: ones (k + 1))) ∧
      (free4Closed.classR r = 3 → ∃ k, SameCells r (O :: O :: ones (k + 1))) ∧
      free4Closed.classR r < 5 := by
  induction r with
  | nil =>
    exact ⟨fun _ => SameCells.refl _, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), by decide⟩
  | cons x xs ih =>
    obtain ⟨h0, h1, h2, _, hlt⟩ := ih
    have hc : free4Closed.classR xs = 0 ∨ free4Closed.classR xs = 1 ∨ free4Closed.classR xs = 2 ∨
        free4Closed.classR xs = 3 ∨ free4Closed.classR xs = 4 := by omega
    show (free4Closed.dR (free4Closed.classR xs) x.val = 0 → _) ∧
      (free4Closed.dR (free4Closed.classR xs) x.val = 1 → _) ∧
      (free4Closed.dR (free4Closed.classR xs) x.val = 2 → _) ∧
      (free4Closed.dR (free4Closed.classR xs) x.val = 3 → _) ∧
      free4Closed.dR (free4Closed.classR xs) x.val < 5
    rcases hc with hc | hc | hc | hc | hc <;> rcases symbol_cases x with rfl | rfl <;> rw [hc]
    · exact ⟨fun _ => (h0 hc).blank_cons, fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), by decide⟩
    · exact ⟨fun h => absurd h (by decide), fun _ => ⟨0, (h0 hc).cons I⟩,
        fun h => absurd h (by decide), fun h => absurd h (by decide), by decide⟩
    · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_,
        fun h => absurd h (by decide), by decide⟩
      obtain ⟨k, hk⟩ := h1 hc
      exact ⟨k, hk.cons O⟩
    · refine ⟨fun h => absurd h (by decide), fun _ => ?_, fun h => absurd h (by decide),
        fun h => absurd h (by decide), by decide⟩
      obtain ⟨k, hk⟩ := h1 hc
      exact ⟨k + 1, hk.cons I⟩
    · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun _ => ?_, by decide⟩
      obtain ⟨k, hk⟩ := h2 hc
      exact ⟨k, hk.cons O⟩
    all_goals
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), by decide⟩

/-- The classes `free4Exempt` marks: state `B` on a blank with blanks to its
    left, and to its right either blanks or two blanks and a block of ones. -/
theorem free4Exempt_spec : ∀ (a : Fin 2) (q : Fin 4) (s : Fin 2) (b : Fin 5),
    free4Exempt a.val q.val s.val b.val = true →
      a.val = 0 ∧ q = B ∧ s = O ∧ (b.val = 0 ∨ b.val = 3) := by
  decide

/-- The closed set holds `B` on a blank tape: it writes ones for ever. -/
theorem closed_B_blank : free4Closed.nonhalt 0 (B : Fin 4).val (O : Fin 2).val 0 = true := by
  decide

end Free4

/-- Every configuration in a class of `free4Exempt` halts or enters the closed
    set: `B:[0]` on a blank tape is in the closed set, and `B:[0]00 1ᵏ` with
    `k ≥ 1` halts. -/
theorem free4_exempt_settles (q : Fin 4) (t : Tape 2)
    (h : (free4Closed.mark free4Exempt).inN q t = true) :
    Rank.Reaches free4 (Rank.settled free4Closed) (.running q t) := by
  rw [Mitm.mark_inN] at h
  obtain ⟨hl0, hllt⟩ := Free4.classL_spec t.left
  obtain ⟨_, _, _, hr3, hrlt⟩ := Free4.classR_spec t.right
  obtain ⟨ha, rfl, hs, hb⟩ := Free4.free4Exempt_spec ⟨free4Closed.classL t.left, hllt⟩ q t.head
    ⟨free4Closed.classR t.right, hrlt⟩ h
  have ha : free4Closed.classL t.left = 0 := ha
  rcases hb with hb | hb
  · have hb : free4Closed.classR t.right = 0 := hb
    refine ⟨0, ?_⟩
    show free4Closed.nonhalt (free4Closed.classL t.left) (B : Fin 4).val t.head.val
      (free4Closed.classR t.right) = true
    rw [ha, hs, hb]
    exact Free4.closed_B_blank
  · obtain ⟨k, hr⟩ := hr3 hb
    have same : t.Same (Tape.atR [] (O :: O :: O :: ones (k + 1))) := ⟨hs, hl0 ha, hr⟩
    exact Rank.reaches_settled_of_halts free4Closed free4 (.running B t)
      ((haltsFrom_congr free4 B same).mpr (Free4.exempt_halts k))

/-- Halting of `---0LB_1RB0RC_1LD1RC_1RC0LA` from every state and every finite
    tape is decided, by running the machine until it halts or enters
    `free4Closed`. -/
theorem free4_decided :
    MachineDecidedBy free4
      (Rank.decideOfReaches free4Closed free4
        (Rank.reaches_of_check_exempt free4Closed_check free4Rank_check free4_exempt_settles)) :=
  machineDecidedBy_of_rank_exempt free4Closed_check free4Rank_check free4_exempt_settles

end Decidability.M4N2FreeMore
