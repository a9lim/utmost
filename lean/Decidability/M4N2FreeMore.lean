import Utmost

/-!
# A fourth (4,2) machine whose loop needs no input

`---0LB_1RB0RC_1LD1RC_1RC0LA` is not among the 49 machines of
`decidability/targets/4x2-open.md`: it is one of the three machines of the
span-10 list that the search behind that note did not reach. It has the same
kind of loop as the machines of `Decidability/M4N2Free.lean`. With `C` on the
blank just right of a block of `b` ones that has a blank before it, and any
word `L` before that:

- `C:L 0 1ᵇ[0] → C:L 111 0 1ᵇ⁻²[0]` for `b ≥ 2`: two ones traded for three;
- at `b = 1` it halts;
- `C:L 0[0] → C:L 11[0]`.

So from `C:1ⁿ[0]` on a tape that is otherwise blank it comes back to the same
shape with `3n/2 + 2` ones when `n` is even and halts when `n` is odd, and it
halts after as many rounds as 2 divides `n + 4`. The rules are derived by hand
in `decidability/targets/4x2-structure.md` (section 6) and checked by
simulation for `n ≤ 64` (`decidability/open4x2/spans.py --block`). They are
not proved in Lean.

What is here is the part of the certificate of `Utmost/Exempt.lean` that a
search finds:

- `free4Closed`, a closed set of configurations that never halt;
- `free4Exempt`, the configurations `B:[0]00 1ᵏ` on a tape that is otherwise
  blank, which cut the loop (the run from `C:1ⁿ[0]` passes through
  `B:[0]00 1ⁿ⁻¹` on its way to `C:111 0 1ⁿ⁻²[0]`);
- `free4Rank`, a rank that falls at every step between configurations outside
  both.

`free4_decided_of_exempt` decides the machine from every state and every
finite tape, given that every configuration of the exempt set halts or enters
the closed set. By the rules above each `B:[0]00 1ᵏ` with `k ≥ 1` halts, and
`k = 0` is in the closed set (`B` runs right for ever). That hypothesis, the
induction on the power of 2, is what is left to prove in Lean.

The definitions below are the output of

```bash
cargo run --release -- rank '---0LB_1RB0RC_1LD1RC_1RC0LA' \
    --exempt 'B:[0]001*' --splits 1 --lean free4
```

unchanged.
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

end Decidability.M4N2FreeMore
