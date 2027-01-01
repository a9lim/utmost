import Decidability.M4N2.Hard.Free56

/-!
# `---0LB_0RC1LA_1RD1RC_1LB1LD` is decided: every run halts

Free5 of the halting free loops (`decidability/targets/4x2-structure.md`, 23.5 and 24.7).
`A`: 0 halts, 1 → 0LB. `B`: 0 → 0RC, 1 → 1LA. `C`: 0 → 1RD, 1 → 1RC. `D`: 0 → 1LB, 1 → 1LD.
On the way back over a block of ones `B` keeps its one and `A` erases the next.

The table is `Free56.machine false`, and the argument (`round`, `halts_Z`, `exempt_settles`) is in
`Hard/Free56.lean`, shared with Free6. `machineRank` and `machineRank_check` are the
output of

```bash
cargo run --release -- rank '---0LB_0RC1LA_1RD1RC_1LB1LD' --exempt 'C:1*[0]' --lean machine
```

whose `machine`, `machineClosed` and `machineExempt` are `Free56`'s. `decided` is the result,
and `halts_all` what it comes to here: the closed set is empty, so every run halts.
-/

namespace Decidability.M4N2.Hard.Free5

open Utmost Free56

/-- Standard-format TM (4, 2): `---0LB_0RC1LA_1RD1RC_1LB1LD` -/
abbrev machine : Utmost.TM 4 2 := Free56.machine false

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 3 2 1 3 0x1 0x1 0x9249 0x249 0x6db6db71c7404934104dc5004d3410250440,
  .ofPacked 4 2 3 2 2 1 0x3 0x3 0x573313 0x55d5 0x555d59555070500011401010103010001010101000101000,
  .ofPacked 4 2 3 2 1 2 0x1 0x1 0x555 0x55 0x1aaa88800000080000000000,
  .ofPacked 4 2 3 2 2 1 0x3 0x1 0x139313 0x1751 0x105511251010b000557050705010f0001010103000103000,
  .ofPacked 4 2 3 2 1 2 0x1 0x1 0x555 0x55 0x40800001c00808000000040,
  .ofPacked 4 2 3 2 2 1 0x1 0x3 0xb1b191 0x9dd5 0x40000000000000002000202040004000202020f000200000,
  .ofPacked 4 2 3 2 1 3 0x1 0x1 0x9249 0x249 0xa00030000000818200010000,
  .ofPacked 4 2 3 2 2 1 0x1 0x3 0xb1b199 0xd1d5 0x477054030500050003000002000000000000000000000,
  .ofPacked 4 2 3 2 1 3 0x1 0x1 0x9249 0x249 0x681400200000000020000000000000000,
  .ofPacked 4 2 3 2 2 1 0x1 0x1 0x199999 0xd999 0x20000000000000000000000000000000000000000000]

theorem machineRank_check :
    Utmost.Rank.check (machineClosed.exempt machineExempt) machineRank machine = true := by decide +kernel

/-- Run the machine until it halts. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt (machineClosed_check false) machineRank_check (exempt_settles false))

/-- `---0LB_0RC1LA_1RD1RC_1LB1LD` halts from a configuration exactly when
    `decider` says so. -/
theorem decided : MachineDecidedBy machine decider :=
  machineDecidedBy_of_rank_exempt (machineClosed_check false) machineRank_check (exempt_settles false)

/-- Every run of the machine halts, from every state and every finite tape. -/
theorem halts_all (c : Config 4 2) : Halts machine c := Free56.halts_all false machineRank_check c

end Decidability.M4N2.Hard.Free5
