import Decidability.M4N2.Hard.Free56

/-!
# `---1LB_0RC0LA_1RD1RC_1LB1LD` is decided: every run halts

Free6 of the halting free loops (`decidability/targets/4x2-structure.md`, 23.5 and 24.7).
`A`: 0 halts, 1 → 1LB. `B`: 0 → 0RC, 1 → 0LA. `C`: 0 → 1RD, 1 → 1RC. `D`: 0 → 1LB, 1 → 1LD.
On the way back over a block of ones `B` erases its one and `A` keeps the next.

The table is `Free56.machine true`, and the argument (`round`, `halts_Z`, `exempt_settles`) is in
`Hard/Free56.lean`, shared with Free5. `machineRank` and `machineRank_check` are the
output of

```bash
cargo run --release -- rank '---1LB_0RC0LA_1RD1RC_1LB1LD' --exempt 'C:1*[0]' --lean machine
```

whose `machine`, `machineClosed` and `machineExempt` are `Free56`'s. `decided` is the result,
and `halts_all` what it comes to here: the closed set is empty, so every run halts.
-/

namespace Decidability.M4N2.Hard.Free6

open Utmost Free56

/-- Standard-format TM (4, 2): `---1LB_0RC0LA_1RD1RC_1LB1LD` -/
abbrev machine : Utmost.TM 4 2 := Free56.machine true

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 3 2 1 3 0x1 0x1 0x9249 0x249 0x6db6db75c70049341051c4c04d34102504c0,
  .ofPacked 4 2 3 2 2 1 0x1 0x3 0x179391 0x1f15 0x155d113130701000117050b0f0305000303050b000305000,
  .ofPacked 4 2 3 2 1 2 0x1 0x1 0x555 0x55 0xc00808000040040,
  .ofPacked 4 2 3 2 2 1 0x3 0x3 0x9f1133 0xd1d5 0x4555765550f0f00004000000102010000000000000000000,
  .ofPacked 4 2 3 2 1 3 0x1 0x1 0x9249 0x249 0xc2d5ce818800000000018000000000000000,
  .ofPacked 4 2 3 2 2 1 0x1 0x1 0x79b951 0x9d59 0x50000000500050002100203050005000a020a00000200000,
  .ofPacked 4 2 3 2 1 3 0x1 0x1 0x9249 0x249 0xdc0200000000a20400018000,
  .ofPacked 4 2 3 2 2 1 0x1 0x1 0x99b999 0xd999 0x50003000000000000000000000000000]

theorem machineRank_check :
    Utmost.Rank.check (machineClosed.exempt machineExempt) machineRank machine = true := by decide +kernel

/-- Run the machine until it halts. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt (machineClosed_check true) machineRank_check (exempt_settles true))

/-- `---1LB_0RC0LA_1RD1RC_1LB1LD` halts from a configuration exactly when
    `decider` says so. -/
theorem decided : MachineDecidedBy machine decider :=
  machineDecidedBy_of_rank_exempt (machineClosed_check true) machineRank_check (exempt_settles true)

/-- Every run of the machine halts, from every state and every finite tape. -/
theorem halts_all (c : Config 4 2) : Halts machine c := Free56.halts_all true machineRank_check c

end Decidability.M4N2.Hard.Free6
