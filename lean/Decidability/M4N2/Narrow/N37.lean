import Utmost.Exempt
import Utmost.Cell

/-!
# `---0LB_1RB0RC_1LD1RC_0LB0LA`: a stack of 1-runs, read in base 3

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 68,801,109), #37 of the narrow
survey (`decidability/targets/4x2-narrow.md`, `4x2-growing.md` §1). `A`: 0 halts, 1 → 0LB.
`B`: 0 → 1RB, 1 → 0RC. `C`: 0 → 1LD, 1 → 1RC. `D`: 0 → 0LB, 1 → 0LA.

**What it does.** `C` walks right over 1s and writes a 1 on the first 0. What follows depends
on the run of 1s `b` it has just crossed. A *hole*, `D` on a 0, walks left through 1s
(`hole_run`) and merges with the next 0 (`hole_merge`); three 1s next to `C` become a hole
with `1 0 1` behind it. So one round (`round`) takes three 1s off the run and moves the 0 in
front of it two cells right, and `b` is read in base 3 (`rounds`): `b = 3k + 1` halts,
`b = 3k + 2` leaves `k` 1s for `C` to cross, `b = 3k` sends a hole through the run before.
At the frontier, `C` on the blank right of the word, this is a map on the 1-runs of the word:
with `(…, a, b)` the last two, `3k + 2` gives `(…, a + 2k + 3, k)` and `3k` merges the last
two runs and adds 2 to the one before.

**The certificate** is the three-part one of `Utmost/Exempt.lean`:

- `machineClosed`, 13 × 6 side states: evtc's `B:.*[0]` (`B` at the right end writes 1s for
  ever), over side automata that parse runs of 1s mod 3
  (`decidability/docket4x2/runsides.py --L 0=1.1,1=0.3 --R 0=1.1,1=0.3`);
- `machineExempt`: `C:1*01*[0]`, the frontier with at most two runs, `1^a 0 1^b`;
- `machineRank`, 21 levels that fall at every step between configurations outside both. With
  three runs or more the count of runs and the last run fall lexicographically, which a
  rank sees.

**Two runs** (`exempt_settles`). The blank on the left pays the 2, so the map is
`(a, 3k + 2) → (a + 2k + 3, k)`, `(a, 3k) → (2, a + 3k)`, and `(a, 3k + 1)` halts
(`visit2`, `visit0`, `visit1`). From `(2, m)` the steps `3k + 2` strip the `j` trailing base-3
2s of `m` (`m + 1 = 3^j (Q + 1)`), and the digit after them halts if it is 1 and otherwise
gives `(2, m + j + 2)` (`strip`). After one or two such steps `m` holds a 1 in place `J ≥ 1`
with a number `u < 3^J` below it, and from then on only `u` changes; it rises and stays
below `3^J`, and `u = 3^J - 1` halts (`phase`, by induction on `3^J - u`).

The definitions from `machine` to `machine_decided_of_exempt` are the output of

```bash
python3 decidability/docket4x2/runsides.py --L 0=1.1,1=0.3 --R 0=1.1,1=0.3 \
  --exempt 'C:1*01*[0]' --lean -- ---0LB_1RB0RC_1LD1RC_0LB0LA
```

unchanged. The rest proves that every exempt configuration halts or enters the closed set.
-/

namespace Decidability.M4N2.Narrow.N37

/-- Standard-format TM (4, 2): `---0LB_1RB0RC_1LD1RC_0LB0LA` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 13 6
    [0, 1, 2, 3, 4, 5, 2, 6, 4, 7, 8, 9, 2, 1, 8, 10, 4, 7, 8, 11, 8, 12, 8, 5, 8, 7]
    [0, 1, 2, 3, 4, 1, 2, 5, 4, 1, 2, 1]
    0x1000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `C:1*01*[0]`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 6 0x1000000000000000000000001000000000000000000000000000000000001000000000001000000000000000000000001000000000001000000000001000000000001000000

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 13 6 1 4 0x1 0x1 0x11111111111111111111111111 0x111111111111 0x24242423232322222222222222222222222033323300000024242423232322222022222022222222222033323300000024242623232322222222222222222222222033323300000024242623232322222022222022222222222033323300000011111123232022222222222242424432323033323000000024242423232522222222222222222222222033323500000044444223232176968077777022222022222033333100000024242423232522222022222022222222222033323500000011111123232033333322222342424432323033323000000066666223232198887066666022222022222033333100000011111123232022222022222042424432323033323000000055555225252187779055555022222022222035353100000011111124242086a690232320b4a290333230343430000000,
  .ofPacked 4 2 13 6 2 1 0x1 0x3 0x13b3b3131393ff337f19139955 0x7fff3f551515 0x309010909010131111ccc444111111111110000100000000f0f0503030101b3d10333110111111111190000100000000f0f05030b0101b1555333511111111121110000100000000b0b010303010131110c63440111111111110000100000000000000903010131111cc9411010100020100000100000000303010303010175151fff555111111111110000500000000000000707050000000000000ff7550555950000000000000303010b0b010131110ccc440111111111110000100000000000000d07050000000993410070500050500000500000000000000303010000000000000133110311110000000000000000000303010113110333110010100010100000100000000000000303010000000000000333110111110000000000000000000303090000000303010000500000600000000000000,
  .ofPacked 4 2 13 6 1 2 0x1 0x1 0x5555555555555 0x555555 0x444444455665555554010000444444454664555554010000444444455665555554010000444444454664555554010000000444455555110220010000444444455665555554010000000444000000454554000000444444454664555554010000000000000554010220000000000444000000454554000000000444444664110220010000000444000000454554000000000444000444010010000000,
  .ofPacked 4 2 13 6 2 1 0x1 0x3 0x139d7f9d139ffb9d3113993331 0x119fff113f15 0x10303010b03010311140c0c413111113113000010000000040e0e040e0e040444040c0c056745557557000040000000010303050f0f050f15110303157f5555755f000050000000040e0c040e0c040c44040c0c056545557557000040000000000000010303010319146c4c40b010000000000010000000010303050f0709051f11030315ff5555f55f000010000000000000010303000000000000050595097555000000000000040e0e040e0c040444040c0c05674755755700004000000000000000000000000004ec4c000010000000000000000000000000010303000000000000010111011111000000000000000000040e0e04040401030300e0400000000000400000000000000103030000000000000101110111190000000000000000000103030000000103030000100000100000000000000,
  .ofPacked 4 2 13 6 2 1 0x3 0x1 0x313131b199b119b199fd3b5599 0x3b191d1ddd33 0x3010303010901011113010131111131111100001000000009010109010301011103010101111101111100001000000003010303010301011113010131111111111100001000000009010109010101011103010101111101111100001000000000000003010b010155577d5570101000000000001000000003010303010b010111160404c111119111110000100000000000000901010000000000000101110111110000000000000301010301010101110301010111110111110000100000000000000000000000000391110000000000000000000000000000000301050000000000000505550555550000000000000000000301010101010301010010100000000000100000000000000f05050000000000000505550555550000000000000000000f05050000000f05050000500000500000000000000,
  .ofPacked 4 2 13 6 2 1 0x3 0x3 0x9d139db3739d11ff9991139133 0x959fd519d539 0x40404040404040444c40404c54545d5a5a5000040000000010101010101010111010101011111012121000010000000040404040404040444c40404c54545d5a5a5000040000000010101010101010111040404011111012121000010000000000000010101010101043444c01010000000000020000000040404040404040444c40404c54545d5a5a500004000000000000001010100000000000001011101111100000000000005050501050505055501050105595505a56500005000000000000000000000000004741400000000000000000000000000000001010100000000000001011101111100000000000000000001010101010d050d050010100000000000100000000000000101010000000000000101150111110000000000000000000101010000000404010000100000100000000000000,
  .ofPacked 4 2 13 6 2 1 0x3 0x3 0x91b3919311911bb39993b3b933 0x991999f999d5 0x404040000000808488404044040000000000000400000000303030202020202320303030030200000000000300000000404040000000808484404044040000000000000400000000303030202020202320303030030200000000000300000000000000000000000000818c83000000000000000000000000404040000000808484404044040000000000000400000000000000303030000000000000202320222220000000000000303030202020202320303030030200000000000300000000000000000000000000808c80000000000000000000000000000000303030000000000000202320222220000000000000000000202020202020303030030200000000000300000000000000303030000000000000e063e0222220000000000000000000202020000000806080000300000200000000000000,
  .ofPacked 4 2 13 6 1 3 0x1 0x1 0x9249249249249249249 0x249249249 0x61861861861b6d861b6db61b6d800300000061861861861b6186186db61b6d800300000061861861861b6d861b6db61b6d800300000061861861861b6186186db61b6d80030000000000186186186186dc0c300000000300000061861861861b6d861b6db61b6d800300000000001041000000000061a61c6d800000000061861861861b6186186db61b6d80030000000000000000000186d800000000000000000000001041000000000061a61d6d80000000000000186186186104100c300000000000000000001041000000000061a61e6d8000000000000028a28000030030001000100000000000,
  .ofPacked 4 2 13 6 2 1 0x1 0x1 0xb31193b13313bb9199bb11b999 0x9999999999d3 0x2020202020202022a320202322222022222000020000000000000000000000000000000020202022222000000000000020202020202020a223e06067222220222220000200000000000000000000000000000000202020222220000000000000000000202020202020808880020200000000000200000000202020202020202229202023222220222220000200000000000000505050000000000000000500000000000000000000000000000000000000000000202020222220000000000000000000000000000000808880000000000000000000000000000000505050000000000000000500000000000000000000000000000000000000404040000000000000000000000000000000404040000000000000000500000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 13 6 1 2 0x1 0x1 0x5555555555555 0x555555 0x10000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000444000000000000000444000000000000000000000000000000000000000000,
  .ofPacked 4 2 13 6 2 1 0x1 0x3 0x919931bb31b1319b99133b1b99 0x1599d9515515 0x4040601010101014144010111111101111100001000000001010b0101010101110101010111110131110000100000000101030101010101111101011111110111110000100000000101010101010101110101010131110131110000100000000000000101010101010101110030100000000000100000000101030101010101111404044111110111110000100000000000000000000000000000000101110101110000000000000101030101010101110101010111110111110000100000000000000000000000000101110000000000000000000000000000000000000000000000000101010101110000000000000000000101010101010404040010100000000000000000000000000505070000000000000101010101110000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 13 6 2 1 0x1 0x3 0xf5fff5fff1f513ff9933ff3399 0xff99ffffff55 0xf0f0f0609060f0fff09030c0090600000000000700000000000000000000000000000000000000000000000000000000609090609060f0fbf0f0f0f0060500000000000700000000000000000000000000c0ccc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303030601210000000000000f0f0f0606090f0fff0f0f0f00a0900000000000900000000000000000000000000c0ccc0000000000000000000000000000000000000000000000000303030101210000000000000000000606090f0f0f0000000060900000000000000000000000000000000000000000000303070101120000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 13 6 1 4 0x1 0x1 0x11111111111111111111111111 0x111111111111 0xa0a0a0a0a0a0a0aaaaa0a0aaaaaaa0aaaaa0000a00000000101010a0a0a0400340e0e0e0abaaa0aaaaa0000000000000a0a0a0a0a0a0a0aaaaa0a0aaaaaaa0aaaaa0000a00000000d0d0d0a0a0a0004040202020abaaa0aaaaa0000000000000000000a0a0a0a0a0a0a0aaa00a0a00000000000a00000000a0a0a0a0a0a0a0aaaaa0a0aaaaaaa0aaaaa0000a00000000000000000000000000000000206060707830000000000000101010a0a0a0404300202020abaaa0aaaaa0000c00000000000000000000000000a0aaa00000000000000000000000000000000000000000000000002060607078300000000000000000009090905010501010100b0a00000000000000000000000000000000000000000000206060707830000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 13 6 2 1 0x1 0x3 0x33b993b9133319bb9919311999 0x15999d157b15 0x1010b01010301011311010311211101111100001000000000000004040c00000000000001015101211100000000000001010301010901011314040611111101211100001000000000000004040c00000000000001014101111100000000000000000001010301010304044c00101000000000001000000001010301010301011314040c41111101111100001000000000000000000000000000000000000000000000000000000000000005050d0000000000000101510121110000000000000000000000000000000404160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 13 6 1 2 0x1 0x1 0x5555555555555 0x555555 0x444444455445554554010000000000000000444554000000444444455445554554010000000444000000464554000000000444444454110000010000444444455445554554010000000000000000000000000000000000000000454554000000000000000454000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 13 6 2 1 0x1 0x1 0xd113911b119119319919991999 0x119955f9d1f3 0x404040000000400444000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000004040000040080000000000000400000000000000505050000000000000000000000000000000000000000000000000000000404c40000000000000000000000000004000000000404c0440404c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000404400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 13 6 2 1 0x1 0x3 0xb911b91133b919139919991999 0xd999d9d9d955 0x606060606060707775606064272720222220000700000000000000000000000000000000202020222220000000000000606060606060707775606064272720222220000700000000000000000000000000000000202020222220000000000000000000202020303030707770030300000000000300000000606060606060707775606064272720222220000700000000000000000000000000000000000000000000000000000000000000000000000000000000602020222220000000000000000000000000000000c03c30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 13 6 1 3 0x1 0x1 0x9249249249249249249 0x249249249 0x208228a288238d0412df5c02040000000000000000000000000000c30c02040000000000208228a288238d0412df5c02040000000000000000000000000000c30c02040000000000000010410a28a28ba8104000000000000000208228a288238d0412df5c02040000000000000000000000000000000000000000000000000000000000000000c30c020400000000000000000000000186d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 13 6 2 1 0x1 0x1 0xb919b91999b919199919991999 0x159915991599 0x404050000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000404050000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000504040000000000000000000000000000000404050000000000000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 13 6 1 3 0x1 0x1 0x9249249249249249249 0x249249249 0x18600000000000002000000000000000000000000000000000000000000000000000000018600000000000002000000000000000000000000000000000000000000000000000000000000000008820000000000000000000000018600000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 13 6 3 1 0x1 0x1 0x20f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f31 0xa4d269349a4d269349a4d269391 0x209048241209048241209048241028140a05028148241209048241028140a05028140a05028140a06209048241209040000000000000209048241209048241209048241028140a05028148241209048241028140a05028140a05028140a06209048241209040000000000000209048241209048241209048241028140a05028148241209048241028140a05028140a05028140a06209048241209040000000000000209048241209048241209048241028140a05028148241209048241028140a05028140a05028140a06209048241209040000000000000209048241209048241209048241028140a05028148241209048241028140a05028140a05028140a06209048241209040000000000000209048241209048241209048241028140a05028148241209048241028140a05028140a05028140a06209048241209040000000000000209048241209048241209048241028140a05028148241209048241028140a05028140a05028140a06209048241209040000000000000209048241209048241209048241028140a05028148241209048241028140a05028140a05028140a06209048241209040000000000000209048241209048241209048241028140a05028148241209048241028140a05028140a05028140a06209048241209040000000000000209048241209048241209048241028140a05028148241209048241028140a05028140a05028140a06209048241209040000000000000209048241209048241209048241028140a05028148241209048241028140a05028140a05028140a06209048241209040000000000000209048241209048241209048241028140a05028148241209048241028140a05028140a05028140a06209048241209040000000000000209048241209049048241209048028140a05028149048241209048028140a05028140a05028140a06209048241209040000000000000]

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

/-- A block of `k` ones. -/
abbrev ones (k : Nat) : List (Fin 2) := List.replicate k I

theorem ones_snoc : ∀ (k : Nat) (S : List (Fin 2)), ones k ++ I :: S = I :: (ones k ++ S)
  | 0, _ => rfl
  | k + 1, S => congrArg (I :: ·) (ones_snoc k S)

theorem ones_add : ∀ (a b : Nat), ones (a + b) = ones a ++ ones b
  | 0, b => by rw [Nat.zero_add]; rfl
  | a + 1, b => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact congrArg (I :: ·) (ones_add a b)

/-! ## Settling -/

/-- The run from `c` halts or enters the closed set. -/
abbrev Settles (c : Config 4 2) : Prop := Rank.Reaches machine (Rank.settled machineClosed) c

theorem settles_of_reaches {c c' : Config 4 2} (h : Reaches machine c c') (h' : Settles c') :
    Settles c :=
  Rank.reaches_of_reaches h h'

theorem settles_of_halts {c : Config 4 2} (h : Halts machine c) : Settles c :=
  Rank.reaches_settled_of_halts machineClosed machine c h

theorem hwf : machineClosed.wellFormed 2 = true := Mitm.wellFormed_of_check machineClosed_check

/-- Configurations that hold the same cells settle together. -/
theorem settles_same {q : Fin 4} {t t' : Tape 2} (h : t.Same t')
    (h' : Settles (.running q t')) : Settles (.running q t) :=
  (Rank.reaches_settled_congr hwf machine (c := .running q t) (c' := .running q t')
    ⟨rfl, h⟩).2 h'

/-! ## Holes, walks and rounds -/

/-- `C` on a 0, with a run of `c` ones and then a 0 and `X` to its left, `R` to its right. -/
def CZ (c : Nat) (X R : List (Fin 2)) : Config 4 2 := .running sC ⟨ones c ++ O :: X, O, R⟩

/-- A hole: `D` on a 0. -/
def Hole (L R : List (Fin 2)) : Config 4 2 := .running sD ⟨L, O, R⟩

/-- A hole moves one cell left through a 1 (`D0`, `B1`, `C0`). -/
theorem hole_step (L R : List (Fin 2)) : Reaches machine (Hole (I :: L) R) (Hole L (I :: R)) :=
  ⟨3, rfl⟩

/-- A hole moves left through a run of ones. -/
theorem hole_run : ∀ (k : Nat) (L R : List (Fin 2)),
    Reaches machine (Hole (ones k ++ L) R) (Hole L (ones k ++ R))
  | 0, _, _ => Reaches.refl machine _
  | k + 1, L, R => by
    have h := (hole_step (ones k ++ L) R).trans (hole_run k L (I :: R))
    rw [ones_snoc] at h
    exact h

/-- A hole meets a 0: `B` fills both and turns the 1 behind the hole into a 0, and `C` goes
    on right. -/
theorem hole_merge (X R : List (Fin 2)) :
    Reaches machine (Hole (O :: X) (I :: R)) (.running sC (Tape.atR (O :: I :: I :: X) R)) :=
  ⟨4, by cases R <;> rfl⟩

/-- The same at the left end of the tape. -/
theorem hole_merge_nil (R : List (Fin 2)) :
    Reaches machine (Hole [] (I :: R)) (.running sC (Tape.atR [O, I, I] R)) :=
  ⟨4, by cases R <;> rfl⟩

theorem loopsC : machine.loops .R sC I = true := rfl

/-- `C` passes a block of ones on its way right. -/
theorem sweepC (k : Nat) (L R : List (Fin 2)) :
    Reaches machine (.running sC (Tape.atR L (ones k ++ R)))
      (.running sC (Tape.atR (ones k ++ L) R)) := by
  have h := Reaches.sweepR machine sC (ones k) (all_replicate_of loopsC k) L R
  rw [List.reverse_replicate, List.map_replicate] at h
  exact h

/-- One round: three ones next to `C` become a hole with `1 0 1` behind it; the hole walks
    left through the run and merges with the 0 in front of it, and `C` walks back. -/
theorem round (c : Nat) (X R : List (Fin 2)) :
    Reaches machine (CZ (c + 3) X R) (CZ c (I :: I :: X) (I :: R)) := by
  have s1 : Reaches machine (CZ (c + 3) X R) (Hole (ones c ++ O :: X) (I :: O :: I :: R)) :=
    ⟨5, rfl⟩
  have s2 := hole_run c (O :: X) (I :: O :: I :: R)
  rw [ones_snoc] at s2
  have s3 := hole_merge X (ones c ++ O :: I :: R)
  have s4 := sweepC c (O :: I :: I :: X) (O :: I :: R)
  exact ((s1.trans s2).trans s3).trans s4

/-- `r` rounds. -/
theorem rounds : ∀ (r c : Nat) (X R : List (Fin 2)),
    Reaches machine (CZ (c + 3 * r) X R) (CZ c (ones (2 * r) ++ X) (ones r ++ R))
  | 0, _, _, _ => Reaches.refl machine _
  | r + 1, c, X, R => by
    have h := (round (c + 3 * r) X R).trans (rounds r c (I :: I :: X) (I :: R))
    rw [ones_snoc, ones_snoc, ones_snoc] at h
    rw [show c + 3 * (r + 1) = c + 3 * r + 3 by omega, show 2 * (r + 1) = 2 * r + 2 by omega]
    exact h

/-- A run of one: `A` reads the 0 in front of it and halts. -/
theorem end1 (X R : List (Fin 2)) : Halts machine (CZ 1 X R) := ⟨3, rfl⟩

/-- A run of two: `B` fills three 0s and turns `C`'s 1 into a 0, and `C` goes on right. -/
theorem end2 (X R : List (Fin 2)) :
    Reaches machine (CZ 2 X R) (.running sC (Tape.atR (O :: I :: I :: I :: X) R)) :=
  ⟨7, by cases R <;> rfl⟩

/-- No run: a hole. -/
theorem end0 (X R : List (Fin 2)) : Reaches machine (CZ 0 X R) (Hole X (I :: R)) := ⟨1, rfl⟩

/-! ## Two runs -/

/-- The frontier with two runs: `C` on the blank right of `1^a 0 1^b`. -/
abbrev S (a b : Nat) : Prop := Settles (CZ b (ones a) [])

theorem visit1 (a k : Nat) : S a (1 + 3 * k) :=
  settles_of_reaches (rounds k 1 (ones a) []) (settles_of_halts (end1 _ _))

theorem visit2 (a k : Nat) (h : S (a + 2 * k + 3) k) : S a (2 + 3 * k) := by
  have s1 := rounds k 2 (ones a) []
  have s2 := end2 (ones (2 * k) ++ ones a) (ones k ++ [])
  have s3 := sweepC k (O :: I :: I :: I :: (ones (2 * k) ++ ones a)) []
  refine settles_of_reaches ((s1.trans s2).trans s3) ?_
  have e : I :: I :: I :: (ones (2 * k) ++ ones a) = ones (a + 2 * k + 3) := by
    rw [show a + 2 * k + 3 = 2 * k + 3 + a by omega, ones_add]
    rfl
  rw [e]
  exact h

theorem visit0 (a k : Nat) (h : S 2 (a + 3 * k)) : S a (0 + 3 * k) := by
  have s1 := rounds k 0 (ones a) []
  have s2 := end0 (ones (2 * k) ++ ones a) (ones k)
  have e1 : ones (2 * k) ++ ones a = ones (2 * k + a) ++ [] := by rw [List.append_nil, ones_add]
  rw [List.append_nil] at s1
  rw [e1] at s1 s2
  have s3 := hole_run (2 * k + a) [] (I :: ones k)
  rw [ones_snoc] at s3
  have s4 := hole_merge_nil (ones (2 * k + a) ++ ones k)
  rw [show ones (2 * k + a) ++ ones k = ones (a + 3 * k) ++ [] by
    rw [List.append_nil, ← ones_add, show 2 * k + a + k = a + 3 * k by omega]] at s3 s4
  have s5 := sweepC (a + 3 * k) [O, I, I] []
  exact settles_of_reaches ((((s1.trans s2).trans s3).trans s4).trans s5) h

theorem S_one (a b : Nat) (h : b % 3 = 1) : S a b := by
  have := visit1 a (b / 3)
  rwa [show 1 + 3 * (b / 3) = b by omega] at this

theorem S_two (a k : Nat) (h : S (a + 2 * k + 3) k) : S a (3 * k + 2) := by
  have := visit2 a k h
  rwa [show 2 + 3 * k = 3 * k + 2 by omega] at this

theorem S_zero (a k : Nat) (h : S 2 (a + 3 * k)) : S a (3 * k) := by
  have := visit0 a k h
  rwa [show 0 + 3 * k = 3 * k by omega] at this

/-! ## Base 3 -/

/-- The steps `3k + 2` strip the trailing base-3 2s of `b`, `j` of them
    (`b + 1 = 3^j (Q + 1)`): then a digit 1 halts, and a 0 pops to `(2, a + b + j)`. -/
theorem strip : ∀ (j a b Q : Nat), b + 1 = 3 ^ j * (Q + 1) →
    (Q % 3 = 1 → S a b) ∧ (Q % 3 = 0 → S 2 (a + b + j) → S a b)
  | 0, a, b, Q, h => by
    rw [Nat.pow_zero, Nat.one_mul] at h
    refine ⟨fun hq => S_one a b (by omega), fun hq hs => ?_⟩
    have := S_zero a (b / 3) (by rwa [show a + 3 * (b / 3) = a + b + 0 by omega])
    rwa [show 3 * (b / 3) = b by omega] at this
  | j + 1, a, b, Q, h => by
    rw [Nat.pow_succ] at h
    -- `b + 1 = 3^j (Q + 1) · 3`, so `b = 3k + 2` with `k + 1 = 3^j (Q + 1)`
    have hk : b / 3 + 1 = 3 ^ j * (Q + 1) := by
      rw [Nat.mul_comm (3 ^ j), Nat.mul_assoc] at h; omega
    have hb : b = 3 * (b / 3) + 2 := by
      rw [Nat.mul_comm (3 ^ j), Nat.mul_assoc] at h; omega
    obtain ⟨h1, h0⟩ := strip j (a + 2 * (b / 3) + 3) (b / 3) Q hk
    refine ⟨fun hq => ?_, fun hq hs => ?_⟩
    · rw [hb]; exact S_two a _ (h1 hq)
    · rw [hb]
      refine S_two a _ (h0 hq ?_)
      rwa [show a + 2 * (b / 3) + 3 + b / 3 + j = a + b + (j + 1) by omega]

/-- Every number is `3^j (Q + 1) - 1` with `Q`'s last base-3 digit not 2. -/
theorem decomp (m : Nat) : ∃ j Q, m + 1 = 3 ^ j * (Q + 1) ∧ Q % 3 ≠ 2 := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    by_cases h : m % 3 = 2
    · obtain ⟨j, Q, hj, hQ⟩ := ih (m / 3) (by omega)
      refine ⟨j + 1, Q, ?_, hQ⟩
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ j), Nat.mul_assoc, ← hj]
      omega
    · exact ⟨0, m, by rw [Nat.pow_zero, Nat.one_mul], h⟩

theorem pow_pos3 : ∀ i : Nat, 0 < 3 ^ i
  | 0 => by decide
  | i + 1 => by have := pow_pos3 i; rw [Nat.pow_succ]; omega

theorem two_pow3 : ∀ i : Nat, i + 2 ≤ 2 * 3 ^ i
  | 0 => by decide
  | i + 1 => by
    have := two_pow3 i
    have := pow_pos3 i
    rw [Nat.pow_succ]; omega

theorem pow3_ge : ∀ j : Nat, 1 ≤ j → j + 2 ≤ 3 ^ j
  | 0, h => absurd h (by decide)
  | 1, _ => by decide
  | j + 2, _ => by
    have := pow3_ge (j + 1) (by omega)
    rw [Nat.pow_succ]; omega

theorem lin1 (P A B q u : Nat) (hi : u + 1 = P * (q + 1)) :
    P * A + P * B + u + 1 = P * (A + B + q + 1) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at *
  omega

theorem lin2 (P q₁ E u d : Nat) (hi : u + 1 = P * (3 * q₁ + 1)) (hu : u + d + 1 = P * (3 * E)) :
    3 * (P * q₁) + P + d = 3 * (P * E) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm] at hi
  rw [Nat.mul_left_comm] at hu
  omega

theorem mod3_zero (q : Nat) (h1 : q % 3 ≠ 2) (h2 : ¬ q % 3 = 1) : q % 3 = 0 := by omega

/-- The place of `u`'s first digit that is not 2 is below `J` when `u + 1 < 3^J`. -/
theorem below (J d u : Nat) (hu : u + d + 1 = 3 ^ J) (hd : ¬ d = 0) :
    ∃ i q, u + 1 = 3 ^ i * (q + 1) ∧ q % 3 ≠ 2 ∧ i < J := by
  obtain ⟨i, q, hi, hq⟩ := decomp u
  have hiJ : i < J := by
    refine Nat.lt_of_not_le fun hle => ?_
    have h1 : 3 ^ J ≤ 3 ^ i := Nat.pow_le_pow_right (by decide) hle
    have h2 : 3 ^ i ≤ 3 ^ i * (q + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  exact ⟨i, q, hi, hq, hiJ⟩

theorem pow_split (i e : Nat) : 3 ^ (i + 1 + e) = 3 ^ i * (3 * 3 ^ e) := by
  rw [Nat.pow_add, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 3]

/-- With a 1 in place `J = i + 1 + e`, the digits of `m` from place `i` on are
    `9·3^e Q₁ + 3·3^e + q`. -/
theorem digits_from (i e Q₁ u q : Nat) (hi : u + 1 = 3 ^ i * (q + 1)) :
    3 ^ (i + 1 + e + 1) * Q₁ + 3 ^ (i + 1 + e) + u + 1 =
      3 ^ i * (3 * (3 * 3 ^ e) * Q₁ + 3 * 3 ^ e + q + 1) := by
  have pJ1 : 3 ^ (i + 1 + e + 1) = 3 ^ i * (3 * (3 * 3 ^ e)) := by
    rw [Nat.pow_succ, pow_split, Nat.mul_assoc, Nat.mul_comm _ 3]
  rw [pJ1, pow_split, Nat.mul_assoc (3 ^ i)]
  exact lin1 _ _ _ _ _ hi

theorem digits_mod (e Q₁ q : Nat) : (3 * (3 * 3 ^ e) * Q₁ + 3 * 3 ^ e + q) % 3 = q % 3 := by
  rw [Nat.mul_assoc]; omega

/-- The next pop leaves `u + i + 2` below `3^J`: there is room for `i + 2`. -/
theorem room (i e q₁ u d : Nat) (hi : u + 1 = 3 ^ i * (3 * q₁ + 1))
    (hu : u + d + 1 = 3 ^ (i + 1 + e)) : i + 2 ≤ d := by
  have hP0 := pow_pos3 i
  rw [pow_split] at hu
  have hu' := lin2 _ _ _ _ _ hi hu
  have hlt : q₁ < 3 ^ e := by
    refine Nat.lt_of_not_le fun hle => ?_
    have := Nat.mul_le_mul_left (3 ^ i) hle
    omega
  have hle : 3 ^ i * q₁ + 3 ^ i ≤ 3 ^ i * 3 ^ e := by
    have := Nat.mul_le_mul_left (3 ^ i) hlt
    rwa [Nat.mul_succ] at this
  have h2 := two_pow3 i
  omega

/-- Once `m` holds a 1 in place `J ≥ 1` with `u < 3^J` below it, only `u` changes: it rises,
    stays below `3^J`, and `u = 3^J - 1` halts. By induction on `d = 3^J - 1 - u`. -/
theorem phase (J : Nat) (Q₁ : Nat) :
    ∀ d u, u + d + 1 = 3 ^ J → S 2 (3 ^ (J + 1) * Q₁ + 3 ^ J + u) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro u hu
    by_cases hd : d = 0
    · -- the trailing 2s reach the 1: halt
      subst hd
      refine (strip J 2 _ (3 * Q₁ + 1) ?_).1 (by omega)
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_add, Nat.mul_add]
      omega
    · obtain ⟨i, q, hi, hq, hiJ⟩ := below J d u hu hd
      obtain ⟨e, rfl⟩ : ∃ e, J = i + 1 + e := ⟨J - (i + 1), by omega⟩
      obtain ⟨st1, st0⟩ := strip i 2 _ _ (digits_from i e Q₁ u q hi)
      have hmod := digits_mod e Q₁ q
      by_cases hq1 : q % 3 = 1
      · exact st1 (hmod.trans hq1)
      · have hq0 := mod3_zero q hq hq1
        refine st0 (hmod.trans hq0) ?_
        -- the next pop: `u` rises by `i + 2` and stays below `3^J`
        obtain ⟨q₁, rfl⟩ : ∃ q₁, q = 3 * q₁ := ⟨q / 3, by omega⟩
        have hdi := room i e q₁ u d hi hu
        have key := ih (d - (i + 2)) (by omega) (u + i + 2) (by omega)
        rwa [show 3 ^ (i + 1 + e + 1) * Q₁ + 3 ^ (i + 1 + e) + (u + i + 2) =
          2 + (3 ^ (i + 1 + e + 1) * Q₁ + 3 ^ (i + 1 + e) + u) + i by omega] at key

theorem mul3_of_mod (Q : Nat) (h : Q % 3 = 0) : ∃ Q₁, Q = 3 * Q₁ := ⟨Q / 3, by omega⟩

theorem fit (j : Nat) (h : j + 2 ≤ 3 ^ j) : j + 1 + (3 ^ j - (j + 1) - 1) + 1 = 3 ^ j := by omega

theorem entry_arith (m j Q₁ : Nat) (h : m + 1 = 3 ^ j * (3 * Q₁ + 1)) :
    3 ^ (j + 1) * Q₁ + 3 ^ j + (j + 1) = 2 + m + j := by
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm] at h
  rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]
  omega

/-- A pop state whose trailing 2s are at least one: after one more pop it is in a phase. -/
theorem entry (m j Q : Nat) (hj : 1 ≤ j) (h : m + 1 = 3 ^ j * (Q + 1)) (hQ : Q % 3 ≠ 2) :
    S 2 m := by
  obtain ⟨st1, st0⟩ := strip j 2 m Q h
  by_cases hq1 : Q % 3 = 1
  · exact st1 hq1
  · have hq0 := mod3_zero Q hQ hq1
    refine st0 hq0 ?_
    obtain ⟨Q₁, rfl⟩ := mul3_of_mod Q hq0
    have key := phase j Q₁ (3 ^ j - (j + 1) - 1) (j + 1) (fit j (pow3_ge j hj))
    rwa [entry_arith m j Q₁ h] at key

theorem not_two (m Q Q' : Nat) (h : m = Q) (hq : Q % 3 = 0) (h' : 2 + m + 0 + 1 = Q' + 1)
    (hQ' : Q' % 3 ≠ 2) : False := by omega

/-- Every two-run frontier from a pop settles. -/
theorem S_pop (m : Nat) : S 2 m := by
  obtain ⟨j, Q, h, hQ⟩ := decomp m
  cases j with
  | succ j => exact entry m (j + 1) Q (Nat.succ_pos j) h hQ
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul] at h
    obtain ⟨st1, st0⟩ := strip 0 2 m Q (by rw [Nat.pow_zero, Nat.one_mul]; exact h)
    by_cases hq1 : Q % 3 = 1
    · exact st1 hq1
    · have hq0 := mod3_zero Q hQ hq1
      refine st0 hq0 ?_
      -- `m + 2` ends in a 2
      obtain ⟨j', Q', h', hQ'⟩ := decomp (2 + m + 0)
      cases j' with
      | succ j' => exact entry _ (j' + 1) Q' (Nat.succ_pos j') h' hQ'
      | zero =>
        rw [Nat.pow_zero, Nat.one_mul] at h'
        exact (not_two m Q Q' (Nat.succ.inj h) hq0 h' hQ').elim

theorem div3_lt (b : Nat) (h : b % 3 = 2) : b / 3 < b := by omega

theorem two_of (b : Nat) (h : b % 3 = 2) : 3 * (b / 3) + 2 = b := by omega

theorem zero_of (b : Nat) (h1 : ¬ b % 3 = 1) (h2 : ¬ b % 3 = 2) : 3 * (b / 3) = b := by omega

/-- Every two-run frontier settles. -/
theorem S_all (a b : Nat) : S a b := by
  induction b using Nat.strongRecOn generalizing a with
  | _ b ih =>
    by_cases h1 : b % 3 = 1
    · exact S_one a b h1
    by_cases h2 : b % 3 = 2
    · have := S_two a (b / 3) (ih (b / 3) (div3_lt b h2) _)
      rwa [two_of b h2] at this
    · have := S_zero a (b / 3) (S_pop _)
      rwa [zero_of b h1 h2] at this

/-! ## The exempt classes -/

theorem classL_lt (l : List (Fin 2)) : machineClosed.classL l < 13 := by
  obtain ⟨hL, _, hdL, _, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  exact machineClosed.classL_lt hL hdL l

theorem classR_lt (r : List (Fin 2)) : machineClosed.classR r < 6 := by
  obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  exact machineClosed.classR_lt hR hdR r

/-- Left classes only blanks lead to. -/
abbrev Lz (a : Nat) : Prop := a = 0
/-- Left classes only a block of ones leads to (read from the far end: blanks, then ones). -/
abbrev L1 (a : Nat) : Prop := a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 6
/-- Left classes only `1^a 0 1^b` leads to; these are the classes `machineExempt` marks. -/
abbrev L2 (a : Nat) : Prop :=
  a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 6 ∨ a = 9 ∨ a = 11

theorem dLz : ∀ (c : Fin 13) (x : Fin 2),
    Lz (machineClosed.dL c.val x.val) → x = O ∧ Lz c.val := by
  decide +kernel

theorem dL1 : ∀ (c : Fin 13) (x : Fin 2),
    L1 (machineClosed.dL c.val x.val) → (x = I ∧ L1 c.val) ∨ (x = O ∧ Lz c.val) := by
  decide +kernel

theorem dL2 : ∀ (c : Fin 13) (x : Fin 2),
    L2 (machineClosed.dL c.val x.val) → (x = I ∧ L2 c.val) ∨ (x = O ∧ L1 c.val) := by
  decide +kernel

/-- What the classes `Lz`, `L1` and `L2` say about a left half-tape, nearest cell first. -/
theorem classL_spec (l : List (Fin 2)) :
    (Lz (machineClosed.classL l) → SameCells l []) ∧
    (L1 (machineClosed.classL l) → ∃ a, SameCells l (ones a)) ∧
    (L2 (machineClosed.classL l) → ∃ a b, SameCells l (ones b ++ O :: ones a)) := by
  induction l with
  | nil =>
    exact ⟨fun _ => SameCells.refl _, fun _ => ⟨0, SameCells.refl _⟩,
      fun _ => ⟨0, 0, (SameCells.blank_cons (SameCells.refl [])).symm⟩⟩
  | cons x xs ih =>
    have pz := dLz ⟨machineClosed.classL xs, classL_lt xs⟩ x
    have p1 := dL1 ⟨machineClosed.classL xs, classL_lt xs⟩ x
    have p2 := dL2 ⟨machineClosed.classL xs, classL_lt xs⟩ x
    obtain ⟨iz, i1, i2⟩ := ih
    show (Lz (machineClosed.dL (machineClosed.classL xs) x.val) → _) ∧
      (L1 (machineClosed.dL (machineClosed.classL xs) x.val) → _) ∧
      (L2 (machineClosed.dL (machineClosed.classL xs) x.val) → _)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨rfl, hc⟩ := pz h
      exact (iz hc).blank_cons
    · rcases p1 h with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
      · obtain ⟨a, ha⟩ := i1 hc
        exact ⟨a + 1, ha.cons I⟩
      · exact ⟨0, (iz hc).blank_cons⟩
    · rcases p2 h with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
      · obtain ⟨a, b, hab⟩ := i2 hc
        exact ⟨a, b + 1, hab.cons I⟩
      · obtain ⟨a, ha⟩ := i1 hc
        exact ⟨a, 0, ha.cons O⟩

/-- Right class `0` is the blank half-tape. -/
theorem blank_of_classR : ∀ r : List (Fin 2), machineClosed.classR r = 0 → SameCells r []
  | [], _ => SameCells.refl _
  | x :: r, h => by
    have key : ∀ (b : Fin 6) (x : Fin 2), machineClosed.dR b.val x.val = 0 → b.val = 0 ∧ x = O := by
      decide +kernel
    obtain ⟨hb, hx⟩ := key ⟨_, classR_lt r⟩ x h
    subst hx
    exact SameCells.blank_cons (blank_of_classR r hb)

/-- The classes `machineExempt` marks: `C` on a blank with a blank right half and a left class
    in `L2`. -/
theorem machineExempt_spec : ∀ (a : Fin 13) (q : Fin 4) (s : Fin 2) (b : Fin 6),
    machineExempt a.val q.val s.val b.val = true → q = sC ∧ s = O ∧ b.val = 0 := by
  decide +kernel

theorem machineExempt_left : ∀ (a : Fin 13) (q : Fin 4) (s : Fin 2) (b : Fin 6),
    machineExempt a.val q.val s.val b.val = true → L2 a.val := by
  decide +kernel

/-- Every configuration in a class of `machineExempt` halts or enters the closed set. -/
theorem exempt_settles (q : Fin 4) (t : Tape 2)
    (h : (machineClosed.mark machineExempt).inN q t = true) : Settles (.running q t) := by
  rw [Mitm.mark_inN] at h
  have h2 := machineExempt_left ⟨_, classL_lt t.left⟩ q t.head ⟨_, classR_lt t.right⟩ h
  obtain ⟨rfl, hs, hb⟩ :=
    machineExempt_spec ⟨_, classL_lt t.left⟩ q t.head ⟨_, classR_lt t.right⟩ h
  obtain ⟨a, b, hab⟩ := (classL_spec t.left).2.2 h2
  cases t with
  | mk l hd r =>
    have hs' : hd = O := hs
    subst hs'
    exact settles_same (t' := ⟨ones b ++ O :: ones a, O, []⟩)
      ⟨rfl, hab, blank_of_classR r hb⟩ (S_all a b)

/-! ## The result -/

/-- Run the machine until it halts or enters `machineClosed`, and say which. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check exempt_settles)

/-- `---0LB_1RB0RC_1LD1RC_0LB0LA` halts from a configuration exactly when `decider` says so. -/
theorem decided_table : MachineDecidedBy machine decider :=
  machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check exempt_settles

/-- `machine` is the table of code 68,801,109, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 68801109 := by decide +kernel

/-- The same theorem for the machine of the hole's code. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 68801109) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Narrow.N37

#print axioms Decidability.M4N2.Narrow.N37.decided
