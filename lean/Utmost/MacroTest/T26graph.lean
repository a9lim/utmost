import Utmost.MacroGraph

namespace MacroGraphTest.T26graph

/-- Standard-format TM (4, 2): `1LB---_1RC0RB_1LD1LC_1RB0LA` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

def closed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 109 17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 26, 27, 26, 28, 29, 30, 31, 10, 11, 32, 33, 34, 35, 36, 37, 10, 11, 12, 13, 38, 39, 39, 40, 41, 42, 26, 26, 43, 44, 45, 13, 46, 47, 48, 5, 49, 50, 51, 52, 53, 54, 26, 26, 55, 56, 57, 21, 58, 59, 60, 26, 22, 23, 26, 26, 61, 21, 26, 26, 56, 26, 58, 59, 62, 63, 64, 13, 6, 7, 8, 9, 65, 13, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 26, 43, 44, 36, 37, 77, 13, 34, 35, 43, 44, 78, 42, 15, 40, 79, 80, 81, 82, 81, 82, 83, 13, 84, 85, 86, 87, 53, 54, 88, 73, 26, 26, 89, 90, 53, 54, 83, 13, 91, 92, 26, 26, 93, 94, 61, 21, 95, 5, 34, 35, 85, 96, 18, 19, 93, 94, 97, 26, 98, 99, 100, 33, 91, 92, 101, 71, 72, 73, 58, 59, 56, 26, 74, 75, 92, 96, 70, 71, 102, 103, 26, 26, 43, 44, 104, 13, 49, 50, 51, 52, 88, 73, 105, 17, 70, 71, 81, 82, 106, 107, 108, 5, 91, 92, 102, 103] [0, 1, 2, 3, 4, 5, 6, 5, 7, 8, 2, 9, 7, 8, 4, 10, 11, 8, 6, 1, 12, 13, 11, 8, 4, 14, 6, 14, 12, 15, 6, 16, 12, 15] 0x11800880000b28d5956800040000b28d000000030041a000000000082000014623a239d118a88440000a311d11cc0000020d0000000000044b28d5947800880000b28d0011800a804020000001000804000000000000000000000020d0106800000001442ea239d118a8844020da217511cc000000000011800880044000000110008c000000000011800880000020d0116800040000020d000000030045a00000001008a000000201000000000000000020100800000000022d000080020040200000000008000000000000000000000000000000000000000000020011000880000b28d5956800040000b28d0000000000000020d0106800000000000c0000000000000020d000600000000000000000000000044000000010008800000000000080000000000020000000000000002200000000000400000000100080000000220011800880044000200110008c000000200000000000000020d0106800000000020d000000030041a0000000000820000002230011800880044000001118008c0000020d0000000200446000000010088800000000000080000000000020000000000000022300118008800000000001000004000000000000000000040020d0107800800000000c0000000000000020f000600000000000200000000000018000000000002000014623a2115118a88440000a311d11cc0000000ca239d118a88440000a211511cc0000000000110008800000000001000004000000000000800000000000000000000000000000000000030041a000000000082000000201000000000000000000100800000000020d000000030041a020d0106808200000020d0000000200402020d0106808000000020d00000000000000000000000000000000220011000880044000000110008c00000000000000030041a020d0106808200000020f0000000000044020d0107800880000020d000000030041e000000000082800000201000080000000000000100800000000020f0011000a804020000001000804000000000011000a805020000001000804000000000000000000040b28d5947800800000300c0000000000000b28f180600000000000200000000000000b28d5946800000000b28d00000002005020000000000800000000000000000000018000000000002000000201000000000000000000100800000000000c0000000200402b28d5946808000000b28d0000000200402000000000080000000000000000000000000000000000000000020100000000000440000000100088000000220011800880044000200110008c000000220000000000000020d0106800000000002e0011800880044020d00170008c00000000000000000005c00000001000a800000201000080000000000020100800000000002e0011800a80402b28d5956808040000b28d000000102885c00000201510a800000201002880000000004020100800000001442ea239d10a80402000020100094400000000000000000004000000001000800000000000000000000000002000000000000000200000000000000000000000000000014422a2115118a88440000a211511cc000000000000000000000000000000000000000402000000102884400000201510880000000000288000000000402000000000000144220000000000040000000010008000014422a239d118a88440002a211511cc0000002000000000000040000000000008000000000000800000000000000000000000000002000000030041a020d0106808200000022d0011000880000020d0116800040000020d000000030045a00000001008a000014623a239d118a88440002a311d11cc0000022d00000c031655a00000001288a000000281000000000000000020140800000000b2ad000080020050200000000008000000000000000000000000000000000000000000000000000000000b28d5946800000000300c0000000000000b28d1806000000000000000000c031651a000000002882000000281000000000000000000140800000000b28d00000c031651ab28d5946a88200000b28d0000000200502b28d5946808000000b28d00000000000180000000000020000002230011000880044000001118008c0000000c00000c031651ab28d5946a88200000b28f0000000200446b28d5947808880000b28d0000001228c4600000201518880000000000288000000000402000000000000146230000000000000000000000000000000020a239d108800000000201000144000000000000001028844000002015108800014422a239d118a88440402a211511cc000144220000000000040020d0107800800001442ea239d118a8844020fa217511cc0000002000000c031651e000000002882800000281000080000000000000140800000000b28f00000c031651ab28d5946a88200000b2ad0011000a80502b28d5956808040000b28d000000102885c00000201510a800014623a239d118a88440402a311d11cc0001442e00000c031655ab28d5947a88a00001f6afa239d11aa8c46b28ffb57d19cc0000b2ad

def exempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 17 0x1e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a000000000000000000000000000001e72a00000000000000000

def graph : Utmost.MacroGraph.Graph 4 2 where
  nodes := [
    ⟨2, ⟨[], true⟩, ⟨[.cell 0, .cell 1], true⟩⟩,
    ⟨2, ⟨[.cell 1, .cell 0, .cell 0], true⟩, ⟨[], true⟩⟩,
    ⟨1, ⟨[.cell 0, .cell 0, .cell 0], true⟩, ⟨[], true⟩⟩,
    ⟨2, ⟨[], true⟩, ⟨[.cell 1, .cell 1, .cell 1], true⟩⟩]
  starts := 1
  rules := [
    (⟨⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1], false⟩⟩, some ⟨3, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1], false⟩⟩⟩, .direct [.micro 1]),
    (⟨⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 0], false⟩⟩, some ⟨3, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0], false⟩⟩⟩, .direct [.micro 1]),
    (⟨⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 0, .cell 0], true⟩⟩, some ⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩⟩, .direct [.micro 12]),
    (⟨⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 0, .cell 1], true⟩⟩, some ⟨2, ⟨[.cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 7]),
    (⟨⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1], false⟩⟩, some ⟨3, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1], false⟩⟩⟩, .direct [.micro 1]),
    (⟨⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0], false⟩⟩, some ⟨3, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 0], false⟩⟩⟩, .direct [.micro 1]),
    (⟨⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0], true⟩⟩, some ⟨2, ⟨[.cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩⟩, .direct [.micro 12]),
    (⟨⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩, some ⟨2, ⟨[.cell 0, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 8]),
    (⟨⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1], false⟩⟩, some ⟨2, ⟨[.cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 13]),
    (⟨⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 0], false⟩⟩, some ⟨2, ⟨[.cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 13]),
    (⟨⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 0, .cell 0], true⟩⟩, some ⟨2, ⟨[.cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩⟩, .direct [.micro 13]),
    (⟨⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩, some ⟨2, ⟨[.cell 0, .cell 0, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 9]),
    (⟨⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1], false⟩⟩, some ⟨3, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1], false⟩⟩⟩, .direct [.micro 1]),
    (⟨⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0], false⟩⟩, some ⟨3, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0], false⟩⟩⟩, .direct [.micro 1]),
    (⟨⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 0], true⟩⟩, some ⟨2, ⟨[.cell 0, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩⟩, .direct [.micro 14]),
    (⟨⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩, some ⟨2, ⟨[.cell 0, .cell 0, .cell 0, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 10]),
    (⟨⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1], false⟩⟩, some ⟨3, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1], false⟩⟩⟩, .direct [.micro 1]),
    (⟨⟨2, ⟨[.cell 0], false⟩, ⟨[.cell 0, .cell 1], false⟩⟩, some ⟨3, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1], false⟩⟩⟩, .direct [.micro 1]),
    (⟨⟨2, ⟨[.cell 0, .cell 0], true⟩, ⟨[.cell 0, .cell 1], false⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 12]),
    (⟨⟨2, ⟨[.cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1], false⟩⟩, some ⟨3, ⟨[.cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], false⟩⟩⟩, .direct [.micro 1]),
    (⟨⟨2, ⟨[.cell 0, .cell 1, .cell 0], true⟩, ⟨[.cell 0, .cell 1], false⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 13]),
    (⟨⟨2, ⟨[.cell 0, .cell 1, .cell 1], false⟩, ⟨[.cell 0, .cell 1], false⟩⟩, some ⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 14]),
    (⟨⟨2, ⟨[.cell 0, .cell 1, .cell 1, .cell 0], true⟩, ⟨[.cell 0, .cell 1], false⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 14]),
    (⟨⟨2, ⟨[.cell 0, .cell 1, .cell 1, .cell 1], false⟩, ⟨[.cell 0, .cell 1], false⟩⟩, some ⟨3, ⟨[.cell 1, .cell 1, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], false⟩⟩⟩, .direct [.micro 1]),
    (⟨⟨2, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 0], true⟩, ⟨[.cell 0, .cell 1], false⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 15]),
    (⟨⟨2, ⟨[.cell 0], false⟩, ⟨[.cell 0, .cell 1, .cell 0], false⟩⟩, some ⟨3, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0], false⟩⟩⟩, .direct [.micro 1]),
    (⟨⟨2, ⟨[.cell 0, .cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 0], false⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 12]),
    (⟨⟨2, ⟨[.cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 0], false⟩⟩, some ⟨3, ⟨[.cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0], false⟩⟩⟩, .direct [.micro 1]),
    (⟨⟨2, ⟨[.cell 0, .cell 1, .cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 0], false⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 13]),
    (⟨⟨2, ⟨[.cell 0, .cell 1, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 0], false⟩⟩, some ⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 14]),
    (⟨⟨2, ⟨[.cell 0, .cell 1, .cell 1, .cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 0], false⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 14]),
    (⟨⟨2, ⟨[.cell 0], false⟩, ⟨[.cell 0, .cell 1, .cell 0, .cell 0], true⟩⟩, some ⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩⟩, .direct [.micro 12]),
    (⟨⟨2, ⟨[.cell 0, .cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 0, .cell 0], true⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩⟩, .direct [.micro 12]),
    (⟨⟨2, ⟨[.cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 0, .cell 0], true⟩⟩, some ⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩⟩, .direct [.micro 13]),
    (⟨⟨2, ⟨[.cell 0, .cell 1, .cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 0, .cell 0], true⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩⟩, .direct [.micro 13]),
    (⟨⟨2, ⟨[.cell 0, .cell 1, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 0, .cell 0], true⟩⟩, some ⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩⟩, .direct [.micro 14]),
    (⟨⟨2, ⟨[.cell 0, .cell 1, .cell 1, .cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 0, .cell 0], true⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩⟩, .direct [.micro 14]),
    (⟨⟨2, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 0, .cell 1], true⟩⟩, some ⟨2, ⟨[.cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 7]),
    (⟨⟨2, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1], false⟩⟩, some ⟨2, ⟨[.cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 12]),
    (⟨⟨2, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0], false⟩⟩, some ⟨2, ⟨[.cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 12]),
    (⟨⟨2, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0], true⟩⟩, some ⟨2, ⟨[.cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩⟩, .direct [.micro 12]),
    (⟨⟨2, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩, some ⟨2, ⟨[.cell 0, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 8]),
    (⟨⟨2, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1], false⟩⟩, some ⟨2, ⟨[.cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 13]),
    (⟨⟨2, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 0], false⟩⟩, some ⟨2, ⟨[.cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 13]),
    (⟨⟨2, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 0, .cell 0], true⟩⟩, some ⟨2, ⟨[.cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩⟩, .direct [.micro 13]),
    (⟨⟨2, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩, some ⟨2, ⟨[.cell 0, .cell 0, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 9]),
    (⟨⟨2, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1], false⟩⟩, some ⟨2, ⟨[.cell 0, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 14]),
    (⟨⟨2, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0], false⟩⟩, some ⟨2, ⟨[.cell 0, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 14]),
    (⟨⟨2, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 0], true⟩⟩, some ⟨2, ⟨[.cell 0, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩⟩, .direct [.micro 14]),
    (⟨⟨2, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩, some ⟨2, ⟨[.cell 0, .cell 0, .cell 0, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 10]),
    (⟨⟨2, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1], false⟩⟩, some ⟨2, ⟨[.cell 0, .cell 0, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 15]),
    (⟨⟨2, ⟨[.cell 1], false⟩, ⟨[.cell 0, .cell 1], true⟩⟩, some ⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 6]),
    (⟨⟨2, ⟨[.cell 1, .cell 0], false⟩, ⟨[.cell 0, .cell 1], true⟩⟩, some ⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 6]),
    (⟨⟨2, ⟨[.cell 1, .cell 0, .cell 0], false⟩, ⟨[.cell 0, .cell 1], true⟩⟩, some ⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 6]),
    (⟨⟨2, ⟨[.cell 1, .cell 0, .cell 0, .cell 0], true⟩, ⟨[.cell 0, .cell 1], true⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 6]),
    (⟨⟨2, ⟨[.cell 1, .cell 0, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1], true⟩⟩, some ⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 7]),
    (⟨⟨2, ⟨[.cell 1, .cell 0, .cell 0, .cell 1, .cell 0], true⟩, ⟨[.cell 0, .cell 1], true⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 7]),
    (⟨⟨2, ⟨[.cell 1, .cell 0, .cell 0, .cell 1, .cell 1], false⟩, ⟨[.cell 0, .cell 1], true⟩⟩, some ⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 8]),
    (⟨⟨2, ⟨[.cell 1, .cell 0, .cell 0, .cell 1, .cell 1, .cell 0], true⟩, ⟨[.cell 0, .cell 1], true⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 8]),
    (⟨⟨2, ⟨[.cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1], true⟩⟩, some ⟨2, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 8]),
    (⟨⟨2, ⟨[.cell 1, .cell 1], true⟩, ⟨[.cell 0, .cell 1], true⟩⟩, none⟩, .direct [.micro 3]),
    (⟨⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0], true⟩⟩, some ⟨2, ⟨[.cell 1, .cell 0, .cell 0, .cell 0, .cell 0, .cell 0, .cell 0, .cell 1], false⟩, ⟨[], true⟩⟩⟩, .direct [.micro 9]),
    (⟨⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1], true⟩⟩, some ⟨1, ⟨[.cell 0, .cell 0, .cell 0, .cell 0, .cell 0, .cell 0, .cell 0, .cell 1], false⟩, ⟨[], true⟩⟩⟩, .direct [.micro 9]),
    (⟨⟨2, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1], true⟩, ⟨[.cell 0, .cell 1], false⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 15]),
    (⟨⟨2, ⟨[.cell 0, .cell 1, .cell 1, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 0], false⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 14]),
    (⟨⟨2, ⟨[.cell 0, .cell 1, .cell 1, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 0, .cell 0], true⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩⟩, .direct [.micro 14]),
    (⟨⟨2, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0], true⟩⟩, some ⟨2, ⟨[.cell 1, .cell 0, .cell 0, .cell 0, .cell 0, .cell 0, .cell 0, .cell 1], true⟩, ⟨[], true⟩⟩⟩, .direct [.micro 9]),
    (⟨⟨2, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1], true⟩⟩, some ⟨1, ⟨[.cell 0, .cell 0, .cell 0, .cell 0, .cell 0, .cell 0, .cell 0, .cell 1], true⟩, ⟨[], true⟩⟩⟩, .direct [.micro 9]),
    (⟨⟨2, ⟨[.cell 1, .cell 0, .cell 0, .cell 1, .cell 1, .cell 1], true⟩, ⟨[.cell 0, .cell 1], true⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 8]),
    (⟨⟨2, ⟨[.cell 1, .cell 0, .cell 0], false⟩, ⟨[], false⟩⟩, some ⟨3, ⟨[.cell 0, .cell 0], false⟩, ⟨[.cell 1, .cell 1], false⟩⟩⟩, .direct [.micro 1]),
    (⟨⟨2, ⟨[.cell 1, .cell 0, .cell 0, .cell 0], true⟩, ⟨[], false⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 6]),
    (⟨⟨2, ⟨[.cell 1, .cell 0, .cell 0, .cell 1], true⟩, ⟨[], false⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 1, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 6]),
    (⟨⟨2, ⟨[.cell 1, .cell 0, .cell 0], false⟩, ⟨[.cell 0], true⟩⟩, some ⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩⟩, .direct [.micro 6]),
    (⟨⟨2, ⟨[.cell 1, .cell 0, .cell 0, .cell 0], true⟩, ⟨[.cell 0], true⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩⟩, .direct [.micro 6]),
    (⟨⟨2, ⟨[.cell 1, .cell 0, .cell 0, .cell 1], true⟩, ⟨[.cell 0], true⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 1, .cell 1, .cell 1, .cell 0, .cell 1], true⟩⟩⟩, .direct [.micro 6]),
    (⟨⟨2, ⟨[.cell 1, .cell 0, .cell 0], true⟩, ⟨[.cell 1], true⟩⟩, some ⟨2, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 2]),
    (⟨⟨1, ⟨[.cell 0, .cell 0, .cell 0], true⟩, ⟨[], false⟩⟩, some ⟨2, ⟨[.cell 1, .cell 0, .cell 0, .cell 0], true⟩, ⟨[], false⟩⟩⟩, .direct [.micro 1]),
    (⟨⟨1, ⟨[.cell 0, .cell 0, .cell 0], true⟩, ⟨[.cell 0], true⟩⟩, some ⟨2, ⟨[.cell 1, .cell 0, .cell 0, .cell 0], true⟩, ⟨[], true⟩⟩⟩, .direct [.micro 1]),
    (⟨⟨1, ⟨[.cell 0, .cell 0, .cell 0], true⟩, ⟨[.cell 1], true⟩⟩, some ⟨1, ⟨[.cell 0, .cell 0, .cell 0, .cell 0], true⟩, ⟨[], true⟩⟩⟩, .direct [.micro 1]),
    (⟨⟨2, ⟨[], false⟩, ⟨[.cell 1, .cell 1, .cell 1], true⟩⟩, some ⟨2, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 1]),
    (⟨⟨2, ⟨[.cell 0], true⟩, ⟨[.cell 1, .cell 1, .cell 1], true⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 1]),
    (⟨⟨2, ⟨[.cell 1], true⟩, ⟨[.cell 1, .cell 1, .cell 1], true⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 1, .cell 1, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 1])]
  edges := [
    ⟨0, 0, .marked⟩,
    ⟨0, 1, .marked⟩,
    ⟨0, 2, (.node 0)⟩,
    ⟨0, 3, (.node 0)⟩,
    ⟨0, 4, .marked⟩,
    ⟨0, 5, .marked⟩,
    ⟨0, 6, (.node 0)⟩,
    ⟨0, 7, (.node 0)⟩,
    ⟨0, 8, (.node 0)⟩,
    ⟨0, 9, (.node 0)⟩,
    ⟨0, 10, (.node 0)⟩,
    ⟨0, 11, (.node 0)⟩,
    ⟨0, 12, .marked⟩,
    ⟨0, 13, .marked⟩,
    ⟨0, 14, (.node 0)⟩,
    ⟨0, 15, (.node 0)⟩,
    ⟨0, 16, .marked⟩,
    ⟨0, 61, (.node 1)⟩,
    ⟨0, 62, (.node 2)⟩,
    ⟨0, 17, .marked⟩,
    ⟨0, 18, (.node 0)⟩,
    ⟨0, 19, .marked⟩,
    ⟨0, 20, (.node 0)⟩,
    ⟨0, 21, (.node 0)⟩,
    ⟨0, 22, (.node 0)⟩,
    ⟨0, 23, .marked⟩,
    ⟨0, 24, (.node 0)⟩,
    ⟨0, 63, (.node 3)⟩,
    ⟨0, 25, .marked⟩,
    ⟨0, 26, (.node 0)⟩,
    ⟨0, 27, .marked⟩,
    ⟨0, 28, (.node 0)⟩,
    ⟨0, 29, (.node 0)⟩,
    ⟨0, 30, (.node 0)⟩,
    ⟨0, 64, (.node 3)⟩,
    ⟨0, 31, (.node 0)⟩,
    ⟨0, 32, (.node 0)⟩,
    ⟨0, 33, (.node 0)⟩,
    ⟨0, 34, (.node 0)⟩,
    ⟨0, 35, (.node 0)⟩,
    ⟨0, 36, (.node 0)⟩,
    ⟨0, 65, (.node 3)⟩,
    ⟨0, 37, (.node 0)⟩,
    ⟨0, 38, (.node 0)⟩,
    ⟨0, 39, (.node 0)⟩,
    ⟨0, 40, (.node 0)⟩,
    ⟨0, 41, (.node 0)⟩,
    ⟨0, 42, (.node 0)⟩,
    ⟨0, 43, (.node 0)⟩,
    ⟨0, 44, (.node 0)⟩,
    ⟨0, 45, (.node 0)⟩,
    ⟨0, 46, (.node 0)⟩,
    ⟨0, 47, (.node 0)⟩,
    ⟨0, 48, (.node 0)⟩,
    ⟨0, 49, (.node 0)⟩,
    ⟨0, 50, (.node 0)⟩,
    ⟨0, 66, (.node 1)⟩,
    ⟨0, 67, (.node 2)⟩,
    ⟨0, 51, (.node 0)⟩,
    ⟨0, 52, (.node 0)⟩,
    ⟨0, 53, (.node 0)⟩,
    ⟨0, 54, (.node 0)⟩,
    ⟨0, 55, (.node 0)⟩,
    ⟨0, 56, (.node 0)⟩,
    ⟨0, 57, (.node 0)⟩,
    ⟨0, 58, (.node 0)⟩,
    ⟨0, 68, (.node 3)⟩,
    ⟨0, 59, (.node 0)⟩,
    ⟨0, 60, .halt⟩,
    ⟨1, 69, .marked⟩,
    ⟨1, 70, (.node 0)⟩,
    ⟨1, 71, (.node 3)⟩,
    ⟨1, 72, (.node 0)⟩,
    ⟨1, 73, (.node 0)⟩,
    ⟨1, 74, (.node 3)⟩,
    ⟨1, 75, (.node 0)⟩,
    ⟨2, 76, (.node 1)⟩,
    ⟨2, 77, (.node 1)⟩,
    ⟨2, 78, (.node 2)⟩,
    ⟨3, 79, (.node 0)⟩,
    ⟨3, 80, (.node 0)⟩,
    ⟨3, 81, (.node 3)⟩]
  splits := [
    .tail false (.tail true (.leaf 0) (.cell (.tail true (.leaf 1) (.cell (.leaf 2) (.cell (.leaf 3) .done))) (.cell (.tail true (.leaf 4) (.cell (.tail true (.leaf 5) (.cell (.leaf 6) (.cell (.leaf 7) .done))) (.cell (.tail true (.leaf 8) (.cell (.tail true (.leaf 9) (.cell (.leaf 10) (.cell (.leaf 11) .done))) (.cell (.tail true (.leaf 12) (.cell (.tail true (.leaf 13) (.cell (.leaf 14) (.cell (.leaf 15) .done))) (.cell (.tail true (.leaf 16) (.cell (.leaf 17) (.cell (.leaf 18) .done))) .done))) .done))) .done))) .done))) (.cell (.tail true (.tail false (.leaf 19) (.cell (.leaf 20) (.cell (.tail false (.leaf 21) (.cell (.leaf 22) (.cell (.tail false (.leaf 23) (.cell (.leaf 24) (.cell (.tail false (.leaf 25) (.cell (.leaf 26) (.cell (.leaf 27) .done))) .done))) .done))) .done))) (.cell (.tail true (.tail false (.leaf 28) (.cell (.leaf 29) (.cell (.tail false (.leaf 30) (.cell (.leaf 31) (.cell (.tail false (.leaf 32) (.cell (.leaf 33) (.cell (.leaf 34) .done))) .done))) .done))) (.cell (.tail false (.leaf 35) (.cell (.leaf 36) (.cell (.tail false (.leaf 37) (.cell (.leaf 38) (.cell (.tail false (.leaf 39) (.cell (.leaf 40) (.cell (.leaf 41) .done))) .done))) .done))) (.cell (.leaf 42) .done))) (.cell (.tail true (.leaf 43) (.cell (.tail true (.leaf 44) (.cell (.leaf 45) (.cell (.leaf 46) .done))) (.cell (.tail true (.leaf 47) (.cell (.tail true (.leaf 48) (.cell (.leaf 49) (.cell (.leaf 50) .done))) (.cell (.tail true (.leaf 51) (.cell (.tail true (.leaf 52) (.cell (.leaf 53) (.cell (.leaf 54) .done))) (.cell (.tail true (.leaf 55) (.cell (.leaf 56) (.cell (.leaf 57) .done))) .done))) .done))) .done))) .done))) (.cell (.tail false (.leaf 58) (.cell (.tail false (.leaf 59) (.cell (.tail false (.leaf 60) (.cell (.leaf 61) (.cell (.tail false (.leaf 62) (.cell (.leaf 63) (.cell (.tail false (.leaf 64) (.cell (.leaf 65) (.cell (.leaf 66) .done))) .done))) .done))) (.cell (.leaf 67) .done))) (.cell (.leaf 68) .done))) .done)),
    .tail true (.tail false (.leaf 69) (.cell (.leaf 70) (.cell (.leaf 71) .done))) (.cell (.tail false (.leaf 72) (.cell (.leaf 73) (.cell (.leaf 74) .done))) (.cell (.leaf 75) .done)),
    .tail true (.leaf 76) (.cell (.leaf 77) (.cell (.leaf 78) .done)),
    .tail false (.leaf 79) (.cell (.leaf 80) (.cell (.leaf 81) .done))]
  SL := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108]
  SR := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

theorem graph_check : graph.check machine closed exempt = true := by decide +kernel

/-- `hE` for `closed` and `exempt`, given that `graph.ltg` has no infinite path. -/
theorem hE (hwf : WellFounded (fun t s => Utmost.Ltg.Step graph.ltg s t)) :
    ∀ q t, (closed.mark exempt).inN q t = true →
      Utmost.Rank.Reaches machine (Utmost.Rank.settled closed) (.running q t) :=
  graph.hE graph_check hwf

end MacroGraphTest.T26graph
