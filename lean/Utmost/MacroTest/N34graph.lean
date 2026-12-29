import Utmost.MacroGraph

namespace MacroGraphTest.N34graph

/-- Standard-format TM (4, 2): `---1LB_1LC1RD_1RD0LD_1LA0RB` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

def closed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 8 9 [0, 1, 2, 3, 4, 1, 2, 5, 6, 1, 2, 7, 6, 1, 2, 5] [0, 1, 2, 3, 4, 5, 2, 6, 7, 5, 2, 3, 2, 8, 7, 5, 2, 6] 0x8000002000000000000000002000040000008000002000000000000000002000040000008000002000000000000000002000040000008000002000000000000000002000040000

def exempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 9 0x200000

def graph : Utmost.MacroGraph.Graph 4 2 where
  nodes := [
    ⟨1, ⟨[], true⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩,
    ⟨1, ⟨[.cell 0, .cell 1, .cell 1], true⟩, ⟨[], true⟩⟩,
    ⟨3, ⟨[.cell 1, .cell 0, .cell 1], true⟩, ⟨[], true⟩⟩]
  starts := 1
  rules := [
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1], false⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 1], false⟩⟩⟩, .direct [.micro 4]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0], false⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 1, .cell 0], false⟩⟩⟩, .direct [.micro 4]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0], false⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 1, .cell 0, .cell 0], false⟩⟩⟩, .direct [.micro 4]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0, .cell 0], false⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 1, .cell 0, .cell 0, .cell 0], false⟩⟩⟩, .direct [.micro 4]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0, .cell 0, .cell 0], false⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 1, .cell 0, .cell 0, .cell 0, .cell 0], false⟩⟩⟩, .direct [.micro 4]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0, .cell 0, .cell 1], false⟩⟩, some ⟨1, ⟨[.cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], false⟩⟩⟩, .direct [.micro 17]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0, .cell 0, .cell 1, .cell 0], true⟩⟩, some ⟨1, ⟨[.cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 17]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0, .cell 0, .cell 1, .cell 1], true⟩⟩, some ⟨1, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 11]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0, .cell 1], false⟩⟩, some ⟨1, ⟨[.cell 1, .cell 1, .cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], false⟩⟩⟩, .direct [.micro 14]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0, .cell 1, .cell 0], true⟩⟩, some ⟨1, ⟨[.cell 1, .cell 1, .cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 14]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0, .cell 1, .cell 1], true⟩⟩, some ⟨1, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 8]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩, some ⟨1, ⟨[.cell 1, .cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], false⟩⟩⟩, .direct [.micro 11]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1, .cell 0], true⟩⟩, some ⟨1, ⟨[.cell 1, .cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 11]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1, .cell 1], true⟩⟩, some ⟨1, ⟨[.cell 0, .cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 5]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1], false⟩⟩, some ⟨1, ⟨[.cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], false⟩⟩⟩, .direct [.micro 8]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 0], true⟩⟩, some ⟨1, ⟨[.cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 8]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1], false⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 1], false⟩⟩⟩, .direct [.micro 6]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0], false⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 1, .cell 0], false⟩⟩⟩, .direct [.micro 6]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 0], false⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 1, .cell 0, .cell 0], false⟩⟩⟩, .direct [.micro 6]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩, some ⟨1, ⟨[.cell 1, .cell 1, .cell 0, .cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], false⟩⟩⟩, .direct [.micro 13]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1, .cell 0], true⟩⟩, some ⟨1, ⟨[.cell 1, .cell 1, .cell 0, .cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 13]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1, .cell 1], true⟩⟩, some ⟨1, ⟨[.cell 0, .cell 1, .cell 0, .cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 7]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1], false⟩⟩, some ⟨1, ⟨[.cell 1, .cell 0, .cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], false⟩⟩⟩, .direct [.micro 10]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0], true⟩⟩, some ⟨1, ⟨[.cell 1, .cell 0, .cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 10]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1], false⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1, .cell 0, .cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 1], false⟩⟩⟩, .direct [.micro 8]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1], false⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 1], false⟩⟩⟩, .direct [.micro 4]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0], false⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 1, .cell 0], false⟩⟩⟩, .direct [.micro 4]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0], false⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 1, .cell 0, .cell 0], false⟩⟩⟩, .direct [.micro 4]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0, .cell 0], false⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 1, .cell 0, .cell 0, .cell 0], false⟩⟩⟩, .direct [.micro 4]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0, .cell 0, .cell 0], false⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 1, .cell 0, .cell 0, .cell 0, .cell 0], false⟩⟩⟩, .direct [.micro 4]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0, .cell 0, .cell 1], false⟩⟩, some ⟨1, ⟨[.cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], false⟩⟩⟩, .direct [.micro 17]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0, .cell 0, .cell 1, .cell 0], true⟩⟩, some ⟨1, ⟨[.cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 17]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0, .cell 0, .cell 1, .cell 1], true⟩⟩, some ⟨1, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 11]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0, .cell 1], false⟩⟩, some ⟨1, ⟨[.cell 1, .cell 1, .cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], false⟩⟩⟩, .direct [.micro 14]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0, .cell 1, .cell 0], true⟩⟩, some ⟨1, ⟨[.cell 1, .cell 1, .cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 14]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0, .cell 1, .cell 1], true⟩⟩, some ⟨1, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 8]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩, some ⟨1, ⟨[.cell 1, .cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], false⟩⟩⟩, .direct [.micro 11]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1, .cell 0], true⟩⟩, some ⟨1, ⟨[.cell 1, .cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 11]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1, .cell 1], true⟩⟩, some ⟨1, ⟨[.cell 0, .cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 5]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1], false⟩⟩, some ⟨1, ⟨[.cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], false⟩⟩⟩, .direct [.micro 8]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 0], true⟩⟩, some ⟨1, ⟨[.cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 8]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1], false⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 1], false⟩⟩⟩, .direct [.micro 6]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0], false⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 1, .cell 0], false⟩⟩⟩, .direct [.micro 6]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 0], false⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 1, .cell 0, .cell 0], false⟩⟩⟩, .direct [.micro 6]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], false⟩⟩, some ⟨1, ⟨[.cell 1, .cell 1, .cell 0, .cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], false⟩⟩⟩, .direct [.micro 13]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1, .cell 0], true⟩⟩, some ⟨1, ⟨[.cell 1, .cell 1, .cell 0, .cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 13]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1, .cell 1], true⟩⟩, some ⟨1, ⟨[.cell 0, .cell 1, .cell 0, .cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 7]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1], false⟩⟩, some ⟨1, ⟨[.cell 1, .cell 0, .cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], false⟩⟩⟩, .direct [.micro 10]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0], true⟩⟩, some ⟨1, ⟨[.cell 1, .cell 0, .cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 10]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1], false⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1, .cell 0, .cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 1], false⟩⟩⟩, .direct [.micro 8]),
    (⟨⟨1, ⟨[.cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩, none⟩, .direct [.micro 4]),
    (⟨⟨1, ⟨[.cell 1, .cell 0], false⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩, none⟩, .direct [.micro 4]),
    (⟨⟨1, ⟨[.cell 1, .cell 0, .cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩, none⟩, .direct [.micro 4]),
    (⟨⟨1, ⟨[.cell 1, .cell 0, .cell 1], false⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩, some ⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 4]),
    (⟨⟨1, ⟨[.cell 1, .cell 0, .cell 1, .cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩, some ⟨1, ⟨[], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 4]),
    (⟨⟨1, ⟨[.cell 1, .cell 0, .cell 1, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩, some ⟨1, ⟨[.cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 9]),
    (⟨⟨1, ⟨[.cell 1, .cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩, some ⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 3]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0, .cell 0, .cell 0, .cell 0], true⟩⟩, some ⟨1, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], false⟩, ⟨[], true⟩⟩⟩, .direct [.micro 20]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0, .cell 0, .cell 0, .cell 1], true⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], false⟩, ⟨[], true⟩⟩⟩, .direct [.micro 18]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 0, .cell 0], true⟩⟩, some ⟨1, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1, .cell 0, .cell 1], false⟩, ⟨[], true⟩⟩⟩, .direct [.micro 16]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 0, .cell 1], true⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1, .cell 0, .cell 1], false⟩, ⟨[], true⟩⟩⟩, .direct [.micro 14]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0], true⟩⟩, some ⟨1, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1, .cell 0, .cell 1, .cell 0, .cell 1], false⟩, ⟨[], true⟩⟩⟩, .direct [.micro 12]),
    (⟨⟨1, ⟨[], false⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1], true⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1, .cell 0, .cell 1, .cell 0, .cell 1, .cell 0, .cell 1], false⟩, ⟨[], true⟩⟩⟩, .direct [.micro 10]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0, .cell 0, .cell 0, .cell 0], true⟩⟩, some ⟨1, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], true⟩, ⟨[], true⟩⟩⟩, .direct [.micro 20]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 0, .cell 0, .cell 0, .cell 1], true⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1], true⟩, ⟨[], true⟩⟩⟩, .direct [.micro 18]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 0, .cell 0], true⟩⟩, some ⟨1, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1, .cell 0, .cell 1], true⟩, ⟨[], true⟩⟩⟩, .direct [.micro 16]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0, .cell 0, .cell 1], true⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1, .cell 1, .cell 1, .cell 0, .cell 1, .cell 0, .cell 1], true⟩, ⟨[], true⟩⟩⟩, .direct [.micro 14]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 0], true⟩⟩, some ⟨1, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1, .cell 0, .cell 1, .cell 0, .cell 1], true⟩, ⟨[], true⟩⟩⟩, .direct [.micro 12]),
    (⟨⟨1, ⟨[.cell 0], true⟩, ⟨[.cell 0, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1, .cell 1], true⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1, .cell 0, .cell 1, .cell 0, .cell 1, .cell 0, .cell 1], true⟩, ⟨[], true⟩⟩⟩, .direct [.micro 10]),
    (⟨⟨1, ⟨[.cell 0, .cell 1, .cell 1], true⟩, ⟨[], false⟩⟩, some ⟨2, ⟨[.cell 1, .cell 1], true⟩, ⟨[.cell 0, .cell 1], false⟩⟩⟩, .direct [.micro 1]),
    (⟨⟨1, ⟨[.cell 0, .cell 1, .cell 1], true⟩, ⟨[.cell 0], true⟩⟩, some ⟨1, ⟨[.cell 0, .cell 1, .cell 1, .cell 1], true⟩, ⟨[], true⟩⟩⟩, .direct [.micro 3]),
    (⟨⟨1, ⟨[.cell 0, .cell 1, .cell 1], true⟩, ⟨[.cell 1], true⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1, .cell 1], true⟩, ⟨[], true⟩⟩⟩, .direct [.micro 1]),
    (⟨⟨3, ⟨[.cell 1, .cell 0, .cell 1], true⟩, ⟨[], false⟩⟩, some ⟨1, ⟨[.cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], false⟩⟩⟩, .direct [.micro 2]),
    (⟨⟨3, ⟨[.cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 0], true⟩⟩, some ⟨1, ⟨[.cell 1], true⟩, ⟨[.cell 0, .cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 2]),
    (⟨⟨3, ⟨[.cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 1], false⟩⟩, some ⟨1, ⟨[.cell 0, .cell 1, .cell 0, .cell 1], true⟩, ⟨[], false⟩⟩⟩, .direct [.micro 1]),
    (⟨⟨3, ⟨[.cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 1, .cell 0], true⟩⟩, some ⟨1, ⟨[.cell 0, .cell 1, .cell 1, .cell 0, .cell 1], true⟩, ⟨[], true⟩⟩⟩, .direct [.micro 4]),
    (⟨⟨3, ⟨[.cell 1, .cell 0, .cell 1], true⟩, ⟨[.cell 1, .cell 1], true⟩⟩, some ⟨3, ⟨[.cell 1, .cell 0, .cell 1, .cell 0, .cell 1], true⟩, ⟨[], true⟩⟩⟩, .direct [.micro 2])]
  edges := [
    ⟨0, 0, .marked⟩,
    ⟨0, 1, .marked⟩,
    ⟨0, 2, .marked⟩,
    ⟨0, 3, .marked⟩,
    ⟨0, 4, .marked⟩,
    ⟨0, 57, (.node 1)⟩,
    ⟨0, 58, (.node 2)⟩,
    ⟨0, 5, (.node 0)⟩,
    ⟨0, 6, (.node 0)⟩,
    ⟨0, 7, (.node 0)⟩,
    ⟨0, 8, (.node 0)⟩,
    ⟨0, 9, (.node 0)⟩,
    ⟨0, 10, (.node 0)⟩,
    ⟨0, 11, (.node 0)⟩,
    ⟨0, 12, (.node 0)⟩,
    ⟨0, 13, (.node 0)⟩,
    ⟨0, 14, (.node 0)⟩,
    ⟨0, 15, (.node 0)⟩,
    ⟨0, 16, .marked⟩,
    ⟨0, 17, .marked⟩,
    ⟨0, 18, .marked⟩,
    ⟨0, 59, (.node 1)⟩,
    ⟨0, 60, (.node 2)⟩,
    ⟨0, 19, (.node 0)⟩,
    ⟨0, 20, (.node 0)⟩,
    ⟨0, 21, (.node 0)⟩,
    ⟨0, 22, (.node 0)⟩,
    ⟨0, 23, (.node 0)⟩,
    ⟨0, 24, .marked⟩,
    ⟨0, 61, (.node 1)⟩,
    ⟨0, 62, (.node 2)⟩,
    ⟨0, 25, .marked⟩,
    ⟨0, 26, .marked⟩,
    ⟨0, 27, .marked⟩,
    ⟨0, 28, .marked⟩,
    ⟨0, 29, .marked⟩,
    ⟨0, 63, (.node 1)⟩,
    ⟨0, 64, (.node 2)⟩,
    ⟨0, 30, (.node 0)⟩,
    ⟨0, 31, (.node 0)⟩,
    ⟨0, 32, (.node 0)⟩,
    ⟨0, 33, (.node 0)⟩,
    ⟨0, 34, (.node 0)⟩,
    ⟨0, 35, (.node 0)⟩,
    ⟨0, 36, (.node 0)⟩,
    ⟨0, 37, (.node 0)⟩,
    ⟨0, 38, (.node 0)⟩,
    ⟨0, 39, (.node 0)⟩,
    ⟨0, 40, (.node 0)⟩,
    ⟨0, 41, .marked⟩,
    ⟨0, 42, .marked⟩,
    ⟨0, 43, .marked⟩,
    ⟨0, 65, (.node 1)⟩,
    ⟨0, 66, (.node 2)⟩,
    ⟨0, 44, (.node 0)⟩,
    ⟨0, 45, (.node 0)⟩,
    ⟨0, 46, (.node 0)⟩,
    ⟨0, 47, (.node 0)⟩,
    ⟨0, 48, (.node 0)⟩,
    ⟨0, 49, .marked⟩,
    ⟨0, 67, (.node 1)⟩,
    ⟨0, 68, (.node 2)⟩,
    ⟨0, 50, .halt⟩,
    ⟨0, 51, .halt⟩,
    ⟨0, 52, .halt⟩,
    ⟨0, 53, (.node 0)⟩,
    ⟨0, 54, (.node 0)⟩,
    ⟨0, 55, (.node 0)⟩,
    ⟨0, 56, (.node 0)⟩,
    ⟨1, 69, .marked⟩,
    ⟨1, 70, (.node 1)⟩,
    ⟨1, 71, (.node 2)⟩,
    ⟨2, 72, (.node 0)⟩,
    ⟨2, 73, (.node 0)⟩,
    ⟨2, 74, .marked⟩,
    ⟨2, 75, (.node 1)⟩,
    ⟨2, 76, (.node 2)⟩]
  splits := [
    .tail false (.tail true (.leaf 0) (.cell (.tail true (.leaf 1) (.cell (.tail true (.leaf 2) (.cell (.tail true (.leaf 3) (.cell (.tail true (.leaf 4) (.cell (.leaf 5) (.cell (.leaf 6) .done))) (.cell (.tail true (.leaf 7) (.cell (.leaf 8) (.cell (.leaf 9) .done))) .done))) (.cell (.tail true (.leaf 10) (.cell (.leaf 11) (.cell (.leaf 12) .done))) .done))) (.cell (.tail true (.leaf 13) (.cell (.leaf 14) (.cell (.leaf 15) .done))) .done))) (.cell (.tail true (.leaf 16) (.cell (.leaf 17) (.cell (.tail true (.leaf 18) (.cell (.tail true (.leaf 19) (.cell (.tail true (.leaf 20) (.cell (.leaf 21) (.cell (.leaf 22) .done))) (.cell (.tail true (.leaf 23) (.cell (.leaf 24) (.cell (.leaf 25) .done))) .done))) (.cell (.tail true (.leaf 26) (.cell (.leaf 27) (.cell (.tail true (.leaf 28) (.cell (.leaf 29) (.cell (.leaf 30) .done))) .done))) .done))) .done))) .done))) (.cell (.tail true (.leaf 31) (.cell (.tail true (.leaf 32) (.cell (.tail true (.leaf 33) (.cell (.tail true (.leaf 34) (.cell (.tail true (.leaf 35) (.cell (.leaf 36) (.cell (.leaf 37) .done))) (.cell (.tail true (.leaf 38) (.cell (.leaf 39) (.cell (.leaf 40) .done))) .done))) (.cell (.tail true (.leaf 41) (.cell (.leaf 42) (.cell (.leaf 43) .done))) .done))) (.cell (.tail true (.leaf 44) (.cell (.leaf 45) (.cell (.leaf 46) .done))) .done))) (.cell (.tail true (.leaf 47) (.cell (.leaf 48) (.cell (.tail true (.leaf 49) (.cell (.tail true (.leaf 50) (.cell (.tail true (.leaf 51) (.cell (.leaf 52) (.cell (.leaf 53) .done))) (.cell (.tail true (.leaf 54) (.cell (.leaf 55) (.cell (.leaf 56) .done))) .done))) (.cell (.tail true (.leaf 57) (.cell (.leaf 58) (.cell (.tail true (.leaf 59) (.cell (.leaf 60) (.cell (.leaf 61) .done))) .done))) .done))) .done))) .done))) (.cell (.tail false (.leaf 62) (.cell (.tail false (.leaf 63) (.cell (.leaf 64) (.cell (.tail false (.leaf 65) (.cell (.leaf 66) (.cell (.leaf 67) .done))) .done))) (.cell (.leaf 68) .done))) .done)),
    .tail true (.leaf 69) (.cell (.leaf 70) (.cell (.leaf 71) .done)),
    .tail true (.leaf 72) (.cell (.leaf 73) (.cell (.tail true (.leaf 74) (.cell (.leaf 75) (.cell (.leaf 76) .done))) .done))]
  SL := [0, 1, 2, 3, 4, 5, 6, 7]
  SR := [0, 1, 2, 3, 4, 5, 6, 7, 8]

theorem graph_check : graph.check machine closed exempt = true := by decide +kernel

/-- `hE` for `closed` and `exempt`, given that `graph.ltg` has no infinite path. -/
theorem hE (hwf : WellFounded (fun t s => Utmost.Ltg.Step graph.ltg s t)) :
    ∀ q t, (closed.mark exempt).inN q t = true →
      Utmost.Rank.Reaches machine (Utmost.Rank.settled closed) (.running q t) :=
  graph.hE graph_check hwf

end MacroGraphTest.N34graph
