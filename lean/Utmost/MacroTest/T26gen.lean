import Utmost.Macro

namespace MacroTest.T26gen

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

def t26 : List (Utmost.Macro.Rule 4 2 × Utmost.Macro.Cert) := [
  -- 0: … 0 0 B 0 1 …  ⟹  … 1 0 0 0 B …
  (⟨⟨1, ⟨[.cell 0, .cell 0], true⟩, ⟨[.cell 0, .cell 1], true⟩⟩, some ⟨1, ⟨[.cell 0, .cell 0, .cell 0, .cell 1], true⟩, ⟨[], true⟩⟩⟩, .direct [.micro 8]),
  -- 1: … 0 0 B (0 1)^x 1^y 0 0 …  ⟹  … (1 0)^x 0 0 B 1^y 0 0 …
  (⟨⟨1, ⟨[.cell 0, .cell 0], true⟩, ⟨[.run [0, 1] ⟨0, [1]⟩, .run [1] ⟨0, [0, 1]⟩, .cell 0, .cell 0], true⟩⟩, some ⟨1, ⟨[.cell 0, .cell 0, .run [0, 1] ⟨0, [1]⟩], true⟩, ⟨[.run [1] ⟨0, [0, 1]⟩, .cell 0, .cell 0], true⟩⟩⟩, .direct [.iterR 0]),
  -- 2: … 1 C 1 …  ⟹  … C 1 1 …
  (⟨⟨2, ⟨[.cell 1], true⟩, ⟨[.cell 1], true⟩⟩, some ⟨2, ⟨[], true⟩, ⟨[.cell 1, .cell 1], true⟩⟩⟩, .direct [.micro 1]),
  -- 3: … 0 1^x C 1 …  ⟹  … 0 C 1 1^x …
  (⟨⟨2, ⟨[.run [1] ⟨0, [1]⟩, .cell 0], true⟩, ⟨[.cell 1], true⟩⟩, some ⟨2, ⟨[.cell 0], true⟩, ⟨[.cell 1, .run [1] ⟨0, [1]⟩], true⟩⟩⟩, .direct [.iterL 2])
]

theorem t26_check : Utmost.Macro.checkRules machine t26 = true := by decide +kernel

#print axioms t26_check

end MacroTest.T26gen
