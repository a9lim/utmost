import Utmost.Macro

namespace MacroTest
open Utmost Utmost.Macro

/-- `1LB---_1RC0RB_1LD1LC_1RB0LA` (T26) -/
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

abbrev c (a : Fin 2) : Seg 2 := .cell a

def rules : List (Rule 4 2 × Cert) := [
  -- 0: … 0 0 B 1 … ⟹ … 0 0 0 B …
  (⟨⟨1, ⟨[c 0, c 0], true⟩, ⟨[c 1], true⟩⟩, some ⟨1, ⟨[c 0, c 0, c 0], true⟩, ⟨[], true⟩⟩⟩,
    .direct [.micro 1]),
  -- 1: … 0 0 B 0 1 … ⟹ … 1 0 0 0 B …  (zz)
  (⟨⟨1, ⟨[c 0, c 0], true⟩, ⟨[c 0, c 1], true⟩⟩, some ⟨1, ⟨[c 0, c 0, c 0, c 1], true⟩, ⟨[], true⟩⟩⟩,
    .direct [.micro 8]),
  -- 2: … 0 0 B 1^x … ⟹ … 0^x 0 0 B …, by crossing
  (⟨⟨1, ⟨[c 0, c 0], true⟩, ⟨[.run [1] (Exp.var 0)], true⟩⟩,
     some ⟨1, ⟨[c 0, c 0, .run [0] (Exp.var 0)], true⟩, ⟨[], true⟩⟩⟩,
    .direct [.iterR 0]),
  -- 3: the same by induction on x
  (⟨⟨1, ⟨[c 0, c 0], true⟩, ⟨[.run [1] (Exp.var 0)], true⟩⟩,
     some ⟨1, ⟨[c 0, c 0, .run [0] (Exp.var 0)], true⟩, ⟨[], true⟩⟩⟩,
    .induct 0 [] [.micro 1, .self [Exp.var 0], .reshape false 3 0 2]),
  -- 4: … 0 0 B (0 1)^x … ⟹ … (1 0)^x 0 0 B …
  (⟨⟨1, ⟨[c 0, c 0], true⟩, ⟨[.run [0, 1] (Exp.var 0)], true⟩⟩,
     some ⟨1, ⟨[c 0, c 0, .run [0, 1] (Exp.var 0)], true⟩, ⟨[], true⟩⟩⟩,
    .direct [.iterR 1]),
  -- 5: … A 1 … ⟹ halt
  (⟨⟨0, ⟨[], true⟩, ⟨[c 1], true⟩⟩, none⟩, .direct [.micro 1])
]




end MacroTest

theorem MacroTest.rules_ok : Utmost.Macro.checkRules MacroTest.machine MacroTest.rules = true := by decide +kernel
#print axioms MacroTest.rules_ok
