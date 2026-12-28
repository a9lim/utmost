import Utmost.ExtentLex

/-!
# The extent family with a second stratification on one machine

`Utmost.ExtentLex` measures visits on tails by the stratum, the weight of the
word, a second stratum and `ext * B + pot`, where `Utmost.Extent` has the
first two and the last (`decidability/targets/4x2-rounds.md`). The
certificate is what `decidability/docket4x2/lexcert.py` emits, and the check
runs in the kernel. No frontier cell rests on this file.

`m0` is `---1LB_0LC1RC_1LA0RD_1LB1RD`, a hole of `(4, 2)`, its visits on the
right (`mirror`). Its tails are blocks of 1s split by single 0s. From D on
`1 X` the visit visits `X` from D, then what that left from C, then D again,
which reads a 0 and comes back at once, turning it into a 1; C on `1 X`
visits `X` from D. So each 1 at the top has the rest of the word swept, and
a sweep lengthens every block below it by one: the sub-visit from C comes
after growth that no bound covers, on a word with as many 0s, and the chain
of sub-visits comes back to the key it started from a few cells further
down. The weight is the 0s inside the support (classes: the blank word, a
word starting with 0, one starting with 1; a 0 weighs 1 on a word starting
with 1). It never rises along that cycle, and it falls where D erases a 0,
so the edge after the growth goes to a lower second stratum. Extent's own
check on the same table fails.

`lake build ExtentLexBatch` checks every side of the pass list the same
way; its modules are emitted, not committed (`ExtentLexBatch.lean`).
-/

set_option maxRecDepth 100000

namespace Decidability.ExtentLexSamples

open Utmost

/-- Standard-format TM (4, 2): `---1LB_0LC1RC_1LA0RD_1LB1RD` -/
def m0 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

def m0_base : Extent.Cert 4 2 where
  mirror := true
  K := 3
  cap := 4
  fuel := 4
  esc := []
  tcs := []
  bfuel := 18
  B := 47
  dfa := ⟨[[0, 2], [1, 2], [1, 2]]⟩
  tl := [1, 2]
  wt := [[0, 0], [0, 0], [1, 0]]
  wv := true
  scale := 17
  sim := 3
  table := .node
    (.node
       (.node
          (.node
             (.node
                (.node .leaf 6 (2, ([], 0), (.node .leaf 122 ((some (0, ([1], 0), 1)), some 0) .leaf)) .leaf)
                7 (2, ([], 1), (.node (.node .leaf 126 ((some (0, ([1], 1), 0)), some 0) .leaf) 131 ((some (0, ([1], 2), 0)), some (-1)) .leaf))
                .leaf)
             8 (2, ([], 2), (.node (.node (.node (.node .leaf 452 ((some (2, ([0, 1], 0), 1)), some 0) .leaf) 456 ((some (2, ([0, 1], 1), 0)), some 0) .leaf) 461 ((some (2, ([0, 1], 2), 0)), some (-1)) (.node .leaf 1391 ((some (0, ([1, 0, 1], 2), 0)), some 0) .leaf)) 1393 ((some (0, ([1, 0, 1], 2), 2)), some 0) (.node (.node (.node .leaf 1395 ((some (0, ([1, 0, 1], 2), 4)), some 0) .leaf) 1536 ((some (2, ([0, 1, 1], 1), 0)), some 0) .leaf) 1538 ((some (2, ([0, 1, 1], 1), 2)), some 0) (.node .leaf 1540 ((some (2, ([0, 1, 1], 1), 4)), some 0) .leaf))))
             (.node .leaf 9 (3, ([], 0), (.node .leaf 137 ((some (1, ([1], 0), 1)), some 0) .leaf)) .leaf))
          10 (3, ([], 1), (.node (.node .leaf 141 ((some (1, ([1], 1), 0)), some 0) .leaf) 146 ((some (1, ([1], 2), 0)), some (-1)) .leaf))
          (.node
             (.node .leaf 11 (3, ([], 2), (.node (.node (.node (.node .leaf 1046 ((some (1, ([1, 1, 0], 2), 0)), some (-1)) .leaf) 1048 ((some (1, ([1, 1, 0], 2), 2)), some (-1)) .leaf) 1050 ((some (1, ([1, 1, 0], 2), 4)), some (-1)) (.node .leaf 1533 ((some (2, ([0, 1, 1], 0), 2)), some 0) .leaf)) 1536 ((some (2, ([0, 1, 1], 1), 0)), some 0) (.node (.node .leaf 1541 ((some (2, ([0, 1, 1], 2), 0)), some 0) .leaf) 1543 ((some (2, ([0, 1, 1], 2), 2)), some 0) (.node .leaf 1545 ((some (2, ([0, 1, 1], 2), 4)), some 0) .leaf)))) .leaf)
             22 (3, ([0], 1), (.node .leaf 141 ((some (1, ([1], 1), 0)), some 0) .leaf))
             (.node .leaf 23 (3, ([0], 2), (.node .leaf 146 ((some (1, ([1], 2), 0)), some 0) .leaf)) .leaf)))
       30 (2, ([1], 0), (.node .leaf 452 ((some (2, ([0, 1], 0), 1)), some 0) .leaf))
       (.node
          (.node
             (.node .leaf 31 (2, ([1], 1), (.node (.node .leaf 456 ((some (2, ([0, 1], 1), 0)), some 0) .leaf) 461 ((some (2, ([0, 1], 2), 0)), some (-1)) .leaf)) .leaf)
             32 (2, ([1], 2), (.node (.node (.node .leaf 1391 ((some (0, ([1, 0, 1], 2), 0)), some 0) .leaf) 1393 ((some (0, ([1, 0, 1], 2), 2)), some 0) (.node .leaf 1395 ((some (0, ([1, 0, 1], 2), 4)), some 0) .leaf)) 1536 ((some (2, ([0, 1, 1], 1), 0)), some 0) (.node (.node .leaf 1538 ((some (2, ([0, 1, 1], 1), 2)), some 0) .leaf) 1540 ((some (2, ([0, 1, 1], 1), 4)), some 0) .leaf)))
             (.node .leaf 33 (3, ([1], 0), (.node .leaf 1533 ((some (2, ([0, 1, 1], 0), 2)), some 0) .leaf)) .leaf))
          34 (3, ([1], 1), (.node (.node (.node .leaf 1046 ((some (1, ([1, 1, 0], 2), 0)), some (-1)) .leaf) 1048 ((some (1, ([1, 1, 0], 2), 2)), some (-1)) (.node .leaf 1050 ((some (1, ([1, 1, 0], 2), 4)), some (-1)) .leaf)) 1536 ((some (2, ([0, 1, 1], 1), 0)), some 0) (.node (.node .leaf 1541 ((some (2, ([0, 1, 1], 2), 0)), some (-1)) .leaf) 1543 ((some (2, ([0, 1, 1], 2), 2)), some (-1)) (.node .leaf 1545 ((some (2, ([0, 1, 1], 2), 4)), some (-1)) .leaf))))
          (.node
             (.node .leaf 35 (3, ([1], 2), (.node (.node (.node .leaf 1046 ((some (1, ([1, 1, 0], 2), 0)), some (-1)) .leaf) 1048 ((some (1, ([1, 1, 0], 2), 2)), some (-1)) (.node .leaf 1050 ((some (1, ([1, 1, 0], 2), 4)), some (-1)) .leaf)) 1541 ((some (2, ([0, 1, 1], 2), 0)), some 0) (.node (.node .leaf 1543 ((some (2, ([0, 1, 1], 2), 2)), some 0) .leaf) 1545 ((some (2, ([0, 1, 1], 2), 4)), some 0) .leaf))) .leaf)
             58 (3, ([0, 0], 1), (.node .leaf 321 ((some (1, ([1, 0], 1), 0)), some 0) .leaf))
             (.node .leaf 59 (3, ([0, 0], 2), (.node .leaf 326 ((some (1, ([1, 0], 2), 0)), some 0) .leaf)) .leaf))))
    67 (2, ([1, 0], 1), (.node .leaf 456 ((some (2, ([0, 1], 1), 0)), some 0) .leaf))
    (.node
       (.node
          (.node
             (.node
                (.node .leaf 68 (2, ([1, 0], 2), (.node .leaf 461 ((some (2, ([0, 1], 2), 0)), some 0) .leaf)) .leaf)
                70 (3, ([1, 0], 1), (.node (.node .leaf 1536 ((some (2, ([0, 1, 1], 1), 0)), some 0) .leaf) 1541 ((some (2, ([0, 1, 1], 2), 0)), some (-1)) .leaf))
                .leaf)
             71 (3, ([1, 0], 2), (.node (.node (.node .leaf 1046 ((some (1, ([1, 1, 0], 2), 0)), some 0) .leaf) 1048 ((some (1, ([1, 1, 0], 2), 2)), some 0) (.node .leaf 1050 ((some (1, ([1, 1, 0], 2), 4)), some 0) .leaf)) 1541 ((some (2, ([0, 1, 1], 2), 0)), some 0) (.node (.node .leaf 1543 ((some (2, ([0, 1, 1], 2), 2)), some 0) .leaf) 1545 ((some (2, ([0, 1, 1], 2), 4)), some 0) .leaf)))
             (.node .leaf 93 (3, ([0, 1], 0), (.node .leaf 496 ((some (1, ([1, 1], 0), 0)), some 0) .leaf)) .leaf))
          94 (3, ([0, 1], 1), (.node .leaf 501 ((some (1, ([1, 1], 1), 0)), some 0) .leaf))
          (.node
             (.node .leaf 95 (3, ([0, 1], 2), (.node .leaf 506 ((some (1, ([1, 1], 2), 0)), some 0) .leaf)) .leaf)
             102 (2, ([1, 1], 0), (.node .leaf 1393 ((some (0, ([1, 0, 1], 2), 2)), some 0) .leaf))
             (.node .leaf 103 (2, ([1, 1], 1), (.node (.node (.node .leaf 1391 ((some (0, ([1, 0, 1], 2), 0)), some 0) .leaf) 1393 ((some (0, ([1, 0, 1], 2), 2)), some (-1)) (.node .leaf 1395 ((some (0, ([1, 0, 1], 2), 4)), some (-1)) .leaf)) 1536 ((some (2, ([0, 1, 1], 1), 0)), some 0) (.node (.node .leaf 1538 ((some (2, ([0, 1, 1], 1), 2)), some 0) .leaf) 1540 ((some (2, ([0, 1, 1], 1), 4)), some 0) .leaf))) .leaf)))
       104 (2, ([1, 1], 2), (.node (.node (.node .leaf 1391 ((some (0, ([1, 0, 1], 2), 0)), some 0) .leaf) 1393 ((some (0, ([1, 0, 1], 2), 2)), some 0) (.node .leaf 1395 ((some (0, ([1, 0, 1], 2), 4)), some 0) .leaf)) 1536 ((some (2, ([0, 1, 1], 1), 0)), some 0) (.node (.node .leaf 1538 ((some (2, ([0, 1, 1], 1), 2)), some 0) .leaf) 1540 ((some (2, ([0, 1, 1], 1), 4)), some 0) .leaf)))
       (.node
          (.node
             (.node .leaf 105 (3, ([1, 1], 0), (.node .leaf 1543 ((some (2, ([0, 1, 1], 2), 2)), some 0) .leaf)) .leaf)
             106 (3, ([1, 1], 1), (.node (.node (.node .leaf 1046 ((some (1, ([1, 1, 0], 2), 0)), some (-1)) .leaf) 1048 ((some (1, ([1, 1, 0], 2), 2)), some (-1)) (.node .leaf 1050 ((some (1, ([1, 1, 0], 2), 4)), some (-1)) .leaf)) 1541 ((some (2, ([0, 1, 1], 2), 0)), some 0) (.node (.node .leaf 1543 ((some (2, ([0, 1, 1], 2), 2)), some 0) .leaf) 1545 ((some (2, ([0, 1, 1], 2), 4)), some 0) .leaf)))
             (.node .leaf 107 (3, ([1, 1], 2), (.node (.node (.node .leaf 1046 ((some (1, ([1, 1, 0], 2), 0)), some (-1)) .leaf) 1048 ((some (1, ([1, 1, 0], 2), 2)), some (-1)) (.node .leaf 1050 ((some (1, ([1, 1, 0], 2), 4)), some (-1)) .leaf)) 1541 ((some (2, ([0, 1, 1], 2), 0)), some 0) (.node (.node .leaf 1543 ((some (2, ([0, 1, 1], 2), 2)), some 0) .leaf) 1545 ((some (2, ([0, 1, 1], 2), 4)), some 0) .leaf))) .leaf))
          212 (2, ([1, 1, 0], 2), (.node (.node (.node .leaf 1391 ((some (0, ([1, 0, 1], 2), 0)), some 0) .leaf) 1393 ((some (0, ([1, 0, 1], 2), 2)), some 0) (.node .leaf 1395 ((some (0, ([1, 0, 1], 2), 4)), some 0) .leaf)) 1536 ((some (2, ([0, 1, 1], 1), 0)), some 1) (.node (.node .leaf 1538 ((some (2, ([0, 1, 1], 1), 2)), some 1) .leaf) 1540 ((some (2, ([0, 1, 1], 1), 4)), some 1) .leaf)))
          (.node
             (.node .leaf 309 (3, ([0, 1, 1], 0), (.node .leaf 1576 ((some (1, ([1, 1, 1], 0), 0)), some 0) .leaf)) .leaf)
             310 (3, ([0, 1, 1], 1), (.node .leaf 1581 ((some (1, ([1, 1, 1], 1), 0)), some 0) .leaf))
             (.node .leaf 311 (3, ([0, 1, 1], 2), (.node .leaf 1586 ((some (1, ([1, 1, 1], 2), 0)), some 0) .leaf)) .leaf))))
  pot := .leaf
  rk := .node
    (.node
       (.node
          (.node .leaf 178 (3, ([1, 0, 0], 1), 1) .leaf)
          211 (2, ([1, 1, 0], 1), 1)
          .leaf)
       212 (2, ([1, 1, 0], 2), 1)
       (.node
          (.node .leaf 214 (3, ([1, 1, 0], 1), 1) .leaf)
          215 (3, ([1, 1, 0], 2), 1)
          .leaf))
    286 (3, ([1, 0, 1], 1), 1)
    (.node
       (.node
          (.node .leaf 287 (3, ([1, 0, 1], 2), 1) .leaf)
          319 (2, ([1, 1, 1], 1), 1)
          .leaf)
       320 (2, ([1, 1, 1], 2), 1)
       (.node
          (.node .leaf 322 (3, ([1, 1, 1], 1), 1) .leaf)
          323 (3, ([1, 1, 1], 2), 1)
          .leaf))
  glider := .leaf
  nodes := .node
    (.node
       (.node
          (.node
             (.node .leaf 0 (0, ([], 0), 15, 0) .leaf)
             1 (0, ([], 1), 14, 0)
             .leaf)
          2 (0, ([], 2), 13, 0)
          (.node .leaf 3 (1, ([], 0), 12, 0) .leaf))
       4 (1, ([], 1), 11, 0)
       (.node
          (.node .leaf 5 (1, ([], 2), 8, 0) .leaf)
          6 (2, ([], 0), 5, 0)
          (.node .leaf 7 (2, ([], 1), 3, 0) .leaf)))
    8 (2, ([], 2), 1, 0)
    (.node
       (.node
          (.node .leaf 19 (2, ([0], 1), 10, 0) .leaf)
          20 (2, ([0], 2), 7, 0)
          (.node .leaf 24 (0, ([1], 0), 4, 0) .leaf))
       25 (0, ([1], 1), 2, 0)
       (.node
          (.node .leaf 26 (0, ([1], 2), 0, 0) .leaf)
          61 (0, ([1, 0], 1), 9, 0)
          (.node .leaf 62 (0, ([1, 0], 2), 6, 0) .leaf)))

def m0_cert : ExtentLex.Cert 4 2 where
  base := m0_base
  rk2 := .node
    (.node
       (.node .leaf 215 (3, ([1, 1, 0], 2), 1) .leaf)
       319 (2, ([1, 1, 1], 1), 1)
       .leaf)
    320 (2, ([1, 1, 1], 2), 1)
    (.node
       (.node .leaf 322 (3, ([1, 1, 1], 1), 1) .leaf)
       323 (3, ([1, 1, 1], 2), 1)
       .leaf)

theorem m0_check : ExtentLex.check m0 m0_cert = true := by decide +kernel

theorem m0_decided : MachineDecidedBy m0 (ExtentLex.decide m0 m0_cert m0_check) :=
  ExtentLex.decided m0_check

end Decidability.ExtentLexSamples
