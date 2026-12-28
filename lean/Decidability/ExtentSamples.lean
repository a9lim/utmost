import Utmost.Extent

/-!
# The extent family on seven machines

`Utmost.Extent` decides a machine whose visits to one side end, by
induction on the extent of the word on a set of tails given by a finite
automaton and on the cells before the tail elsewhere, and whose walk over
blanks an abstraction of the left word takes to a halt, an escape or a
glider, possibly round cycles that lose weight past the prefix
(`decidability/targets/4x2-extent.md`). The certificates are what
`decidability/docket4x2/extcert.py` emits, and the checks run in the
kernel. No frontier cell rests on this file. All seven are core machines of
`(4, 2)` that the walk family leaves (`decidability/data/4x2-extent-pass.tsv`).

- `m0` has the two classes `$`/`+` (`DFA.two`), every class a tail, one
  stratum, its visits on the right (`mirror`).
- `m1` has `$`/`+` too, but needs strata: a sub-visit after growth no
  bound covers goes to a lower stratum.
- `m2`: its tails are `1^n`; B on `1^n` comes back in C with `1^(2n+2)`,
  C on `1^n` in C or D by the parity of n. Four classes (the blank word,
  odd and even runs of 1, the rest), the rest not a tail, and strata.
- `m3`: its tails are `1^n` again, and the visits from A, B and D on
  `1^n` halt or come back by n mod 3. Five classes.
- `m4` is mirrored, with four classes learnt from its visits and a class
  that is not a tail.
- `m5` has a ranked walk. From B over blanks the visit from C turns the run
  of 1s on top into 0s, and D turns them back and takes in what lies below:
  `B: 1^k 0 0 Y` goes to `B: 1^(k+3) Y`, round a cycle of the abstract walk
  at `K = 5`. The weight is the 0s inside the support (`wt` gives a 0 weight
  1 on a nonblank word), which falls by 2 a round.
- `m6` measures its visits by weight first (`wv`, the weight the 1s). From
  B on `1 u` the visit goes on to `u` and comes back in A with `u` grown to
  `u'`, then turns its own 1 into a 0 and visits `u'` from B: on a word
  longer than its own (`1111011` gives `00101101`), so no measure by extent
  falls, but with fewer 1s.

`lake build ExtentBatch` checks every machine of the pass list the same
way; its modules are emitted, not committed (`ExtentBatch.lean`).
-/

set_option maxRecDepth 100000

namespace Decidability.ExtentSamples

open Utmost

/-- Standard-format TM (4, 2): `---0LB_0LA1LC_1RD0LB_0RC1RD` -/
def m0 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

def m0_cert : Extent.Cert 4 2 where
  mirror := true
  K := 3
  cap := 4
  fuel := 3
  esc := [2, 3]
  tcs := []
  bfuel := 2
  B := 31
  dfa := ⟨[[0, 1], [1, 1]]⟩
  tl := [1]
  wt := []
  wv := false
  scale := 0
  table := .node
    (.node
       (.node
          (.node
             (.node .leaf 4 (2, ([], 0), .leaf) .leaf)
             5 (2, ([], 1), (.node (.node (.node (.node .leaf 11 ((some (1, ([], 0), 0)), none) .leaf) 56 ((some (1, ([0], 1), 0)), none) .leaf) 101 ((some (2, ([1], 0), 0)), none) (.node .leaf 291 ((some (1, ([0, 1], 0), 0)), none) .leaf)) 536 ((some (1, ([0, 0, 0], 1), 0)), none) (.node (.node (.node .leaf 586 ((some (2, ([1, 0, 0], 1), 0)), none) .leaf) 656 ((some (1, ([0, 1, 0], 1), 0)), none) .leaf) 941 ((some (2, ([1, 0, 1], 0), 0)), none) (.node .leaf 946 ((some (2, ([1, 0, 1], 1), 0)), none) .leaf))))
             (.node .leaf 6 (3, ([], 0), .leaf) .leaf))
          7 (3, ([], 1), (.node (.node (.node (.node .leaf 1 ((some (0, ([], 0), 0)), none) .leaf) 11 ((some (1, ([], 0), 0)), none) (.node .leaf 101 ((some (2, ([1], 0), 0)), none) .leaf)) 166 ((some (0, ([0, 0], 1), 0)), none) (.node (.node .leaf 291 ((some (1, ([0, 1], 0), 0)), none) .leaf) 526 ((some (0, ([0, 0, 0], 1), 0)), none) .leaf)) 536 ((some (1, ([0, 0, 0], 1), 0)), none) (.node (.node (.node .leaf 586 ((some (2, ([1, 0, 0], 1), 0)), none) .leaf) 656 ((some (1, ([0, 1, 0], 1), 0)), none) (.node .leaf 881 ((some (0, ([0, 0, 1], 0), 0)), none) .leaf)) 886 ((some (0, ([0, 0, 1], 1), 0)), none) (.node (.node .leaf 941 ((some (2, ([1, 0, 1], 0), 0)), none) .leaf) 946 ((some (2, ([1, 0, 1], 1), 0)), none) .leaf))))
          (.node
             (.node .leaf 13 (2, ([0], 1), (.node (.node (.node (.node .leaf 11 ((some (1, ([], 0), 0)), none) .leaf) 101 ((some (2, ([1], 0), 0)), none) .leaf) 291 ((some (1, ([0, 1], 0), 0)), none) (.node .leaf 536 ((some (1, ([0, 0, 0], 1), 0)), none) .leaf)) 586 ((some (2, ([1, 0, 0], 1), 0)), none) (.node (.node .leaf 656 ((some (1, ([0, 1, 0], 1), 0)), none) .leaf) 941 ((some (2, ([1, 0, 1], 0), 0)), none) (.node .leaf 946 ((some (2, ([1, 0, 1], 1), 0)), none) .leaf)))) .leaf)
             15 (3, ([0], 1), (.node (.node (.node (.node .leaf 1 ((some (0, ([], 0), 0)), none) .leaf) 101 ((some (2, ([1], 0), 0)), none) .leaf) 166 ((some (0, ([0, 0], 1), 0)), none) (.node .leaf 526 ((some (0, ([0, 0, 0], 1), 0)), none) .leaf)) 586 ((some (2, ([1, 0, 0], 1), 0)), none) (.node (.node (.node .leaf 881 ((some (0, ([0, 0, 1], 0), 0)), none) .leaf) 886 ((some (0, ([0, 0, 1], 1), 0)), none) .leaf) 941 ((some (2, ([1, 0, 1], 0), 0)), none) (.node .leaf 946 ((some (2, ([1, 0, 1], 1), 0)), none) .leaf))))
             .leaf))
       20 (2, ([1], 0), (.node .leaf 11 ((some (1, ([], 0), 0)), none) .leaf))
       (.node
          (.node
             (.node .leaf 21 (2, ([1], 1), (.node .leaf 56 ((some (1, ([0], 1), 0)), none) .leaf)) .leaf)
             22 (3, ([1], 0), .leaf)
             .leaf)
          23 (3, ([1], 1), (.node (.node (.node (.node .leaf 11 ((some (1, ([], 0), 0)), none) .leaf) 101 ((some (2, ([1], 0), 0)), none) .leaf) 291 ((some (1, ([0, 1], 0), 0)), none) (.node .leaf 536 ((some (1, ([0, 0, 0], 1), 0)), none) .leaf)) 586 ((some (2, ([1, 0, 0], 1), 0)), none) (.node (.node .leaf 656 ((some (1, ([0, 1, 0], 1), 0)), none) .leaf) 941 ((some (2, ([1, 0, 1], 0), 0)), none) (.node .leaf 946 ((some (2, ([1, 0, 1], 1), 0)), none) .leaf))))
          (.node
             (.node .leaf 37 (2, ([0, 0], 1), (.node (.node (.node .leaf 11 ((some (1, ([], 0), 0)), none) .leaf) 291 ((some (1, ([0, 1], 0), 0)), none) .leaf) 536 ((some (1, ([0, 0, 0], 1), 0)), none) (.node .leaf 656 ((some (1, ([0, 1, 0], 1), 0)), none) .leaf))) .leaf)
             39 (3, ([0, 0], 1), (.node (.node (.node (.node .leaf 1 ((some (0, ([], 0), 0)), none) .leaf) 101 ((some (2, ([1], 0), 0)), none) .leaf) 526 ((some (0, ([0, 0, 0], 1), 0)), none) (.node .leaf 586 ((some (2, ([1, 0, 0], 1), 0)), none) .leaf)) 881 ((some (0, ([0, 0, 1], 0), 0)), none) (.node (.node .leaf 886 ((some (0, ([0, 0, 1], 1), 0)), none) .leaf) 941 ((some (2, ([1, 0, 1], 0), 0)), none) (.node .leaf 946 ((some (2, ([1, 0, 1], 1), 0)), none) .leaf))))
             .leaf)))
    45 (2, ([1, 0], 1), (.node .leaf 176 ((some (1, ([0, 0], 1), 0)), none) .leaf))
    (.node
       (.node
          (.node
             (.node .leaf 47 (3, ([1, 0], 1), (.node (.node (.node .leaf 11 ((some (1, ([], 0), 0)), none) .leaf) 291 ((some (1, ([0, 1], 0), 0)), none) .leaf) 536 ((some (1, ([0, 0, 0], 1), 0)), none) (.node .leaf 656 ((some (1, ([0, 1, 0], 1), 0)), none) .leaf))) .leaf)
             60 (2, ([0, 1], 0), .leaf)
             (.node .leaf 61 (2, ([0, 1], 1), (.node (.node (.node .leaf 101 ((some (2, ([1], 0), 0)), none) .leaf) 291 ((some (1, ([0, 1], 0), 0)), none) (.node .leaf 586 ((some (2, ([1, 0, 0], 1), 0)), none) .leaf)) 656 ((some (1, ([0, 1, 0], 1), 0)), none) (.node (.node .leaf 941 ((some (2, ([1, 0, 1], 0), 0)), none) .leaf) 946 ((some (2, ([1, 0, 1], 1), 0)), none) .leaf))) .leaf))
          62 (3, ([0, 1], 0), (.node .leaf 1 ((some (0, ([], 0), 0)), none) .leaf))
          (.node
             (.node .leaf 63 (3, ([0, 1], 1), (.node .leaf 166 ((some (0, ([0, 0], 1), 0)), none) .leaf)) .leaf)
             68 (2, ([1, 1], 0), (.node .leaf 291 ((some (1, ([0, 1], 0), 0)), none) .leaf))
             .leaf))
       69 (2, ([1, 1], 1), (.node .leaf 296 ((some (1, ([0, 1], 1), 0)), none) .leaf))
       (.node
          (.node
             (.node .leaf 70 (3, ([1, 1], 0), .leaf) .leaf)
             71 (3, ([1, 1], 1), (.node (.node (.node .leaf 101 ((some (2, ([1], 0), 0)), none) .leaf) 291 ((some (1, ([0, 1], 0), 0)), none) (.node .leaf 586 ((some (2, ([1, 0, 0], 1), 0)), none) .leaf)) 656 ((some (1, ([0, 1, 0], 1), 0)), none) (.node (.node .leaf 941 ((some (2, ([1, 0, 1], 0), 0)), none) .leaf) 946 ((some (2, ([1, 0, 1], 1), 0)), none) .leaf)))
             .leaf)
          119 (3, ([1, 0, 0], 1), (.node (.node (.node .leaf 11 ((some (1, ([], 0), 0)), none) .leaf) 291 ((some (1, ([0, 1], 0), 0)), none) .leaf) 536 ((some (1, ([0, 0, 0], 1), 0)), none) (.node .leaf 656 ((some (1, ([0, 1, 0], 1), 0)), none) .leaf)))
          (.node
             (.node .leaf 190 (3, ([1, 0, 1], 0), (.node .leaf 11 ((some (1, ([], 0), 0)), none) .leaf)) .leaf)
             191 (3, ([1, 0, 1], 1), (.node .leaf 536 ((some (1, ([0, 0, 0], 1), 0)), none) .leaf))
             .leaf)))
  pot := .leaf
  rk := .leaf
  glider := .node
    (.node
       (.node .leaf 4 (2, ([], 0)) .leaf)
       20 (2, ([1], 0))
       .leaf)
    117 (2, ([1, 0, 0], 1))
    (.node
       (.node .leaf 188 (2, ([1, 0, 1], 0)) .leaf)
       189 (2, ([1, 0, 1], 1))
       .leaf)
  nodes := .node
    (.node
       (.node
          (.node .leaf 0 (0, ([], 0), 1, 0) .leaf)
          1 (0, ([], 1), 1, 0)
          (.node .leaf 2 (1, ([], 0), 2, 0) .leaf))
       3 (1, ([], 1), 2, 0)
       (.node
          (.node .leaf 5 (2, ([], 1), 3, 0) .leaf)
          9 (0, ([0], 1), 1, 0)
          .leaf))
    58 (1, ([0, 1], 0), 2, 0)
    (.node
       (.node
          (.node .leaf 105 (0, ([0, 0, 0], 1), 1, 0) .leaf)
          107 (1, ([0, 0, 0], 1), 2, 0)
          .leaf)
       131 (1, ([0, 1, 0], 1), 2, 0)
       (.node
          (.node .leaf 176 (0, ([0, 0, 1], 0), 1, 0) .leaf)
          177 (0, ([0, 0, 1], 1), 1, 0)
          .leaf))

theorem m0_check : Extent.check m0 m0_cert = true := by decide +kernel

theorem m0_decided : MachineDecidedBy m0 (Extent.decide m0 m0_cert m0_check) :=
  Extent.decided m0_check

/-- Standard-format TM (4, 2): `0LB---_1RB0RC_1LA0RD_1RA0LD` -/
def m1 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | _, _ => .halt

def m1_cert : Extent.Cert 4 2 where
  mirror := false
  K := 3
  cap := 4
  fuel := 7
  esc := []
  tcs := []
  bfuel := 4
  B := 46
  dfa := ⟨[[0, 1], [1, 1]]⟩
  tl := [1]
  wt := []
  wv := false
  scale := 0
  table := .node
    (.node
       (.node
          (.node
             (.node
                (.node .leaf 0 (0, ([], 0), (.node .leaf 333 ((some (1, ([1, 1], 0), 2)), none) .leaf)) .leaf)
                1 (0, ([], 1), (.node (.node (.node .leaf 0 (none, none) .leaf) 336 ((some (1, ([1, 1], 1), 0)), none) (.node .leaf 916 ((some (3, ([0, 0, 1], 1), 0)), none) .leaf)) 918 ((some (3, ([0, 0, 1], 1), 2)), none) (.node (.node .leaf 1023 ((some (2, ([0, 1, 1], 0), 2)), none) .leaf) 1026 ((some (2, ([0, 1, 1], 1), 0)), none) (.node .leaf 1028 ((some (2, ([0, 1, 1], 1), 2)), none) .leaf))))
                .leaf)
             2 (1, ([], 0), (.node .leaf 92 ((some (1, ([1], 0), 1)), none) .leaf))
             (.node .leaf 3 (1, ([], 1), (.node (.node .leaf 21 ((some (2, ([], 0), 0)), none) .leaf) 66 ((some (2, ([0], 1), 0)), none) (.node .leaf 96 ((some (1, ([1], 1), 0)), none) .leaf))) .leaf))
          6 (3, ([], 0), (.node .leaf 82 ((some (0, ([1], 0), 1)), none) .leaf))
          (.node
             (.node .leaf 7 (3, ([], 1), (.node (.node (.node (.node .leaf 86 ((some (0, ([1], 1), 0)), none) .leaf) 566 ((some (0, ([1, 0, 0], 1), 0)), none) .leaf) 568 ((some (0, ([1, 0, 0], 1), 2)), none) (.node (.node .leaf 570 ((some (0, ([1, 0, 0], 1), 4)), none) .leaf) 916 ((some (3, ([0, 0, 1], 1), 0)), none) .leaf)) 918 ((some (3, ([0, 0, 1], 1), 2)), none) (.node (.node (.node .leaf 920 ((some (3, ([0, 0, 1], 1), 4)), none) .leaf) 1024 ((some (2, ([0, 1, 1], 0), 3)), none) .leaf) 1026 ((some (2, ([0, 1, 1], 1), 0)), none) (.node (.node .leaf 1028 ((some (2, ([0, 1, 1], 1), 2)), none) .leaf) 1030 ((some (2, ([0, 1, 1], 1), 4)), none) .leaf)))) .leaf)
             9 (0, ([0], 1), (.node (.node (.node .leaf 336 ((some (1, ([1, 1], 1), 0)), none) .leaf) 916 ((some (3, ([0, 0, 1], 1), 0)), none) (.node .leaf 918 ((some (3, ([0, 0, 1], 1), 2)), none) .leaf)) 1023 ((some (2, ([0, 1, 1], 0), 2)), none) (.node (.node .leaf 1026 ((some (2, ([0, 1, 1], 1), 0)), none) .leaf) 1028 ((some (2, ([0, 1, 1], 1), 2)), none) .leaf)))
             (.node .leaf 11 (1, ([0], 1), (.node .leaf 96 ((some (1, ([1], 1), 0)), none) .leaf)) .leaf)))
       15 (3, ([0], 1), (.node .leaf 86 ((some (0, ([1], 1), 0)), none) .leaf))
       (.node
          (.node
             (.node
                (.node .leaf 18 (1, ([1], 0), (.node .leaf 21 ((some (2, ([], 0), 0)), none) .leaf)) .leaf)
                19 (1, ([1], 1), (.node .leaf 66 ((some (2, ([0], 1), 0)), none) .leaf))
                .leaf)
             22 (3, ([1], 0), (.node .leaf 1023 ((some (2, ([0, 1, 1], 0), 2)), none) .leaf))
             (.node .leaf 23 (3, ([1], 1), (.node (.node (.node (.node .leaf 566 ((some (0, ([1, 0, 0], 1), 0)), none) .leaf) 568 ((some (0, ([1, 0, 0], 1), 2)), none) .leaf) 570 ((some (0, ([1, 0, 0], 1), 4)), none) (.node .leaf 916 ((some (3, ([0, 0, 1], 1), 0)), none) .leaf)) 918 ((some (3, ([0, 0, 1], 1), 2)), none) (.node (.node (.node .leaf 920 ((some (3, ([0, 0, 1], 1), 4)), none) .leaf) 1026 ((some (2, ([0, 1, 1], 1), 0)), none) .leaf) 1028 ((some (2, ([0, 1, 1], 1), 2)), none) (.node .leaf 1030 ((some (2, ([0, 1, 1], 1), 4)), none) .leaf)))) .leaf))
          33 (0, ([0, 0], 1), (.node .leaf 336 ((some (1, ([1, 1], 1), 0)), none) .leaf))
          (.node
             (.node .leaf 35 (1, ([0, 0], 1), (.node .leaf 216 ((some (1, ([1, 0], 1), 0)), none) .leaf)) .leaf)
             39 (3, ([0, 0], 1), (.node .leaf 206 ((some (0, ([1, 0], 1), 0)), none) .leaf))
             (.node .leaf 43 (1, ([1, 0], 1), (.node .leaf 186 ((some (2, ([0, 0], 1), 0)), none) .leaf)) .leaf))))
    47 (3, ([1, 0], 1), (.node (.node (.node .leaf 916 ((some (3, ([0, 0, 1], 1), 0)), none) .leaf) 918 ((some (3, ([0, 0, 1], 1), 2)), none) .leaf) 1026 ((some (2, ([0, 1, 1], 1), 0)), none) (.node .leaf 1028 ((some (2, ([0, 1, 1], 1), 2)), none) .leaf)))
    (.node
       (.node
          (.node
             (.node
                (.node .leaf 56 (0, ([0, 1], 0), (.node .leaf 1022 ((some (2, ([0, 1, 1], 0), 1)), none) .leaf)) .leaf)
                57 (0, ([0, 1], 1), (.node (.node (.node .leaf 916 ((some (3, ([0, 0, 1], 1), 0)), none) .leaf) 918 ((some (3, ([0, 0, 1], 1), 2)), none) .leaf) 1026 ((some (2, ([0, 1, 1], 1), 0)), none) (.node .leaf 1028 ((some (2, ([0, 1, 1], 1), 2)), none) .leaf)))
                .leaf)
             58 (1, ([0, 1], 0), (.node .leaf 331 ((some (1, ([1, 1], 0), 0)), none) .leaf))
             (.node .leaf 59 (1, ([0, 1], 1), (.node .leaf 336 ((some (1, ([1, 1], 1), 0)), none) .leaf)) .leaf))
          62 (3, ([0, 1], 0), (.node .leaf 321 ((some (0, ([1, 1], 0), 0)), none) .leaf))
          (.node
             (.node .leaf 63 (3, ([0, 1], 1), (.node .leaf 326 ((some (0, ([1, 1], 1), 0)), none) .leaf)) .leaf)
             66 (1, ([1, 1], 0), (.node .leaf 301 ((some (2, ([0, 1], 0), 0)), none) .leaf))
             (.node .leaf 67 (1, ([1, 1], 1), (.node .leaf 306 ((some (2, ([0, 1], 1), 0)), none) .leaf)) .leaf)))
       70 (3, ([1, 1], 0), (.node .leaf 1029 ((some (2, ([0, 1, 1], 1), 3)), none) .leaf))
       (.node
          (.node
             (.node
                (.node .leaf 71 (3, ([1, 1], 1), (.node (.node (.node (.node .leaf 566 ((some (0, ([1, 0, 0], 1), 0)), none) .leaf) 568 ((some (0, ([1, 0, 0], 1), 2)), none) .leaf) 570 ((some (0, ([1, 0, 0], 1), 4)), none) (.node .leaf 916 ((some (3, ([0, 0, 1], 1), 0)), none) .leaf)) 918 ((some (3, ([0, 0, 1], 1), 2)), none) (.node (.node (.node .leaf 920 ((some (3, ([0, 0, 1], 1), 4)), none) .leaf) 1026 ((some (2, ([0, 1, 1], 1), 0)), none) .leaf) 1028 ((some (2, ([0, 1, 1], 1), 2)), none) (.node .leaf 1030 ((some (2, ([0, 1, 1], 1), 4)), none) .leaf)))) .leaf)
                105 (0, ([0, 0, 0], 1), (.node .leaf 696 ((some (1, ([1, 1, 0], 1), 0)), none) .leaf))
                .leaf)
             115 (1, ([1, 0, 0], 1), (.node .leaf 546 ((some (2, ([0, 0, 0], 1), 0)), none) .leaf))
             (.node .leaf 177 (0, ([0, 0, 1], 1), (.node .leaf 1056 ((some (1, ([1, 1, 1], 1), 0)), none) .leaf)) .leaf))
          183 (3, ([0, 0, 1], 1), (.node .leaf 926 ((some (0, ([1, 0, 1], 1), 0)), none) .leaf))
          (.node
             (.node .leaf 187 (1, ([1, 0, 1], 1), (.node .leaf 906 ((some (2, ([0, 0, 1], 1), 0)), none) .leaf)) .leaf)
             200 (0, ([0, 1, 1], 0), (.node .leaf 917 ((some (3, ([0, 0, 1], 1), 1)), none) .leaf))
             (.node .leaf 201 (0, ([0, 1, 1], 1), (.node (.node (.node .leaf 916 ((some (3, ([0, 0, 1], 1), 0)), none) .leaf) 918 ((some (3, ([0, 0, 1], 1), 2)), none) .leaf) 1026 ((some (2, ([0, 1, 1], 1), 0)), none) (.node .leaf 1028 ((some (2, ([0, 1, 1], 1), 2)), none) .leaf))) .leaf))))
  pot := .node
    (.node
       (.node .leaf 22 (3, ([1], 0), 1) .leaf)
       70 (3, ([1, 1], 0), 93)
       .leaf)
    191 (3, ([1, 0, 1], 1), 47)
    (.node .leaf 201 (0, ([0, 1, 1], 1), 47) .leaf)
  rk := .node
    (.node .leaf 143 (3, ([1, 1, 0], 1), 1) .leaf)
    214 (3, ([1, 1, 1], 0), 1)
    (.node .leaf 215 (3, ([1, 1, 1], 1), 1) .leaf)
  glider := .node
    (.node
       (.node
          (.node
             (.node .leaf 0 (0, ([], 0)) .leaf)
             1 (0, ([], 1))
             .leaf)
          2 (1, ([], 0))
          (.node .leaf 3 (1, ([], 1)) .leaf))
       4 (2, ([], 0))
       (.node
          (.node
             (.node .leaf 6 (3, ([], 0)) .leaf)
             7 (3, ([], 1))
             .leaf)
          16 (0, ([1], 0))
          (.node .leaf 17 (0, ([1], 1)) .leaf)))
    18 (1, ([1], 0))
    (.node
       (.node
          (.node
             (.node .leaf 19 (1, ([1], 1)) .leaf)
             66 (1, ([1, 1], 0))
             .leaf)
          67 (1, ([1, 1], 1))
          (.node .leaf 113 (0, ([1, 0, 0], 1)) .leaf))
       183 (3, ([0, 0, 1], 1))
       (.node
          (.node
             (.node .leaf 204 (2, ([0, 1, 1], 0)) .leaf)
             205 (2, ([0, 1, 1], 1))
             .leaf)
          210 (1, ([1, 1, 1], 0))
          (.node .leaf 211 (1, ([1, 1, 1], 1)) .leaf)))
  nodes := .node .leaf 5 (2, ([], 1), 1, 0) .leaf

theorem m1_check : Extent.check m1 m1_cert = true := by decide +kernel

theorem m1_decided : MachineDecidedBy m1 (Extent.decide m1 m1_cert m1_check) :=
  Extent.decided m1_check

/-- Standard-format TM (4, 2): `---0LB_0LC1LB_1RD0LC_1RC1RA` -/
def m2 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | _, _ => .halt

def m2_cert : Extent.Cert 4 2 where
  mirror := false
  K := 3
  cap := 4
  fuel := 3
  esc := []
  tcs := []
  bfuel := 4
  B := 11
  dfa := ⟨[[0, 1], [3, 2], [3, 1], [3, 3]]⟩
  tl := [1, 2]
  wt := []
  wv := false
  scale := 0
  table := .node
    (.node
       (.node
          (.node
             (.node .leaf 4 (1, ([], 0), (.node .leaf 683 ((some (2, ([1, 1], 0), 2)), none) .leaf)) .leaf)
             5 (1, ([], 1), (.node (.node .leaf 2129 ((some (2, ([1, 1, 1], 1), 3)), none) .leaf) 2130 ((some (2, ([1, 1, 1], 1), 4)), none) .leaf))
             (.node .leaf 6 (1, ([], 2), (.node .leaf 2130 ((some (2, ([1, 1, 1], 1), 4)), none) .leaf)) .leaf))
          7 (1, ([], 3), (.node (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 686 ((some (2, ([1, 1], 1), 0)), none) (.node .leaf 691 ((some (2, ([1, 1], 2), 0)), none) .leaf)) 696 ((some (2, ([1, 1], 3), 0)), none) (.node (.node .leaf 2086 ((some (0, ([1, 1, 1], 1), 0)), none) .leaf) 2087 ((some (0, ([1, 1, 1], 1), 1)), none) .leaf)) 2088 ((some (0, ([1, 1, 1], 1), 2)), none) (.node (.node (.node .leaf 2089 ((some (0, ([1, 1, 1], 1), 3)), none) .leaf) 2090 ((some (0, ([1, 1, 1], 1), 4)), none) (.node .leaf 2091 ((some (0, ([1, 1, 1], 2), 0)), none) .leaf)) 2096 ((some (0, ([1, 1, 1], 3), 0)), none) (.node (.node .leaf 2126 ((some (2, ([1, 1, 1], 1), 0)), none) .leaf) 2127 ((some (2, ([1, 1, 1], 1), 1)), none) .leaf))) 2128 ((some (2, ([1, 1, 1], 1), 2)), none) (.node (.node (.node (.node .leaf 2129 ((some (2, ([1, 1, 1], 1), 3)), none) .leaf) 2130 ((some (2, ([1, 1, 1], 1), 4)), none) (.node .leaf 2131 ((some (2, ([1, 1, 1], 2), 0)), none) .leaf)) 2136 ((some (2, ([1, 1, 1], 3), 0)), none) (.node (.node .leaf 2142 ((some (3, ([1, 1, 1], 0), 1)), none) .leaf) 2146 ((some (3, ([1, 1, 1], 1), 0)), none) .leaf)) 2151 ((some (3, ([1, 1, 1], 2), 0)), none) (.node (.node (.node .leaf 2152 ((some (3, ([1, 1, 1], 2), 1)), none) .leaf) 2153 ((some (3, ([1, 1, 1], 2), 2)), none) .leaf) 2154 ((some (3, ([1, 1, 1], 2), 3)), none) (.node (.node .leaf 2155 ((some (3, ([1, 1, 1], 2), 4)), none) .leaf) 2156 ((some (3, ([1, 1, 1], 3), 0)), none) .leaf)))))
          (.node
             (.node .leaf 8 (2, ([], 0), (.node .leaf 222 ((some (3, ([1], 0), 1)), none) .leaf)) .leaf)
             9 (2, ([], 1), (.node (.node .leaf 682 ((some (2, ([1, 1], 0), 1)), none) .leaf) 2127 ((some (2, ([1, 1, 1], 1), 1)), none) .leaf))
             (.node .leaf 10 (2, ([], 2), (.node (.node .leaf 2142 ((some (3, ([1, 1, 1], 0), 1)), none) .leaf) 2152 ((some (3, ([1, 1, 1], 2), 1)), none) .leaf)) .leaf)))
       11 (2, ([], 3), (.node (.node (.node (.node .leaf 226 ((some (3, ([1], 1), 0)), none) .leaf) 231 ((some (3, ([1], 2), 0)), none) (.node .leaf 236 ((some (3, ([1], 3), 0)), none) .leaf)) 686 ((some (2, ([1, 1], 1), 0)), none) (.node (.node .leaf 691 ((some (2, ([1, 1], 2), 0)), none) .leaf) 696 ((some (2, ([1, 1], 3), 0)), none) .leaf)) 2126 ((some (2, ([1, 1, 1], 1), 0)), none) (.node (.node (.node .leaf 2131 ((some (2, ([1, 1, 1], 2), 0)), none) .leaf) 2136 ((some (2, ([1, 1, 1], 3), 0)), none) .leaf) 2146 ((some (3, ([1, 1, 1], 1), 0)), none) (.node (.node .leaf 2151 ((some (3, ([1, 1, 1], 2), 0)), none) .leaf) 2156 ((some (3, ([1, 1, 1], 3), 0)), none) .leaf))))
       (.node
          (.node
             (.node .leaf 36 (1, ([1], 0), (.node .leaf 2129 ((some (2, ([1, 1, 1], 1), 3)), none) .leaf)) .leaf)
             37 (1, ([1], 1), (.node .leaf 2130 ((some (2, ([1, 1, 1], 1), 4)), none) .leaf))
             (.node .leaf 38 (1, ([1], 2), (.node .leaf 2130 ((some (2, ([1, 1, 1], 1), 4)), none) .leaf)) .leaf))
          39 (1, ([1], 3), (.node (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 2086 ((some (0, ([1, 1, 1], 1), 0)), none) .leaf) 2087 ((some (0, ([1, 1, 1], 1), 1)), none) (.node (.node .leaf 2088 ((some (0, ([1, 1, 1], 1), 2)), none) .leaf) 2089 ((some (0, ([1, 1, 1], 1), 3)), none) .leaf)) 2090 ((some (0, ([1, 1, 1], 1), 4)), none) (.node (.node (.node .leaf 2091 ((some (0, ([1, 1, 1], 2), 0)), none) .leaf) 2096 ((some (0, ([1, 1, 1], 3), 0)), none) .leaf) 2126 ((some (2, ([1, 1, 1], 1), 0)), none) (.node (.node .leaf 2127 ((some (2, ([1, 1, 1], 1), 1)), none) .leaf) 2128 ((some (2, ([1, 1, 1], 1), 2)), none) .leaf))) 2129 ((some (2, ([1, 1, 1], 1), 3)), none) (.node (.node (.node (.node .leaf 2130 ((some (2, ([1, 1, 1], 1), 4)), none) .leaf) 2131 ((some (2, ([1, 1, 1], 2), 0)), none) .leaf) 2136 ((some (2, ([1, 1, 1], 3), 0)), none) (.node (.node .leaf 2146 ((some (3, ([1, 1, 1], 1), 0)), none) .leaf) 2151 ((some (3, ([1, 1, 1], 2), 0)), none) .leaf)) 2152 ((some (3, ([1, 1, 1], 2), 1)), none) (.node (.node (.node .leaf 2153 ((some (3, ([1, 1, 1], 2), 2)), none) .leaf) 2154 ((some (3, ([1, 1, 1], 2), 3)), none) .leaf) 2155 ((some (3, ([1, 1, 1], 2), 4)), none) (.node .leaf 2156 ((some (3, ([1, 1, 1], 3), 0)), none) .leaf)))))
          (.node
             (.node .leaf 40 (2, ([1], 0), (.node .leaf 682 ((some (2, ([1, 1], 0), 1)), none) .leaf)) .leaf)
             41 (2, ([1], 1), (.node (.node .leaf 2142 ((some (3, ([1, 1, 1], 0), 1)), none) .leaf) 2152 ((some (3, ([1, 1, 1], 2), 1)), none) .leaf))
             (.node .leaf 42 (2, ([1], 2), (.node .leaf 2127 ((some (2, ([1, 1, 1], 1), 1)), none) .leaf)) .leaf))))
    43 (2, ([1], 3), (.node (.node (.node (.node .leaf 686 ((some (2, ([1, 1], 1), 0)), none) .leaf) 691 ((some (2, ([1, 1], 2), 0)), none) .leaf) 696 ((some (2, ([1, 1], 3), 0)), none) (.node .leaf 2126 ((some (2, ([1, 1, 1], 1), 0)), none) .leaf)) 2131 ((some (2, ([1, 1, 1], 2), 0)), none) (.node (.node (.node .leaf 2136 ((some (2, ([1, 1, 1], 3), 0)), none) .leaf) 2146 ((some (3, ([1, 1, 1], 1), 0)), none) .leaf) 2151 ((some (3, ([1, 1, 1], 2), 0)), none) (.node .leaf 2156 ((some (3, ([1, 1, 1], 3), 0)), none) .leaf))))
    (.node
       (.node
          (.node
             (.node .leaf 132 (1, ([1, 1], 0), (.node .leaf 2130 ((some (2, ([1, 1, 1], 1), 4)), none) .leaf)) .leaf)
             133 (1, ([1, 1], 1), (.node .leaf 2130 ((some (2, ([1, 1, 1], 1), 4)), none) .leaf))
             (.node .leaf 134 (1, ([1, 1], 2), (.node .leaf 2130 ((some (2, ([1, 1, 1], 1), 4)), none) .leaf)) .leaf))
          135 (1, ([1, 1], 3), (.node (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 2086 ((some (0, ([1, 1, 1], 1), 0)), none) .leaf) 2087 ((some (0, ([1, 1, 1], 1), 1)), none) (.node (.node .leaf 2088 ((some (0, ([1, 1, 1], 1), 2)), none) .leaf) 2089 ((some (0, ([1, 1, 1], 1), 3)), none) .leaf)) 2090 ((some (0, ([1, 1, 1], 1), 4)), none) (.node (.node (.node .leaf 2091 ((some (0, ([1, 1, 1], 2), 0)), none) .leaf) 2096 ((some (0, ([1, 1, 1], 3), 0)), none) .leaf) 2126 ((some (2, ([1, 1, 1], 1), 0)), none) (.node (.node .leaf 2127 ((some (2, ([1, 1, 1], 1), 1)), none) .leaf) 2128 ((some (2, ([1, 1, 1], 1), 2)), none) .leaf))) 2129 ((some (2, ([1, 1, 1], 1), 3)), none) (.node (.node (.node (.node .leaf 2130 ((some (2, ([1, 1, 1], 1), 4)), none) .leaf) 2131 ((some (2, ([1, 1, 1], 2), 0)), none) .leaf) 2136 ((some (2, ([1, 1, 1], 3), 0)), none) (.node (.node .leaf 2146 ((some (3, ([1, 1, 1], 1), 0)), none) .leaf) 2151 ((some (3, ([1, 1, 1], 2), 0)), none) .leaf)) 2152 ((some (3, ([1, 1, 1], 2), 1)), none) (.node (.node (.node .leaf 2153 ((some (3, ([1, 1, 1], 2), 2)), none) .leaf) 2154 ((some (3, ([1, 1, 1], 2), 3)), none) .leaf) 2155 ((some (3, ([1, 1, 1], 2), 4)), none) (.node .leaf 2156 ((some (3, ([1, 1, 1], 3), 0)), none) .leaf)))))
          (.node
             (.node .leaf 136 (2, ([1, 1], 0), (.node .leaf 2142 ((some (3, ([1, 1, 1], 0), 1)), none) .leaf)) .leaf)
             137 (2, ([1, 1], 1), (.node .leaf 2127 ((some (2, ([1, 1, 1], 1), 1)), none) .leaf))
             (.node .leaf 138 (2, ([1, 1], 2), (.node .leaf 2152 ((some (3, ([1, 1, 1], 2), 1)), none) .leaf)) .leaf)))
       139 (2, ([1, 1], 3), (.node (.node (.node .leaf 2126 ((some (2, ([1, 1, 1], 1), 0)), none) .leaf) 2131 ((some (2, ([1, 1, 1], 2), 0)), none) (.node .leaf 2136 ((some (2, ([1, 1, 1], 3), 0)), none) .leaf)) 2146 ((some (3, ([1, 1, 1], 1), 0)), none) (.node (.node .leaf 2151 ((some (3, ([1, 1, 1], 2), 0)), none) .leaf) 2156 ((some (3, ([1, 1, 1], 3), 0)), none) .leaf)))
       (.node
          (.node
             (.node .leaf 421 (1, ([1, 1, 1], 1), (.node .leaf 2130 ((some (2, ([1, 1, 1], 1), 4)), none) .leaf)) .leaf)
             422 (1, ([1, 1, 1], 2), (.node .leaf 2130 ((some (2, ([1, 1, 1], 1), 4)), none) .leaf))
             (.node .leaf 423 (1, ([1, 1, 1], 3), (.node (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 2086 ((some (0, ([1, 1, 1], 1), 0)), none) .leaf) 2087 ((some (0, ([1, 1, 1], 1), 1)), none) (.node (.node .leaf 2088 ((some (0, ([1, 1, 1], 1), 2)), none) .leaf) 2089 ((some (0, ([1, 1, 1], 1), 3)), none) .leaf)) 2090 ((some (0, ([1, 1, 1], 1), 4)), none) (.node (.node (.node .leaf 2091 ((some (0, ([1, 1, 1], 2), 0)), none) .leaf) 2096 ((some (0, ([1, 1, 1], 3), 0)), none) .leaf) 2126 ((some (2, ([1, 1, 1], 1), 0)), none) (.node (.node .leaf 2127 ((some (2, ([1, 1, 1], 1), 1)), none) .leaf) 2128 ((some (2, ([1, 1, 1], 1), 2)), none) .leaf))) 2129 ((some (2, ([1, 1, 1], 1), 3)), none) (.node (.node (.node (.node .leaf 2130 ((some (2, ([1, 1, 1], 1), 4)), none) .leaf) 2131 ((some (2, ([1, 1, 1], 2), 0)), none) .leaf) 2136 ((some (2, ([1, 1, 1], 3), 0)), none) (.node (.node .leaf 2146 ((some (3, ([1, 1, 1], 1), 0)), none) .leaf) 2151 ((some (3, ([1, 1, 1], 2), 0)), none) .leaf)) 2152 ((some (3, ([1, 1, 1], 2), 1)), none) (.node (.node (.node .leaf 2153 ((some (3, ([1, 1, 1], 2), 2)), none) .leaf) 2154 ((some (3, ([1, 1, 1], 2), 3)), none) .leaf) 2155 ((some (3, ([1, 1, 1], 2), 4)), none) (.node .leaf 2156 ((some (3, ([1, 1, 1], 3), 0)), none) .leaf))))) .leaf))
          425 (2, ([1, 1, 1], 1), (.node .leaf 2152 ((some (3, ([1, 1, 1], 2), 1)), none) .leaf))
          (.node
             (.node .leaf 426 (2, ([1, 1, 1], 2), (.node .leaf 2127 ((some (2, ([1, 1, 1], 1), 1)), none) .leaf)) .leaf)
             427 (2, ([1, 1, 1], 3), (.node (.node (.node .leaf 2126 ((some (2, ([1, 1, 1], 1), 0)), none) .leaf) 2131 ((some (2, ([1, 1, 1], 2), 0)), none) (.node .leaf 2136 ((some (2, ([1, 1, 1], 3), 0)), none) .leaf)) 2146 ((some (3, ([1, 1, 1], 1), 0)), none) (.node (.node .leaf 2151 ((some (3, ([1, 1, 1], 2), 0)), none) .leaf) 2156 ((some (3, ([1, 1, 1], 3), 0)), none) .leaf)))
             .leaf)))
  pot := .node
    (.node .leaf 36 (1, ([1], 0), 12) .leaf)
    132 (1, ([1, 1], 0), 23)
    .leaf
  rk := .node
    (.node .leaf 420 (1, ([1, 1, 1], 0), 1) .leaf)
    421 (1, ([1, 1, 1], 1), 1)
    (.node .leaf 422 (1, ([1, 1, 1], 2), 1) .leaf)
  glider := .node
    (.node
       (.node
          (.node
             (.node
                (.node .leaf 8 (2, ([], 0)) .leaf)
                9 (2, ([], 1))
                .leaf)
             10 (2, ([], 2))
             (.node .leaf 11 (2, ([], 3)) .leaf))
          12 (3, ([], 0))
          (.node
             (.node .leaf 13 (3, ([], 1)) .leaf)
             14 (3, ([], 2))
             (.node .leaf 15 (3, ([], 3)) .leaf)))
       40 (2, ([1], 0))
       (.node
          (.node
             (.node .leaf 41 (2, ([1], 1)) .leaf)
             42 (2, ([1], 2))
             (.node .leaf 43 (2, ([1], 3)) .leaf))
          44 (3, ([1], 0))
          (.node
             (.node .leaf 45 (3, ([1], 1)) .leaf)
             46 (3, ([1], 2))
             (.node .leaf 47 (3, ([1], 3)) .leaf))))
    136 (2, ([1, 1], 0))
    (.node
       (.node
          (.node
             (.node .leaf 137 (2, ([1, 1], 1)) .leaf)
             138 (2, ([1, 1], 2))
             (.node .leaf 139 (2, ([1, 1], 3)) .leaf))
          140 (3, ([1, 1], 0))
          (.node
             (.node .leaf 141 (3, ([1, 1], 1)) .leaf)
             142 (3, ([1, 1], 2))
             (.node .leaf 143 (3, ([1, 1], 3)) .leaf)))
       424 (2, ([1, 1, 1], 0))
       (.node
          (.node
             (.node .leaf 425 (2, ([1, 1, 1], 1)) .leaf)
             426 (2, ([1, 1, 1], 2))
             (.node .leaf 427 (2, ([1, 1, 1], 3)) .leaf))
          428 (3, ([1, 1, 1], 0))
          (.node
             (.node .leaf 429 (3, ([1, 1, 1], 1)) .leaf)
             430 (3, ([1, 1, 1], 2))
             (.node .leaf 431 (3, ([1, 1, 1], 3)) .leaf))))
  nodes := .node
    (.node
       (.node .leaf 0 (0, ([], 0), 1, 0) .leaf)
       1 (0, ([], 1), 1, 0)
       .leaf)
    2 (0, ([], 2), 1, 0)
    (.node .leaf 3 (0, ([], 3), 1, 0) .leaf)

theorem m2_check : Extent.check m2 m2_cert = true := by decide +kernel

theorem m2_decided : MachineDecidedBy m2 (Extent.decide m2 m2_cert m2_check) :=
  Extent.decided m2_check

/-- Standard-format TM (4, 2): `---0LB_1RC0LD_1RC0LA_0RC1LA` -/
def m3 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

def m3_cert : Extent.Cert 4 2 where
  mirror := false
  K := 3
  cap := 4
  fuel := 3
  esc := []
  tcs := []
  bfuel := 2
  B := 19
  dfa := ⟨[[0, 1], [4, 2], [4, 3], [4, 1], [4, 4]]⟩
  tl := [1, 2, 3]
  wt := []
  wv := false
  scale := 0
  table := .node
    (.node
       (.node
          (.node
             (.node
                (.node .leaf 0 (0, ([], 0), (.node .leaf 0 (none, none) .leaf)) .leaf)
                1 (0, ([], 1), (.node (.node .leaf 852 ((some (2, ([1, 1], 0), 1)), none) .leaf) 2662 ((some (2, ([1, 1, 1], 2), 1)), none) .leaf))
                (.node .leaf 2 (0, ([], 2), (.node (.node .leaf 851 ((some (2, ([1, 1], 0), 0)), none) .leaf) 2661 ((some (2, ([1, 1, 1], 2), 0)), none) .leaf)) .leaf))
             3 (0, ([], 3), (.node .leaf 0 (none, none) .leaf))
             (.node
                (.node .leaf 4 (0, ([], 4), (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 856 ((some (2, ([1, 1], 1), 0)), none) (.node .leaf 861 ((some (2, ([1, 1], 2), 0)), none) .leaf)) 866 ((some (2, ([1, 1], 3), 0)), none) (.node (.node .leaf 871 ((some (2, ([1, 1], 4), 0)), none) .leaf) 1756 ((some (2, ([1, 1, 0], 1), 0)), none) .leaf)) 1761 ((some (2, ([1, 1, 0], 2), 0)), none) (.node (.node (.node .leaf 1766 ((some (2, ([1, 1, 0], 3), 0)), none) .leaf) 1771 ((some (2, ([1, 1, 0], 4), 0)), none) .leaf) 2661 ((some (2, ([1, 1, 1], 2), 0)), none) (.node (.node .leaf 2662 ((some (2, ([1, 1, 1], 2), 1)), none) .leaf) 2671 ((some (2, ([1, 1, 1], 4), 0)), none) .leaf)))) .leaf)
                5 (1, ([], 0), (.node .leaf 252 ((some (2, ([1], 0), 1)), none) .leaf))
                (.node .leaf 6 (1, ([], 1), (.node (.node .leaf 251 ((some (2, ([1], 0), 0)), none) .leaf) 2656 ((some (2, ([1, 1, 1], 1), 0)), none) .leaf)) .leaf)))
          7 (1, ([], 2), (.node .leaf 0 (none, none) .leaf))
          (.node
             (.node
                (.node .leaf 8 (1, ([], 3), (.node .leaf 2657 ((some (2, ([1, 1, 1], 1), 1)), none) .leaf)) .leaf)
                9 (1, ([], 4), (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 256 ((some (2, ([1], 1), 0)), none) (.node .leaf 261 ((some (2, ([1], 2), 0)), none) .leaf)) 266 ((some (2, ([1], 3), 0)), none) (.node (.node .leaf 271 ((some (2, ([1], 4), 0)), none) .leaf) 556 ((some (2, ([1, 0], 1), 0)), none) .leaf)) 561 ((some (2, ([1, 0], 2), 0)), none) (.node (.node (.node .leaf 566 ((some (2, ([1, 0], 3), 0)), none) .leaf) 571 ((some (2, ([1, 0], 4), 0)), none) .leaf) 2656 ((some (2, ([1, 1, 1], 1), 0)), none) (.node (.node .leaf 2657 ((some (2, ([1, 1, 1], 1), 1)), none) .leaf) 2671 ((some (2, ([1, 1, 1], 4), 0)), none) .leaf))))
                (.node .leaf 15 (3, ([], 0), (.node .leaf 51 ((some (2, ([], 0), 0)), none) .leaf)) .leaf))
             16 (3, ([], 1), (.node .leaf 0 (none, none) .leaf))
             (.node
                (.node .leaf 17 (3, ([], 2), (.node (.node .leaf 2652 ((some (2, ([1, 1, 1], 0), 1)), none) .leaf) 2667 ((some (2, ([1, 1, 1], 3), 1)), none) .leaf)) .leaf)
                18 (3, ([], 3), (.node (.node .leaf 2651 ((some (2, ([1, 1, 1], 0), 0)), none) .leaf) 2666 ((some (2, ([1, 1, 1], 3), 0)), none) .leaf))
                .leaf)))
       19 (3, ([], 4), (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 156 ((some (2, ([0], 1), 0)), none) .leaf) 161 ((some (2, ([0], 2), 0)), none) (.node .leaf 166 ((some (2, ([0], 3), 0)), none) .leaf)) 171 ((some (2, ([0], 4), 0)), none) (.node (.node .leaf 2666 ((some (2, ([1, 1, 1], 3), 0)), none) .leaf) 2667 ((some (2, ([1, 1, 1], 3), 1)), none) (.node .leaf 2671 ((some (2, ([1, 1, 1], 4), 0)), none) .leaf))))
       (.node
          (.node
             (.node
                (.node .leaf 36 (3, ([0], 1), (.node .leaf 156 ((some (2, ([0], 1), 0)), none) .leaf)) .leaf)
                37 (3, ([0], 2), (.node .leaf 161 ((some (2, ([0], 2), 0)), none) .leaf))
                (.node .leaf 38 (3, ([0], 3), (.node .leaf 166 ((some (2, ([0], 3), 0)), none) .leaf)) .leaf))
             39 (3, ([0], 4), (.node .leaf 171 ((some (2, ([0], 4), 0)), none) .leaf))
             (.node
                (.node .leaf 40 (0, ([1], 0), (.node .leaf 852 ((some (2, ([1, 1], 0), 1)), none) .leaf)) .leaf)
                41 (0, ([1], 1), (.node (.node .leaf 851 ((some (2, ([1, 1], 0), 0)), none) .leaf) 2661 ((some (2, ([1, 1, 1], 2), 0)), none) .leaf))
                .leaf))
          42 (0, ([1], 2), (.node .leaf 0 (none, none) .leaf))
          (.node
             (.node
                (.node .leaf 43 (0, ([1], 3), (.node .leaf 2662 ((some (2, ([1, 1, 1], 2), 1)), none) .leaf)) .leaf)
                45 (1, ([1], 0), (.node .leaf 251 ((some (2, ([1], 0), 0)), none) .leaf))
                (.node .leaf 46 (1, ([1], 1), (.node .leaf 0 (none, none) .leaf)) .leaf))
             47 (1, ([1], 2), (.node .leaf 2657 ((some (2, ([1, 1, 1], 1), 1)), none) .leaf))
             (.node
                (.node .leaf 48 (1, ([1], 3), (.node .leaf 2656 ((some (2, ([1, 1, 1], 1), 0)), none) .leaf)) .leaf)
                49 (1, ([1], 4), (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 556 ((some (2, ([1, 0], 1), 0)), none) .leaf) 561 ((some (2, ([1, 0], 2), 0)), none) (.node .leaf 566 ((some (2, ([1, 0], 3), 0)), none) .leaf)) 571 ((some (2, ([1, 0], 4), 0)), none) (.node (.node .leaf 2656 ((some (2, ([1, 1, 1], 1), 0)), none) .leaf) 2657 ((some (2, ([1, 1, 1], 1), 1)), none) (.node .leaf 2671 ((some (2, ([1, 1, 1], 4), 0)), none) .leaf))))
                .leaf))))
    55 (3, ([1], 0), (.node .leaf 0 (none, none) .leaf))
    (.node
       (.node
          (.node
             (.node
                (.node .leaf 56 (3, ([1], 1), (.node (.node .leaf 2652 ((some (2, ([1, 1, 1], 0), 1)), none) .leaf) 2667 ((some (2, ([1, 1, 1], 3), 1)), none) .leaf)) .leaf)
                57 (3, ([1], 2), (.node (.node .leaf 2651 ((some (2, ([1, 1, 1], 0), 0)), none) .leaf) 2666 ((some (2, ([1, 1, 1], 3), 0)), none) .leaf))
                (.node .leaf 58 (3, ([1], 3), (.node .leaf 0 (none, none) .leaf)) .leaf))
             59 (3, ([1], 4), (.node (.node (.node .leaf 0 (none, none) .leaf) 2666 ((some (2, ([1, 1, 1], 3), 0)), none) .leaf) 2667 ((some (2, ([1, 1, 1], 3), 1)), none) (.node .leaf 2671 ((some (2, ([1, 1, 1], 4), 0)), none) .leaf)))
             (.node
                (.node .leaf 106 (1, ([1, 0], 1), (.node .leaf 556 ((some (2, ([1, 0], 1), 0)), none) .leaf)) .leaf)
                107 (1, ([1, 0], 2), (.node .leaf 561 ((some (2, ([1, 0], 2), 0)), none) .leaf))
                (.node .leaf 108 (1, ([1, 0], 3), (.node .leaf 566 ((some (2, ([1, 0], 3), 0)), none) .leaf)) .leaf)))
          109 (1, ([1, 0], 4), (.node .leaf 571 ((some (2, ([1, 0], 4), 0)), none) .leaf))
          (.node
             (.node
                (.node .leaf 160 (0, ([1, 1], 0), (.node .leaf 851 ((some (2, ([1, 1], 0), 0)), none) .leaf)) .leaf)
                161 (0, ([1, 1], 1), (.node .leaf 0 (none, none) .leaf))
                (.node .leaf 162 (0, ([1, 1], 2), (.node .leaf 2662 ((some (2, ([1, 1, 1], 2), 1)), none) .leaf)) .leaf))
             163 (0, ([1, 1], 3), (.node .leaf 2661 ((some (2, ([1, 1, 1], 2), 0)), none) .leaf))
             (.node
                (.node .leaf 164 (0, ([1, 1], 4), (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 1756 ((some (2, ([1, 1, 0], 1), 0)), none) .leaf) 1761 ((some (2, ([1, 1, 0], 2), 0)), none) (.node .leaf 1766 ((some (2, ([1, 1, 0], 3), 0)), none) .leaf)) 1771 ((some (2, ([1, 1, 0], 4), 0)), none) (.node (.node .leaf 2661 ((some (2, ([1, 1, 1], 2), 0)), none) .leaf) 2662 ((some (2, ([1, 1, 1], 2), 1)), none) (.node .leaf 2671 ((some (2, ([1, 1, 1], 4), 0)), none) .leaf)))) .leaf)
                165 (1, ([1, 1], 0), (.node .leaf 0 (none, none) .leaf))
                .leaf)))
       166 (1, ([1, 1], 1), (.node .leaf 2657 ((some (2, ([1, 1, 1], 1), 1)), none) .leaf))
       (.node
          (.node
             (.node
                (.node .leaf 167 (1, ([1, 1], 2), (.node .leaf 2656 ((some (2, ([1, 1, 1], 1), 0)), none) .leaf)) .leaf)
                168 (1, ([1, 1], 3), (.node .leaf 0 (none, none) .leaf))
                (.node .leaf 169 (1, ([1, 1], 4), (.node (.node (.node .leaf 0 (none, none) .leaf) 2656 ((some (2, ([1, 1, 1], 1), 0)), none) .leaf) 2657 ((some (2, ([1, 1, 1], 1), 1)), none) (.node .leaf 2671 ((some (2, ([1, 1, 1], 4), 0)), none) .leaf))) .leaf))
             175 (3, ([1, 1], 0), (.node .leaf 2652 ((some (2, ([1, 1, 1], 0), 1)), none) .leaf))
             (.node
                (.node .leaf 176 (3, ([1, 1], 1), (.node (.node .leaf 2651 ((some (2, ([1, 1, 1], 0), 0)), none) .leaf) 2666 ((some (2, ([1, 1, 1], 3), 0)), none) .leaf)) .leaf)
                177 (3, ([1, 1], 2), (.node .leaf 0 (none, none) .leaf))
                .leaf))
          178 (3, ([1, 1], 3), (.node .leaf 2667 ((some (2, ([1, 1, 1], 3), 1)), none) .leaf))
          (.node
             (.node
                (.node .leaf 341 (0, ([1, 1, 0], 1), (.node .leaf 1756 ((some (2, ([1, 1, 0], 1), 0)), none) .leaf)) .leaf)
                342 (0, ([1, 1, 0], 2), (.node .leaf 1761 ((some (2, ([1, 1, 0], 2), 0)), none) .leaf))
                (.node .leaf 343 (0, ([1, 1, 0], 3), (.node .leaf 1766 ((some (2, ([1, 1, 0], 3), 0)), none) .leaf)) .leaf))
             344 (0, ([1, 1, 0], 4), (.node .leaf 1771 ((some (2, ([1, 1, 0], 4), 0)), none) .leaf))
             (.node
                (.node .leaf 522 (0, ([1, 1, 1], 2), (.node .leaf 2661 ((some (2, ([1, 1, 1], 2), 0)), none) .leaf)) .leaf)
                524 (0, ([1, 1, 1], 4), (.node (.node (.node .leaf 0 (none, none) .leaf) 2661 ((some (2, ([1, 1, 1], 2), 0)), none) .leaf) 2662 ((some (2, ([1, 1, 1], 2), 1)), none) (.node .leaf 2671 ((some (2, ([1, 1, 1], 4), 0)), none) .leaf)))
                .leaf))))
  pot := .node
    (.node .leaf 175 (3, ([1, 1], 0), 1) .leaf)
    537 (3, ([1, 1, 1], 2), 1)
    .leaf
  rk := .leaf
  glider := .node
    (.node
       (.node
          (.node
             (.node .leaf 10 (2, ([], 0)) .leaf)
             11 (2, ([], 1))
             .leaf)
          12 (2, ([], 2))
          (.node
             (.node .leaf 13 (2, ([], 3)) .leaf)
             14 (2, ([], 4))
             .leaf))
       50 (2, ([1], 0))
       (.node
          (.node
             (.node .leaf 51 (2, ([1], 1)) .leaf)
             52 (2, ([1], 2))
             .leaf)
          53 (2, ([1], 3))
          (.node .leaf 54 (2, ([1], 4)) .leaf)))
    170 (2, ([1, 1], 0))
    (.node
       (.node
          (.node
             (.node .leaf 171 (2, ([1, 1], 1)) .leaf)
             172 (2, ([1, 1], 2))
             .leaf)
          173 (2, ([1, 1], 3))
          (.node .leaf 174 (2, ([1, 1], 4)) .leaf))
       530 (2, ([1, 1, 1], 0))
       (.node
          (.node
             (.node .leaf 531 (2, ([1, 1, 1], 1)) .leaf)
             532 (2, ([1, 1, 1], 2))
             .leaf)
          533 (2, ([1, 1, 1], 3))
          (.node .leaf 534 (2, ([1, 1, 1], 4)) .leaf)))
  nodes := .leaf

theorem m3_check : Extent.check m3 m3_cert = true := by decide +kernel

theorem m3_decided : MachineDecidedBy m3 (Extent.decide m3 m3_cert m3_check) :=
  Extent.decided m3_check

/-- Standard-format TM (4, 2): `---1LB_1RC1LA_0LA0RD_1RB1RD` -/
def m4 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

def m4_cert : Extent.Cert 4 2 where
  mirror := true
  K := 3
  cap := 4
  fuel := 3
  esc := []
  tcs := []
  bfuel := 6
  B := 16
  dfa := ⟨[[0, 1], [3, 2], [3, 1], [3, 3]]⟩
  tl := [1, 2]
  wt := []
  wv := false
  scale := 0
  table := .node
    (.node
       (.node
          (.node
             (.node
                (.node .leaf 4 (1, ([], 0), (.node .leaf 182 ((some (1, ([1], 0), 1)), none) .leaf)) .leaf)
                5 (1, ([], 1), (.node (.node .leaf 161 ((some (0, ([1], 0), 0)), none) .leaf) 171 ((some (0, ([1], 2), 0)), none) .leaf))
                .leaf)
             6 (1, ([], 2), (.node .leaf 166 ((some (0, ([1], 1), 0)), none) .leaf))
             (.node .leaf 7 (1, ([], 3), (.node (.node (.node .leaf 0 (none, none) .leaf) 176 ((some (0, ([1], 3), 0)), none) .leaf) 426 ((some (1, ([1, 0], 1), 0)), none) (.node (.node .leaf 431 ((some (1, ([1, 0], 2), 0)), none) .leaf) 436 ((some (1, ([1, 0], 3), 0)), none) .leaf))) .leaf))
          8 (2, ([], 0), (.node .leaf 1 ((some (0, ([], 0), 0)), none) .leaf))
          (.node
             (.node .leaf 9 (2, ([], 1), (.node .leaf 0 (none, none) .leaf)) .leaf)
             10 (2, ([], 2), (.node .leaf 0 (none, none) .leaf))
             (.node .leaf 11 (2, ([], 3), (.node (.node (.node .leaf 0 (none, none) .leaf) 86 ((some (0, ([0], 1), 0)), none) .leaf) 91 ((some (0, ([0], 2), 0)), none) (.node .leaf 96 ((some (0, ([0], 3), 0)), none) .leaf))) .leaf)))
       12 (3, ([], 0), (.node .leaf 643 ((some (0, ([1, 1], 0), 2)), none) .leaf))
       (.node
          (.node
             (.node
                (.node .leaf 13 (3, ([], 1), (.node (.node .leaf 2103 ((some (1, ([1, 1, 1], 0), 2)), none) .leaf) 2113 ((some (1, ([1, 1, 1], 2), 2)), none) .leaf)) .leaf)
                14 (3, ([], 2), (.node .leaf 2088 ((some (0, ([1, 1, 1], 1), 2)), none) .leaf))
                .leaf)
             15 (3, ([], 3), (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 661 ((some (1, ([1, 1], 0), 0)), none) (.node .leaf 666 ((some (1, ([1, 1], 1), 0)), none) .leaf)) 671 ((some (1, ([1, 1], 2), 0)), none) (.node (.node .leaf 676 ((some (1, ([1, 1], 3), 0)), none) .leaf) 1366 ((some (0, ([1, 1, 0], 1), 0)), none) (.node .leaf 1371 ((some (0, ([1, 1, 0], 2), 0)), none) .leaf))) 1376 ((some (0, ([1, 1, 0], 3), 0)), none) (.node (.node (.node .leaf 2081 ((some (0, ([1, 1, 1], 0), 0)), none) .leaf) 2086 ((some (0, ([1, 1, 1], 1), 0)), none) (.node .leaf 2091 ((some (0, ([1, 1, 1], 2), 0)), none) .leaf)) 2096 ((some (0, ([1, 1, 1], 3), 0)), none) (.node (.node .leaf 2106 ((some (1, ([1, 1, 1], 1), 0)), none) .leaf) 2111 ((some (1, ([1, 1, 1], 2), 0)), none) (.node .leaf 2116 ((some (1, ([1, 1, 1], 3), 0)), none) .leaf)))))
             (.node .leaf 29 (3, ([0], 1), (.node (.node .leaf 661 ((some (1, ([1, 1], 0), 0)), none) .leaf) 671 ((some (1, ([1, 1], 2), 0)), none) .leaf)) .leaf))
          30 (3, ([0], 2), (.node .leaf 666 ((some (1, ([1, 1], 1), 0)), none) .leaf))
          (.node
             (.node .leaf 31 (3, ([0], 3), (.node (.node (.node .leaf 0 (none, none) .leaf) 676 ((some (1, ([1, 1], 3), 0)), none) .leaf) 1366 ((some (0, ([1, 1, 0], 1), 0)), none) (.node (.node .leaf 1371 ((some (0, ([1, 1, 0], 2), 0)), none) .leaf) 1376 ((some (0, ([1, 1, 0], 3), 0)), none) .leaf))) .leaf)
             40 (2, ([1], 0), (.node .leaf 0 (none, none) .leaf))
             (.node .leaf 44 (3, ([1], 0), (.node .leaf 2103 ((some (1, ([1, 1, 1], 0), 2)), none) .leaf)) .leaf))))
    45 (3, ([1], 1), (.node .leaf 2088 ((some (0, ([1, 1, 1], 1), 2)), none) .leaf))
    (.node
       (.node
          (.node
             (.node
                (.node .leaf 46 (3, ([1], 2), (.node .leaf 2113 ((some (1, ([1, 1, 1], 2), 2)), none) .leaf)) .leaf)
                47 (3, ([1], 3), (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 2081 ((some (0, ([1, 1, 1], 0), 0)), none) .leaf) 2086 ((some (0, ([1, 1, 1], 1), 0)), none) (.node .leaf 2091 ((some (0, ([1, 1, 1], 2), 0)), none) .leaf)) 2096 ((some (0, ([1, 1, 1], 3), 0)), none) (.node (.node .leaf 2106 ((some (1, ([1, 1, 1], 1), 0)), none) .leaf) 2111 ((some (1, ([1, 1, 1], 2), 0)), none) (.node .leaf 2116 ((some (1, ([1, 1, 1], 3), 0)), none) .leaf))))
                .leaf)
             89 (2, ([1, 0], 1), (.node .leaf 0 (none, none) .leaf))
             (.node .leaf 90 (2, ([1, 0], 2), (.node .leaf 0 (none, none) .leaf)) .leaf))
          91 (2, ([1, 0], 3), (.node .leaf 0 (none, none) .leaf))
          (.node
             (.node .leaf 136 (2, ([1, 1], 0), (.node .leaf 0 (none, none) .leaf)) .leaf)
             137 (2, ([1, 1], 1), (.node .leaf 0 (none, none) .leaf))
             (.node .leaf 138 (2, ([1, 1], 2), (.node .leaf 0 (none, none) .leaf)) .leaf)))
       139 (2, ([1, 1], 3), (.node .leaf 0 (none, none) .leaf))
       (.node
          (.node
             (.node
                (.node .leaf 140 (3, ([1, 1], 0), (.node .leaf 2088 ((some (0, ([1, 1, 1], 1), 2)), none) .leaf)) .leaf)
                141 (3, ([1, 1], 1), (.node .leaf 2113 ((some (1, ([1, 1, 1], 2), 2)), none) .leaf))
                .leaf)
             142 (3, ([1, 1], 2), (.node .leaf 2088 ((some (0, ([1, 1, 1], 1), 2)), none) .leaf))
             (.node .leaf 143 (3, ([1, 1], 3), (.node (.node (.node .leaf 0 (none, none) .leaf) 2086 ((some (0, ([1, 1, 1], 1), 0)), none) (.node .leaf 2091 ((some (0, ([1, 1, 1], 2), 0)), none) .leaf)) 2096 ((some (0, ([1, 1, 1], 3), 0)), none) (.node (.node .leaf 2106 ((some (1, ([1, 1, 1], 1), 0)), none) .leaf) 2111 ((some (1, ([1, 1, 1], 2), 0)), none) (.node .leaf 2116 ((some (1, ([1, 1, 1], 3), 0)), none) .leaf)))) .leaf))
          424 (2, ([1, 1, 1], 0), (.node .leaf 0 (none, none) .leaf))
          (.node
             (.node .leaf 425 (2, ([1, 1, 1], 1), (.node .leaf 0 (none, none) .leaf)) .leaf)
             426 (2, ([1, 1, 1], 2), (.node .leaf 0 (none, none) .leaf))
             (.node .leaf 427 (2, ([1, 1, 1], 3), (.node .leaf 0 (none, none) .leaf)) .leaf))))
  pot := .node
    (.node .leaf 136 (2, ([1, 1], 0), 17) .leaf)
    425 (2, ([1, 1, 1], 1), 17)
    .leaf
  rk := .leaf
  glider := .leaf
  nodes := .node
    (.node
       (.node
          (.node .leaf 0 (0, ([], 0), 1, 0) .leaf)
          1 (0, ([], 1), 1, 0)
          (.node .leaf 2 (0, ([], 2), 1, 0) .leaf))
       3 (0, ([], 3), 1, 0)
       (.node
          (.node .leaf 4 (1, ([], 0), 2, 0) .leaf)
          5 (1, ([], 1), 1, 0)
          .leaf))
    6 (1, ([], 2), 1, 0)
    (.node
       (.node
          (.node .leaf 7 (1, ([], 3), 2, 0) .leaf)
          36 (1, ([1], 0), 1, 0)
          .leaf)
       85 (1, ([1, 0], 1), 1, 0)
       (.node
          (.node .leaf 86 (1, ([1, 0], 2), 1, 0) .leaf)
          87 (1, ([1, 0], 3), 1, 0)
          .leaf))

theorem m4_check : Extent.check m4 m4_cert = true := by decide +kernel

theorem m4_decided : MachineDecidedBy m4 (Extent.decide m4 m4_cert m4_check) :=
  Extent.decided m4_check

/-- Standard-format TM (4, 2): `---0LB_1LC1LA_0LD0LC_1RD1RB` -/
def m5 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

def m5_cert : Extent.Cert 4 2 where
  mirror := false
  K := 5
  cap := 4
  fuel := 4
  esc := []
  tcs := []
  bfuel := 6
  B := 29
  dfa := ⟨[[0, 1], [3, 2], [3, 2], [3, 3]]⟩
  tl := [1, 2]
  wt := [[0, 0], [1, 0], [1, 0], [1, 0]]
  wv := false
  scale := 5
  table := .node
    (.node
       (.node
          (.node
             (.node
                (.node
                   (.node .leaf 0 (0, ([], 0), (.node .leaf 0 (none, none) .leaf)) .leaf)
                   1 (0, ([], 1), (.node .leaf 19390 ((some (1, ([1, 1, 1, 1, 1], 1), 4)), some 0) .leaf))
                   .leaf)
                2 (0, ([], 2), (.node .leaf 0 (none, none) .leaf))
                (.node .leaf 3 (0, ([], 3), (.node (.node (.node .leaf 0 (none, none) .leaf) 19391 ((some (1, ([1, 1, 1, 1, 1], 2), 0)), some (-5)) .leaf) 19393 ((some (1, ([1, 1, 1, 1, 1], 2), 2)), some (-3)) (.node (.node .leaf 19395 ((some (1, ([1, 1, 1, 1, 1], 2), 4)), some (-1)) .leaf) 19396 ((some (1, ([1, 1, 1, 1, 1], 3), 0)), some (-5)) .leaf))) .leaf))
             4 (1, ([], 0), (.node .leaf 2104 ((some (1, ([1, 1, 1], 0), 3)), some 0) .leaf))
             (.node
                (.node
                   (.node .leaf 5 (1, ([], 1), (.node .leaf 0 (none, none) .leaf)) .leaf)
                   6 (1, ([], 2), (.node .leaf 0 (none, none) .leaf))
                   .leaf)
                7 (1, ([], 3), (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 2106 ((some (1, ([1, 1, 1], 1), 0)), some (-3)) (.node .leaf 2111 ((some (1, ([1, 1, 1], 2), 0)), some (-3)) .leaf)) 2116 ((some (1, ([1, 1, 1], 3), 0)), some (-3)) (.node (.node .leaf 6423 ((some (1, ([1, 1, 1, 1], 0), 2)), some (-1)) .leaf) 6426 ((some (1, ([1, 1, 1, 1], 1), 0)), some (-3)) (.node .leaf 6431 ((some (1, ([1, 1, 1, 1], 2), 0)), some (-3)) .leaf))) 6436 ((some (1, ([1, 1, 1, 1], 3), 0)), some (-3)) (.node (.node (.node .leaf 19383 ((some (1, ([1, 1, 1, 1, 1], 0), 2)), some (-1)) .leaf) 19386 ((some (1, ([1, 1, 1, 1, 1], 1), 0)), some (-3)) (.node .leaf 19388 ((some (1, ([1, 1, 1, 1, 1], 1), 2)), some (-1)) .leaf)) 19391 ((some (1, ([1, 1, 1, 1, 1], 2), 0)), some (-3)) (.node (.node .leaf 19393 ((some (1, ([1, 1, 1, 1, 1], 2), 2)), some (-1)) .leaf) 19396 ((some (1, ([1, 1, 1, 1, 1], 3), 0)), some (-3)) .leaf))))
                (.node .leaf 8 (2, ([], 0), (.node .leaf 703 ((some (3, ([1, 1], 0), 2)), some 0) .leaf)) .leaf)))
          9 (2, ([], 1), (.node .leaf 2143 ((some (3, ([1, 1, 1], 0), 2)), some 0) .leaf))
          (.node
             (.node
                (.node
                   (.node .leaf 10 (2, ([], 2), (.node (.node (.node .leaf 6463 ((some (3, ([1, 1, 1, 1], 0), 2)), some 0) .leaf) 19423 ((some (3, ([1, 1, 1, 1, 1], 0), 2)), some 0) .leaf) 19428 ((some (3, ([1, 1, 1, 1, 1], 1), 2)), some 0) (.node .leaf 19433 ((some (3, ([1, 1, 1, 1, 1], 2), 2)), some 0) .leaf))) .leaf)
                   11 (2, ([], 3), (.node (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 706 ((some (3, ([1, 1], 1), 0)), some (-2)) (.node .leaf 711 ((some (3, ([1, 1], 2), 0)), some (-2)) .leaf)) 716 ((some (3, ([1, 1], 3), 0)), some (-2)) (.node (.node .leaf 2146 ((some (3, ([1, 1, 1], 1), 0)), some (-2)) .leaf) 2151 ((some (3, ([1, 1, 1], 2), 0)), some (-2)) .leaf)) 2156 ((some (3, ([1, 1, 1], 3), 0)), some (-2)) (.node (.node (.node .leaf 6423 ((some (1, ([1, 1, 1, 1], 0), 2)), some (-1)) .leaf) 6426 ((some (1, ([1, 1, 1, 1], 1), 0)), some (-3)) .leaf) 6431 ((some (1, ([1, 1, 1, 1], 2), 0)), some (-3)) (.node (.node .leaf 6436 ((some (1, ([1, 1, 1, 1], 3), 0)), some (-3)) .leaf) 6466 ((some (3, ([1, 1, 1, 1], 1), 0)), some (-2)) .leaf))) 6471 ((some (3, ([1, 1, 1, 1], 2), 0)), some (-2)) (.node (.node (.node (.node .leaf 6476 ((some (3, ([1, 1, 1, 1], 3), 0)), some (-2)) .leaf) 19383 ((some (1, ([1, 1, 1, 1, 1], 0), 2)), some (-1)) .leaf) 19386 ((some (1, ([1, 1, 1, 1, 1], 1), 0)), some (-3)) (.node (.node .leaf 19388 ((some (1, ([1, 1, 1, 1, 1], 1), 2)), some (-1)) .leaf) 19391 ((some (1, ([1, 1, 1, 1, 1], 2), 0)), some (-3)) .leaf)) 19393 ((some (1, ([1, 1, 1, 1, 1], 2), 2)), some (-1)) (.node (.node (.node .leaf 19395 ((some (1, ([1, 1, 1, 1, 1], 2), 4)), some (-1)) .leaf) 19396 ((some (1, ([1, 1, 1, 1, 1], 3), 0)), some (-3)) .leaf) 19426 ((some (3, ([1, 1, 1, 1, 1], 1), 0)), some (-2)) (.node (.node .leaf 19431 ((some (3, ([1, 1, 1, 1, 1], 2), 0)), some (-2)) .leaf) 19436 ((some (3, ([1, 1, 1, 1, 1], 3), 0)), some (-2)) .leaf)))))
                   .leaf)
                12 (3, ([], 0), (.node .leaf 222 ((some (3, ([1], 0), 1)), some 0) .leaf))
                (.node .leaf 13 (3, ([], 1), (.node .leaf 181 ((some (1, ([1], 0), 0)), some 0) .leaf)) .leaf))
             14 (3, ([], 2), (.node (.node .leaf 186 ((some (1, ([1], 1), 0)), some 0) .leaf) 191 ((some (1, ([1], 2), 0)), some 0) .leaf))
             (.node
                (.node .leaf 15 (3, ([], 3), (.node (.node (.node .leaf 196 ((some (1, ([1], 3), 0)), some 0) .leaf) 226 ((some (3, ([1], 1), 0)), some (-1)) .leaf) 231 ((some (3, ([1], 2), 0)), some (-1)) (.node .leaf 236 ((some (3, ([1], 3), 0)), some (-1)) .leaf))) .leaf)
                32 (0, ([1], 0), (.node .leaf 19390 ((some (1, ([1, 1, 1, 1, 1], 1), 4)), some 0) .leaf))
                (.node .leaf 33 (0, ([1], 1), (.node .leaf 0 (none, none) .leaf)) .leaf))))
       34 (0, ([1], 2), (.node .leaf 0 (none, none) .leaf))
       (.node
          (.node
             (.node
                (.node
                   (.node .leaf 35 (0, ([1], 3), (.node (.node (.node .leaf 0 (none, none) .leaf) 19391 ((some (1, ([1, 1, 1, 1, 1], 2), 0)), some (-5)) .leaf) 19393 ((some (1, ([1, 1, 1, 1, 1], 2), 2)), some (-3)) (.node (.node .leaf 19395 ((some (1, ([1, 1, 1, 1, 1], 2), 4)), some (-1)) .leaf) 19396 ((some (1, ([1, 1, 1, 1, 1], 3), 0)), some (-5)) .leaf))) .leaf)
                   36 (1, ([1], 0), (.node .leaf 0 (none, none) .leaf))
                   .leaf)
                37 (1, ([1], 1), (.node .leaf 0 (none, none) .leaf))
                (.node .leaf 38 (1, ([1], 2), (.node .leaf 0 (none, none) .leaf)) .leaf))
             39 (1, ([1], 3), (.node .leaf 0 (none, none) .leaf))
             (.node
                (.node .leaf 40 (2, ([1], 0), (.node .leaf 2143 ((some (3, ([1, 1, 1], 0), 2)), some 0) .leaf)) .leaf)
                41 (2, ([1], 1), (.node .leaf 6463 ((some (3, ([1, 1, 1, 1], 0), 2)), some 0) .leaf))
                (.node .leaf 42 (2, ([1], 2), (.node (.node .leaf 19423 ((some (3, ([1, 1, 1, 1, 1], 0), 2)), some 0) .leaf) 19428 ((some (3, ([1, 1, 1, 1, 1], 1), 2)), some 0) (.node .leaf 19433 ((some (3, ([1, 1, 1, 1, 1], 2), 2)), some 0) .leaf))) .leaf)))
          43 (2, ([1], 3), (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 2146 ((some (3, ([1, 1, 1], 1), 0)), some (-2)) (.node .leaf 2151 ((some (3, ([1, 1, 1], 2), 0)), some (-2)) .leaf)) 2156 ((some (3, ([1, 1, 1], 3), 0)), some (-2)) (.node (.node .leaf 6466 ((some (3, ([1, 1, 1, 1], 1), 0)), some (-2)) .leaf) 6471 ((some (3, ([1, 1, 1, 1], 2), 0)), some (-2)) (.node .leaf 6476 ((some (3, ([1, 1, 1, 1], 3), 0)), some (-2)) .leaf))) 19391 ((some (1, ([1, 1, 1, 1, 1], 2), 0)), some (-5)) (.node (.node (.node .leaf 19393 ((some (1, ([1, 1, 1, 1, 1], 2), 2)), some (-3)) .leaf) 19395 ((some (1, ([1, 1, 1, 1, 1], 2), 4)), some (-1)) (.node .leaf 19396 ((some (1, ([1, 1, 1, 1, 1], 3), 0)), some (-5)) .leaf)) 19426 ((some (3, ([1, 1, 1, 1, 1], 1), 0)), some (-2)) (.node (.node .leaf 19431 ((some (3, ([1, 1, 1, 1, 1], 2), 0)), some (-2)) .leaf) 19436 ((some (3, ([1, 1, 1, 1, 1], 3), 0)), some (-2)) .leaf))))
          (.node
             (.node
                (.node
                   (.node .leaf 128 (0, ([1, 1], 0), (.node .leaf 0 (none, none) .leaf)) .leaf)
                   129 (0, ([1, 1], 1), (.node .leaf 0 (none, none) .leaf))
                   .leaf)
                130 (0, ([1, 1], 2), (.node .leaf 0 (none, none) .leaf))
                (.node .leaf 131 (0, ([1, 1], 3), (.node .leaf 0 (none, none) .leaf)) .leaf))
             132 (1, ([1, 1], 0), (.node .leaf 0 (none, none) .leaf))
             (.node
                (.node .leaf 133 (1, ([1, 1], 1), (.node .leaf 0 (none, none) .leaf)) .leaf)
                134 (1, ([1, 1], 2), (.node .leaf 0 (none, none) .leaf))
                (.node .leaf 135 (1, ([1, 1], 3), (.node .leaf 0 (none, none) .leaf)) .leaf)))))
    136 (2, ([1, 1], 0), (.node .leaf 6463 ((some (3, ([1, 1, 1, 1], 0), 2)), some 0) .leaf))
    (.node
       (.node
          (.node
             (.node
                (.node
                   (.node .leaf 137 (2, ([1, 1], 1), (.node .leaf 19423 ((some (3, ([1, 1, 1, 1, 1], 0), 2)), some 0) .leaf)) .leaf)
                   138 (2, ([1, 1], 2), (.node (.node .leaf 19428 ((some (3, ([1, 1, 1, 1, 1], 1), 2)), some 0) .leaf) 19433 ((some (3, ([1, 1, 1, 1, 1], 2), 2)), some 0) .leaf))
                   .leaf)
                139 (2, ([1, 1], 3), (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 6466 ((some (3, ([1, 1, 1, 1], 1), 0)), some (-2)) .leaf) 6471 ((some (3, ([1, 1, 1, 1], 2), 0)), some (-2)) (.node (.node .leaf 6476 ((some (3, ([1, 1, 1, 1], 3), 0)), some (-2)) .leaf) 19391 ((some (1, ([1, 1, 1, 1, 1], 2), 0)), some (-7)) .leaf)) 19393 ((some (1, ([1, 1, 1, 1, 1], 2), 2)), some (-5)) (.node (.node (.node .leaf 19395 ((some (1, ([1, 1, 1, 1, 1], 2), 4)), some (-1)) .leaf) 19396 ((some (1, ([1, 1, 1, 1, 1], 3), 0)), some (-7)) .leaf) 19426 ((some (3, ([1, 1, 1, 1, 1], 1), 0)), some (-2)) (.node (.node .leaf 19431 ((some (3, ([1, 1, 1, 1, 1], 2), 0)), some (-2)) .leaf) 19436 ((some (3, ([1, 1, 1, 1, 1], 3), 0)), some (-2)) .leaf))))
                (.node .leaf 416 (0, ([1, 1, 1], 0), (.node .leaf 0 (none, none) .leaf)) .leaf))
             417 (0, ([1, 1, 1], 1), (.node .leaf 0 (none, none) .leaf))
             (.node
                (.node .leaf 418 (0, ([1, 1, 1], 2), (.node .leaf 0 (none, none) .leaf)) .leaf)
                419 (0, ([1, 1, 1], 3), (.node .leaf 0 (none, none) .leaf))
                (.node .leaf 420 (1, ([1, 1, 1], 0), (.node .leaf 0 (none, none) .leaf)) .leaf)))
          421 (1, ([1, 1, 1], 1), (.node .leaf 0 (none, none) .leaf))
          (.node
             (.node
                (.node
                   (.node .leaf 422 (1, ([1, 1, 1], 2), (.node .leaf 0 (none, none) .leaf)) .leaf)
                   423 (1, ([1, 1, 1], 3), (.node .leaf 0 (none, none) .leaf))
                   .leaf)
                424 (2, ([1, 1, 1], 0), (.node .leaf 19423 ((some (3, ([1, 1, 1, 1, 1], 0), 2)), some 0) .leaf))
                (.node .leaf 425 (2, ([1, 1, 1], 1), (.node .leaf 19428 ((some (3, ([1, 1, 1, 1, 1], 1), 2)), some 0) .leaf)) .leaf))
             426 (2, ([1, 1, 1], 2), (.node .leaf 19433 ((some (3, ([1, 1, 1, 1, 1], 2), 2)), some 0) .leaf))
             (.node
                (.node .leaf 427 (2, ([1, 1, 1], 3), (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 19391 ((some (1, ([1, 1, 1, 1, 1], 2), 0)), some (-9)) .leaf) 19393 ((some (1, ([1, 1, 1, 1, 1], 2), 2)), some (-7)) (.node .leaf 19395 ((some (1, ([1, 1, 1, 1, 1], 2), 4)), some (-1)) .leaf)) 19396 ((some (1, ([1, 1, 1, 1, 1], 3), 0)), some (-9)) (.node (.node .leaf 19426 ((some (3, ([1, 1, 1, 1, 1], 1), 0)), some (-2)) .leaf) 19431 ((some (3, ([1, 1, 1, 1, 1], 2), 0)), some (-2)) (.node .leaf 19436 ((some (3, ([1, 1, 1, 1, 1], 3), 0)), some (-2)) .leaf)))) .leaf)
                1280 (0, ([1, 1, 1, 1], 0), (.node .leaf 0 (none, none) .leaf))
                (.node .leaf 1281 (0, ([1, 1, 1, 1], 1), (.node .leaf 0 (none, none) .leaf)) .leaf))))
       1282 (0, ([1, 1, 1, 1], 2), (.node .leaf 0 (none, none) .leaf))
       (.node
          (.node
             (.node
                (.node
                   (.node .leaf 1283 (0, ([1, 1, 1, 1], 3), (.node .leaf 0 (none, none) .leaf)) .leaf)
                   1284 (1, ([1, 1, 1, 1], 0), (.node .leaf 0 (none, none) .leaf))
                   .leaf)
                1285 (1, ([1, 1, 1, 1], 1), (.node .leaf 0 (none, none) .leaf))
                (.node .leaf 1286 (1, ([1, 1, 1, 1], 2), (.node .leaf 0 (none, none) .leaf)) .leaf))
             1287 (1, ([1, 1, 1, 1], 3), (.node .leaf 0 (none, none) .leaf))
             (.node
                (.node .leaf 1288 (2, ([1, 1, 1, 1], 0), (.node .leaf 19428 ((some (3, ([1, 1, 1, 1, 1], 1), 2)), some 0) .leaf)) .leaf)
                1289 (2, ([1, 1, 1, 1], 1), (.node .leaf 19433 ((some (3, ([1, 1, 1, 1, 1], 2), 2)), some 0) .leaf))
                (.node .leaf 1290 (2, ([1, 1, 1, 1], 2), (.node .leaf 19433 ((some (3, ([1, 1, 1, 1, 1], 2), 2)), some 0) .leaf)) .leaf)))
          1291 (2, ([1, 1, 1, 1], 3), (.node (.node (.node .leaf 0 (none, none) .leaf) 19391 ((some (1, ([1, 1, 1, 1, 1], 2), 0)), some (-11)) (.node .leaf 19393 ((some (1, ([1, 1, 1, 1, 1], 2), 2)), some (-9)) .leaf)) 19395 ((some (1, ([1, 1, 1, 1, 1], 2), 4)), some (-1)) (.node (.node .leaf 19396 ((some (1, ([1, 1, 1, 1, 1], 3), 0)), some (-11)) .leaf) 19431 ((some (3, ([1, 1, 1, 1, 1], 2), 0)), some (-2)) (.node .leaf 19436 ((some (3, ([1, 1, 1, 1, 1], 3), 0)), some (-2)) .leaf))))
          (.node
             (.node
                (.node
                   (.node .leaf 3872 (0, ([1, 1, 1, 1, 1], 0), (.node .leaf 0 (none, none) .leaf)) .leaf)
                   3873 (0, ([1, 1, 1, 1, 1], 1), (.node .leaf 0 (none, none) .leaf))
                   .leaf)
                3874 (0, ([1, 1, 1, 1, 1], 2), (.node .leaf 0 (none, none) .leaf))
                (.node .leaf 3875 (0, ([1, 1, 1, 1, 1], 3), (.node .leaf 0 (none, none) .leaf)) .leaf))
             3880 (2, ([1, 1, 1, 1, 1], 0), (.node .leaf 19433 ((some (3, ([1, 1, 1, 1, 1], 2), 2)), some 0) .leaf))
             (.node
                (.node .leaf 3881 (2, ([1, 1, 1, 1, 1], 1), (.node .leaf 19433 ((some (3, ([1, 1, 1, 1, 1], 2), 2)), some 0) .leaf)) .leaf)
                3882 (2, ([1, 1, 1, 1, 1], 2), (.node .leaf 19433 ((some (3, ([1, 1, 1, 1, 1], 2), 2)), some 0) .leaf))
                (.node .leaf 3883 (2, ([1, 1, 1, 1, 1], 3), (.node (.node (.node .leaf 0 (none, none) .leaf) 19391 ((some (1, ([1, 1, 1, 1, 1], 2), 0)), some (-13)) (.node .leaf 19393 ((some (1, ([1, 1, 1, 1, 1], 2), 2)), some (-11)) .leaf)) 19395 ((some (1, ([1, 1, 1, 1, 1], 2), 4)), some (-1)) (.node (.node .leaf 19396 ((some (1, ([1, 1, 1, 1, 1], 3), 0)), some (-13)) .leaf) 19431 ((some (3, ([1, 1, 1, 1, 1], 2), 0)), some (-2)) (.node .leaf 19436 ((some (3, ([1, 1, 1, 1, 1], 3), 0)), some (-2)) .leaf)))) .leaf)))))
  pot := .node .leaf 32 (0, ([1], 0), 59) .leaf
  rk := .node
    (.node
       (.node .leaf 132 (1, ([1, 1], 0), 1) .leaf)
       416 (0, ([1, 1, 1], 0), 1)
       (.node .leaf 1284 (1, ([1, 1, 1, 1], 0), 1) .leaf))
    3872 (0, ([1, 1, 1, 1, 1], 0), 1)
    (.node
       (.node .leaf 3874 (0, ([1, 1, 1, 1, 1], 2), 1) .leaf)
       3877 (1, ([1, 1, 1, 1, 1], 1), 1)
       (.node .leaf 3878 (1, ([1, 1, 1, 1, 1], 2), 1) .leaf))
  glider := .node
    (.node
       (.node
          (.node
             (.node
                (.node .leaf 4 (1, ([], 0)) .leaf)
                5 (1, ([], 1))
                .leaf)
             6 (1, ([], 2))
             (.node .leaf 12 (3, ([], 0)) .leaf))
          13 (3, ([], 1))
          (.node
             (.node
                (.node .leaf 14 (3, ([], 2)) .leaf)
                15 (3, ([], 3))
                .leaf)
             44 (3, ([1], 0))
             (.node .leaf 45 (3, ([1], 1)) .leaf)))
       46 (3, ([1], 2))
       (.node
          (.node
             (.node
                (.node .leaf 47 (3, ([1], 3)) .leaf)
                140 (3, ([1, 1], 0))
                .leaf)
             141 (3, ([1, 1], 1))
             (.node .leaf 142 (3, ([1, 1], 2)) .leaf))
          143 (3, ([1, 1], 3))
          (.node
             (.node .leaf 420 (1, ([1, 1, 1], 0)) .leaf)
             421 (1, ([1, 1, 1], 1))
             (.node .leaf 422 (1, ([1, 1, 1], 2)) .leaf))))
    428 (3, ([1, 1, 1], 0))
    (.node
       (.node
          (.node
             (.node
                (.node .leaf 429 (3, ([1, 1, 1], 1)) .leaf)
                430 (3, ([1, 1, 1], 2))
                .leaf)
             431 (3, ([1, 1, 1], 3))
             (.node .leaf 1284 (1, ([1, 1, 1, 1], 0)) .leaf))
          1285 (1, ([1, 1, 1, 1], 1))
          (.node
             (.node .leaf 1286 (1, ([1, 1, 1, 1], 2)) .leaf)
             1292 (3, ([1, 1, 1, 1], 0))
             (.node .leaf 1293 (3, ([1, 1, 1, 1], 1)) .leaf)))
       1294 (3, ([1, 1, 1, 1], 2))
       (.node
          (.node
             (.node
                (.node .leaf 1295 (3, ([1, 1, 1, 1], 3)) .leaf)
                3876 (1, ([1, 1, 1, 1, 1], 0))
                .leaf)
             3877 (1, ([1, 1, 1, 1, 1], 1))
             (.node .leaf 3878 (1, ([1, 1, 1, 1, 1], 2)) .leaf))
          3884 (3, ([1, 1, 1, 1, 1], 0))
          (.node
             (.node .leaf 3885 (3, ([1, 1, 1, 1, 1], 1)) .leaf)
             3886 (3, ([1, 1, 1, 1, 1], 2))
             (.node .leaf 3887 (3, ([1, 1, 1, 1, 1], 3)) .leaf))))
  nodes := .node
    (.node
       (.node .leaf 7 (1, ([], 3), 3, 0) .leaf)
       423 (1, ([1, 1, 1], 3), 2, 0)
       .leaf)
    1287 (1, ([1, 1, 1, 1], 3), 1, 0)
    (.node .leaf 3879 (1, ([1, 1, 1, 1, 1], 3), 0, 0) .leaf)

theorem m5_check : Extent.check m5 m5_cert = true := by decide +kernel

theorem m5_decided : MachineDecidedBy m5 (Extent.decide m5 m5_cert m5_check) :=
  Extent.decided m5_check

/-- Standard-format TM (4, 2): `---0LB_1LC1LB_1RD0RA_1RB0RC` -/
def m6 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | _, _ => .halt

def m6_cert : Extent.Cert 4 2 where
  mirror := false
  K := 3
  cap := 4
  fuel := 5
  esc := []
  tcs := []
  bfuel := 4
  B := 31
  dfa := ⟨[[0, 1], [1, 1]]⟩
  tl := [1]
  wt := [[0, 1], [0, 1]]
  wv := true
  scale := 3
  table := .node
    (.node
       (.node
          (.node
             (.node .leaf 2 (1, ([], 0), (.node .leaf 303 ((some (2, ([0, 1], 0), 2)), some 0) .leaf)) .leaf)
             3 (1, ([], 1), (.node (.node (.node (.node .leaf 306 ((some (2, ([0, 1], 1), 0)), some 0) .leaf) 666 ((some (2, ([0, 1, 0], 1), 0)), none) (.node .leaf 668 ((some (2, ([0, 1, 0], 1), 2)), none) .leaf)) 670 ((some (2, ([0, 1, 0], 1), 4)), none) (.node (.node .leaf 696 ((some (1, ([1, 1, 0], 1), 0)), some (-1)) .leaf) 698 ((some (1, ([1, 1, 0], 1), 2)), some (-1)) (.node .leaf 883 ((some (0, ([0, 0, 1], 0), 2)), some (-1)) .leaf))) 886 ((some (0, ([0, 0, 1], 1), 0)), none) (.node (.node (.node .leaf 888 ((some (0, ([0, 0, 1], 1), 2)), none) .leaf) 890 ((some (0, ([0, 0, 1], 1), 4)), none) (.node .leaf 953 ((some (3, ([1, 0, 1], 0), 2)), some (-1)) .leaf)) 956 ((some (3, ([1, 0, 1], 1), 0)), none) (.node (.node .leaf 958 ((some (3, ([1, 0, 1], 1), 2)), none) .leaf) 960 ((some (3, ([1, 0, 1], 1), 4)), none) .leaf))))
             (.node .leaf 4 (2, ([], 0), (.node .leaf 112 ((some (3, ([1], 0), 1)), some 0) .leaf)) .leaf))
          5 (2, ([], 1), (.node (.node .leaf 1 ((some (0, ([], 0), 0)), some (-1)) .leaf) 46 ((some (0, ([0], 1), 0)), some (-1)) (.node .leaf 116 ((some (3, ([1], 1), 0)), some 0) .leaf)))
          (.node
             (.node .leaf 11 (1, ([0], 1), (.node (.node (.node .leaf 306 ((some (2, ([0, 1], 1), 0)), some 0) .leaf) 696 ((some (1, ([1, 1, 0], 1), 0)), some (-1)) .leaf) 698 ((some (1, ([1, 1, 0], 1), 2)), some (-1)) (.node (.node .leaf 953 ((some (3, ([1, 0, 1], 0), 2)), some (-1)) .leaf) 956 ((some (3, ([1, 0, 1], 1), 0)), some (-1)) .leaf))) .leaf)
             13 (2, ([0], 1), (.node .leaf 116 ((some (3, ([1], 1), 0)), some 0) .leaf))
             .leaf))
       18 (1, ([1], 0), (.node .leaf 883 ((some (0, ([0, 0, 1], 0), 2)), some 0) .leaf))
       (.node
          (.node
             (.node .leaf 19 (1, ([1], 1), (.node (.node (.node (.node .leaf 666 ((some (2, ([0, 1, 0], 1), 0)), none) .leaf) 668 ((some (2, ([0, 1, 0], 1), 2)), none) .leaf) 670 ((some (2, ([0, 1, 0], 1), 4)), none) (.node .leaf 886 ((some (0, ([0, 0, 1], 1), 0)), none) .leaf)) 888 ((some (0, ([0, 0, 1], 1), 2)), none) (.node (.node (.node .leaf 890 ((some (0, ([0, 0, 1], 1), 4)), none) .leaf) 956 ((some (3, ([1, 0, 1], 1), 0)), none) .leaf) 958 ((some (3, ([1, 0, 1], 1), 2)), none) (.node .leaf 960 ((some (3, ([1, 0, 1], 1), 4)), none) .leaf)))) .leaf)
             20 (2, ([1], 0), (.node .leaf 1 ((some (0, ([], 0), 0)), some 0) .leaf))
             (.node .leaf 21 (2, ([1], 1), (.node .leaf 46 ((some (0, ([0], 1), 0)), some 0) .leaf)) .leaf))
          35 (1, ([0, 0], 1), (.node .leaf 306 ((some (2, ([0, 1], 1), 0)), some 0) .leaf))
          (.node
             (.node .leaf 37 (2, ([0, 0], 1), (.node .leaf 236 ((some (3, ([1, 0], 1), 0)), some 0) .leaf)) .leaf)
             43 (1, ([1, 0], 1), (.node (.node (.node (.node .leaf 666 ((some (2, ([0, 1, 0], 1), 0)), none) .leaf) 668 ((some (2, ([0, 1, 0], 1), 2)), none) .leaf) 670 ((some (2, ([0, 1, 0], 1), 4)), none) (.node .leaf 886 ((some (0, ([0, 0, 1], 1), 0)), none) .leaf)) 888 ((some (0, ([0, 0, 1], 1), 2)), none) (.node (.node (.node .leaf 890 ((some (0, ([0, 0, 1], 1), 4)), none) .leaf) 956 ((some (3, ([1, 0, 1], 1), 0)), none) .leaf) 958 ((some (3, ([1, 0, 1], 1), 2)), none) (.node .leaf 960 ((some (3, ([1, 0, 1], 1), 4)), none) .leaf))))
             .leaf)))
    45 (2, ([1, 0], 1), (.node .leaf 166 ((some (0, ([0, 0], 1), 0)), some 0) .leaf))
    (.node
       (.node
          (.node
             (.node .leaf 58 (1, ([0, 1], 0), (.node .leaf 952 ((some (3, ([1, 0, 1], 0), 1)), some 0) .leaf)) .leaf)
             59 (1, ([0, 1], 1), (.node (.node .leaf 696 ((some (1, ([1, 1, 0], 1), 0)), some 0) .leaf) 698 ((some (1, ([1, 1, 0], 1), 2)), some 0) (.node .leaf 956 ((some (3, ([1, 0, 1], 1), 0)), some 0) .leaf)))
             (.node .leaf 60 (2, ([0, 1], 0), (.node .leaf 351 ((some (3, ([1, 1], 0), 0)), some 0) .leaf)) .leaf))
          61 (2, ([0, 1], 1), (.node .leaf 356 ((some (3, ([1, 1], 1), 0)), some 0) .leaf))
          (.node
             (.node .leaf 66 (1, ([1, 1], 0), (.node .leaf 958 ((some (3, ([1, 0, 1], 1), 2)), some 1) .leaf)) .leaf)
             67 (1, ([1, 1], 1), (.node (.node (.node (.node .leaf 666 ((some (2, ([0, 1, 0], 1), 0)), none) .leaf) 668 ((some (2, ([0, 1, 0], 1), 2)), none) .leaf) 670 ((some (2, ([0, 1, 0], 1), 4)), none) (.node .leaf 886 ((some (0, ([0, 0, 1], 1), 0)), none) .leaf)) 888 ((some (0, ([0, 0, 1], 1), 2)), none) (.node (.node (.node .leaf 890 ((some (0, ([0, 0, 1], 1), 4)), none) .leaf) 956 ((some (3, ([1, 0, 1], 1), 0)), none) .leaf) 958 ((some (3, ([1, 0, 1], 1), 2)), none) (.node .leaf 960 ((some (3, ([1, 0, 1], 1), 4)), none) .leaf))))
             .leaf))
       68 (2, ([1, 1], 0), (.node .leaf 281 ((some (0, ([0, 1], 0), 0)), some 0) .leaf))
       (.node
          (.node
             (.node .leaf 69 (2, ([1, 1], 1), (.node .leaf 286 ((some (0, ([0, 1], 1), 0)), some 0) .leaf)) .leaf)
             131 (1, ([0, 1, 0], 1), (.node .leaf 956 ((some (3, ([1, 0, 1], 1), 0)), some 0) .leaf))
             (.node .leaf 139 (1, ([1, 1, 0], 1), (.node (.node (.node (.node .leaf 666 ((some (2, ([0, 1, 0], 1), 0)), none) .leaf) 668 ((some (2, ([0, 1, 0], 1), 2)), none) .leaf) 670 ((some (2, ([0, 1, 0], 1), 4)), none) (.node .leaf 886 ((some (0, ([0, 0, 1], 1), 0)), none) .leaf)) 888 ((some (0, ([0, 0, 1], 1), 2)), none) (.node (.node (.node .leaf 890 ((some (0, ([0, 0, 1], 1), 4)), none) .leaf) 956 ((some (3, ([1, 0, 1], 1), 0)), none) .leaf) 958 ((some (3, ([1, 0, 1], 1), 2)), none) (.node .leaf 960 ((some (3, ([1, 0, 1], 1), 4)), none) .leaf)))) .leaf))
          141 (2, ([1, 1, 0], 1), (.node .leaf 646 ((some (0, ([0, 1, 0], 1), 0)), some 0) .leaf))
          (.node
             (.node .leaf 178 (1, ([0, 0, 1], 0), (.node .leaf 1021 ((some (2, ([0, 1, 1], 0), 0)), some 0) .leaf)) .leaf)
             179 (1, ([0, 0, 1], 1), (.node .leaf 1026 ((some (2, ([0, 1, 1], 1), 0)), some 0) .leaf))
             .leaf)))
  pot := .node
    (.node .leaf 187 (1, ([1, 0, 1], 1), 32) .leaf)
    203 (1, ([0, 1, 1], 1), 32)
    .leaf
  rk := .node
    (.node .leaf 139 (1, ([1, 1, 0], 1), 1) .leaf)
    187 (1, ([1, 0, 1], 1), 1)
    (.node .leaf 211 (1, ([1, 1, 1], 1), 1) .leaf)
  glider := .node
    (.node
       (.node
          (.node
             (.node .leaf 2 (1, ([], 0)) .leaf)
             3 (1, ([], 1))
             .leaf)
          4 (2, ([], 0))
          (.node .leaf 5 (2, ([], 1)) .leaf))
       6 (3, ([], 0))
       (.node
          (.node .leaf 7 (3, ([], 1)) .leaf)
          18 (1, ([1], 0))
          (.node .leaf 19 (1, ([1], 1)) .leaf)))
    22 (3, ([1], 0))
    (.node
       (.node
          (.node
             (.node .leaf 23 (3, ([1], 1)) .leaf)
             60 (2, ([0, 1], 0))
             .leaf)
          61 (2, ([0, 1], 1))
          (.node .leaf 66 (1, ([1, 1], 0)) .leaf))
       67 (1, ([1, 1], 1))
       (.node
          (.node .leaf 139 (1, ([1, 1, 0], 1)) .leaf)
          190 (3, ([1, 0, 1], 0))
          (.node .leaf 191 (3, ([1, 0, 1], 1)) .leaf)))
  nodes := .node
    (.node .leaf 0 (0, ([], 0), 1, 0) .leaf)
    1 (0, ([], 1), 0, 0)
    .leaf

theorem m6_check : Extent.check m6 m6_cert = true := by decide +kernel

theorem m6_decided : MachineDecidedBy m6 (Extent.decide m6 m6_cert m6_check) :=
  Extent.decided m6_check

end Decidability.ExtentSamples
