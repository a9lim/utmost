import Utmost.Walk

/-!
# The walk family on eight machines

`Utmost.Walk` decides a machine whose visits to one side end, whose run
walks to the other, and whose walk over blanks a prefix abstraction takes
to a halt, an escape or a glider (`decidability/targets/4x2-walk.md`). The
certificates are what `decidability/docket4x2/walkcert.py` emits, and the
checks run in the kernel. No frontier cell rests on this file.

- `m0` is zigzag 6, which `Decidability.M4N2.Docket.Zigzag6` decides by
  hand: one tail, the blank word, and `K = 7`.
- `m1` to `m4` are core machines of `(4, 2)` that no route accepts, no Rust
  certificate settles and no passing trail takes
  (`decidability/data/4x2-walk-pass.tsv`). `m1` has 28 tails and an empty
  glider: every walk over blanks halts or escapes. `m2` has its visits on
  the right (`mirror`) and two states that escape. `m3` is mirrored, with
  escapes and `K = 11`. `m4` is mirrored with 56 tails and `K = 11`.
- `m5` and `m6` are among the 350 that need the cell processes read
  through the table (`Walk.procOK`; `decidability/data/4x2-walkref-pass.tsv`,
  `decidability/targets/4x2-remaining.md`): with a sub-visit allowed to come
  back in any state a move to the right enters, their cell processes have a
  cycle. `m6` is mirrored, `K = 11`, and its cell processes are the deepest
  of the 350 (five sub-visits).
- `m7` is among the 116 more that need translated cyclers as escapes
  (`Walk.Cert.tcs`): visits on some of its tails never come back, and run
  deeper for ever in a cycle of a few steps with 8 cells behind the head.

`lake build WalkBatch` checks all 1,435 machines of the two pass lists the
same way; its modules are emitted, not committed (`WalkBatch.lean`).
-/

set_option maxRecDepth 100000

namespace Decidability.WalkSamples

open Utmost

/-- Standard-format TM (4, 2): `---0LB_1LC1RD_1LA1LC_1RB0RB` -/
def m0 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

def m0_cert : Walk.Cert 4 2 where
  mirror := false
  K := 7
  esc := []
  tcs := []
  bfuel := 4
  tails := [[]]
  table := .node
    (.node
       (.node
          (.node
             (.node
                (.node
                   (.node .leaf 0 (0, [], (.node (.node (.node (.node .leaf 0 none .leaf) 34 (some (1, [1, 1])) .leaf) 966 (some (1, [0, 1, 1, 1, 1])) (.node (.node .leaf 2878 (some (1, [1, 1, 0, 1, 1, 1])) .leaf) 5470 (some (1, [1, 1, 0, 1, 0, 1, 0])) .leaf)) 5502 (some (1, [0, 1, 1, 1, 0, 1, 0])) (.node (.node (.node .leaf 5790 (some (1, [0, 1, 0, 1, 1, 1, 0])) .leaf) 5794 (some (1, [1, 1, 0, 1, 1, 1, 0])) .leaf) 7770 (some (1, [0, 1, 1, 1, 1, 0, 1])) (.node (.node .leaf 8386 (some (1, [1, 1, 0, 1, 0, 1, 1])) .leaf) 8418 (some (1, [0, 1, 1, 1, 0, 1, 1])) .leaf)))) .leaf)
                   1 (1, [], (.node (.node (.node (.node .leaf 0 none .leaf) 12 (some (3, [1])) (.node .leaf 318 (some (1, [0, 1, 1, 1])) .leaf)) 960 (some (3, [1, 0, 1, 1, 1])) (.node (.node .leaf 2874 (some (1, [0, 1, 0, 1, 1, 1])) .leaf) 5466 (some (1, [0, 1, 0, 1, 0, 1, 0])) (.node .leaf 5502 (some (1, [0, 1, 1, 1, 0, 1, 0])) .leaf))) 5790 (some (1, [0, 1, 0, 1, 1, 1, 0])) (.node (.node (.node .leaf 7656 (some (3, [1, 0, 1, 0, 1, 0, 1])) .leaf) 7764 (some (3, [1, 0, 1, 1, 1, 0, 1])) (.node .leaf 8382 (some (1, [0, 1, 0, 1, 0, 1, 1])) .leaf)) 8418 (some (1, [0, 1, 1, 1, 0, 1, 1])) (.node (.node .leaf 8628 (some (3, [1, 0, 1, 0, 1, 1, 1])) .leaf) 8706 (some (1, [0, 1, 0, 1, 1, 1, 1])) .leaf))))
                   .leaf)
                2 (2, [], (.node (.node (.node (.node (.node .leaf 0 none .leaf) 108 (some (3, [1, 1, 1])) .leaf) 318 (some (1, [0, 1, 1, 1])) (.node .leaf 960 (some (3, [1, 0, 1, 1, 1])) .leaf)) 2874 (some (1, [0, 1, 0, 1, 1, 1])) (.node (.node (.node .leaf 2904 (some (3, [1, 0, 1, 1, 1, 1])) .leaf) 5466 (some (1, [0, 1, 0, 1, 0, 1, 0])) .leaf) 5502 (some (1, [0, 1, 1, 1, 0, 1, 0])) (.node .leaf 5790 (some (1, [0, 1, 0, 1, 1, 1, 0])) .leaf))) 5820 (some (3, [1, 0, 1, 1, 1, 1, 0])) (.node (.node (.node (.node .leaf 7656 (some (3, [1, 0, 1, 0, 1, 0, 1])) .leaf) 7668 (some (3, [1, 1, 1, 0, 1, 0, 1])) .leaf) 7764 (some (3, [1, 0, 1, 1, 1, 0, 1])) (.node .leaf 8382 (some (1, [0, 1, 0, 1, 0, 1, 1])) .leaf)) 8418 (some (1, [0, 1, 1, 1, 0, 1, 1])) (.node (.node .leaf 8628 (some (3, [1, 0, 1, 0, 1, 1, 1])) .leaf) 8640 (some (3, [1, 1, 1, 0, 1, 1, 1])) (.node .leaf 8706 (some (1, [0, 1, 0, 1, 1, 1, 1])) .leaf)))))
                (.node .leaf 5 (1, [0], (.node (.node (.node (.node .leaf 0 none .leaf) 318 (some (1, [0, 1, 1, 1])) (.node .leaf 960 (some (3, [1, 0, 1, 1, 1])) .leaf)) 2874 (some (1, [0, 1, 0, 1, 1, 1])) (.node (.node .leaf 5466 (some (1, [0, 1, 0, 1, 0, 1, 0])) .leaf) 5502 (some (1, [0, 1, 1, 1, 0, 1, 0])) .leaf)) 5790 (some (1, [0, 1, 0, 1, 1, 1, 0])) (.node (.node (.node .leaf 7656 (some (3, [1, 0, 1, 0, 1, 0, 1])) .leaf) 7764 (some (3, [1, 0, 1, 1, 1, 0, 1])) (.node .leaf 8382 (some (1, [0, 1, 0, 1, 0, 1, 1])) .leaf)) 8418 (some (1, [0, 1, 1, 1, 0, 1, 1])) (.node (.node .leaf 8628 (some (3, [1, 0, 1, 0, 1, 1, 1])) .leaf) 8706 (some (1, [0, 1, 0, 1, 1, 1, 1])) .leaf)))) .leaf))
             6 (2, [0], (.node (.node (.node (.node .leaf 0 none .leaf) 108 (some (3, [1, 1, 1])) .leaf) 2904 (some (3, [1, 0, 1, 1, 1, 1])) (.node .leaf 5820 (some (3, [1, 0, 1, 1, 1, 1, 0])) .leaf)) 7668 (some (3, [1, 1, 1, 0, 1, 0, 1])) (.node (.node .leaf 7764 (some (3, [1, 0, 1, 1, 1, 0, 1])) .leaf) 8628 (some (3, [1, 0, 1, 0, 1, 1, 1])) (.node .leaf 8640 (some (3, [1, 1, 1, 0, 1, 1, 1])) .leaf))))
             (.node
                (.node
                   (.node .leaf 9 (1, [1], (.node .leaf 12 (some (3, [1])) .leaf)) .leaf)
                   10 (2, [1], (.node (.node (.node (.node .leaf 0 none .leaf) 318 (some (1, [0, 1, 1, 1])) (.node .leaf 960 (some (3, [1, 0, 1, 1, 1])) .leaf)) 2874 (some (1, [0, 1, 0, 1, 1, 1])) (.node (.node .leaf 5466 (some (1, [0, 1, 0, 1, 0, 1, 0])) .leaf) 5502 (some (1, [0, 1, 1, 1, 0, 1, 0])) .leaf)) 5790 (some (1, [0, 1, 0, 1, 1, 1, 0])) (.node (.node (.node .leaf 7656 (some (3, [1, 0, 1, 0, 1, 0, 1])) .leaf) 7764 (some (3, [1, 0, 1, 1, 1, 0, 1])) (.node .leaf 8382 (some (1, [0, 1, 0, 1, 0, 1, 1])) .leaf)) 8418 (some (1, [0, 1, 1, 1, 0, 1, 1])) (.node (.node .leaf 8628 (some (3, [1, 0, 1, 0, 1, 1, 1])) .leaf) 8706 (some (1, [0, 1, 0, 1, 1, 1, 1])) .leaf))))
                   .leaf)
                20 (0, [1, 0], (.node (.node (.node (.node .leaf 0 none .leaf) 966 (some (1, [0, 1, 1, 1, 1])) .leaf) 2878 (some (1, [1, 1, 0, 1, 1, 1])) (.node (.node .leaf 5470 (some (1, [1, 1, 0, 1, 0, 1, 0])) .leaf) 5502 (some (1, [0, 1, 1, 1, 0, 1, 0])) .leaf)) 5790 (some (1, [0, 1, 0, 1, 1, 1, 0])) (.node (.node (.node .leaf 5794 (some (1, [1, 1, 0, 1, 1, 1, 0])) .leaf) 7770 (some (1, [0, 1, 1, 1, 1, 0, 1])) .leaf) 8386 (some (1, [1, 1, 0, 1, 0, 1, 1])) (.node .leaf 8418 (some (1, [0, 1, 1, 1, 0, 1, 1])) .leaf))))
                (.node .leaf 22 (2, [1, 0], (.node (.node (.node .leaf 0 none .leaf) 318 (some (1, [0, 1, 1, 1])) (.node .leaf 5502 (some (1, [0, 1, 1, 1, 0, 1, 0])) .leaf)) 5790 (some (1, [0, 1, 0, 1, 1, 1, 0])) (.node (.node .leaf 8382 (some (1, [0, 1, 0, 1, 0, 1, 1])) .leaf) 8418 (some (1, [0, 1, 1, 1, 0, 1, 1])) (.node .leaf 8706 (some (1, [0, 1, 0, 1, 1, 1, 1])) .leaf)))) .leaf)))
          32 (0, [1, 1], (.node .leaf 34 (some (1, [1, 1])) .leaf))
          (.node
             (.node
                (.node
                   (.node .leaf 33 (1, [1, 1], (.node .leaf 36 (some (3, [1, 1])) .leaf)) .leaf)
                   34 (2, [1, 1], (.node (.node (.node (.node .leaf 0 none .leaf) 960 (some (3, [1, 0, 1, 1, 1])) .leaf) 2874 (some (1, [0, 1, 0, 1, 1, 1])) (.node .leaf 5466 (some (1, [0, 1, 0, 1, 0, 1, 0])) .leaf)) 5790 (some (1, [0, 1, 0, 1, 1, 1, 0])) (.node (.node (.node .leaf 7656 (some (3, [1, 0, 1, 0, 1, 0, 1])) .leaf) 7764 (some (3, [1, 0, 1, 1, 1, 0, 1])) .leaf) 8382 (some (1, [0, 1, 0, 1, 0, 1, 1])) (.node .leaf 8628 (some (3, [1, 0, 1, 0, 1, 1, 1])) .leaf))))
                   .leaf)
                65 (1, [0, 1, 0], (.node (.node (.node .leaf 0 none .leaf) 960 (some (3, [1, 0, 1, 1, 1])) .leaf) 7656 (some (3, [1, 0, 1, 0, 1, 0, 1])) (.node (.node .leaf 7764 (some (3, [1, 0, 1, 1, 1, 0, 1])) .leaf) 8628 (some (3, [1, 0, 1, 0, 1, 1, 1])) .leaf)))
                (.node .leaf 66 (2, [0, 1, 0], (.node (.node (.node .leaf 0 none .leaf) 2904 (some (3, [1, 0, 1, 1, 1, 1])) (.node .leaf 5820 (some (3, [1, 0, 1, 1, 1, 1, 0])) .leaf)) 7668 (some (3, [1, 1, 1, 0, 1, 0, 1])) (.node (.node .leaf 7764 (some (3, [1, 0, 1, 1, 1, 0, 1])) .leaf) 8628 (some (3, [1, 0, 1, 0, 1, 1, 1])) (.node .leaf 8640 (some (3, [1, 1, 1, 0, 1, 1, 1])) .leaf)))) .leaf))
             69 (1, [1, 1, 0], (.node .leaf 72 (some (3, [1, 1, 0])) .leaf))
             (.node
                (.node .leaf 70 (2, [1, 1, 0], (.node (.node (.node .leaf 0 none .leaf) 960 (some (3, [1, 0, 1, 1, 1])) .leaf) 7656 (some (3, [1, 0, 1, 0, 1, 0, 1])) (.node (.node .leaf 7764 (some (3, [1, 0, 1, 1, 1, 0, 1])) .leaf) 8628 (some (3, [1, 0, 1, 0, 1, 1, 1])) .leaf))) .leaf)
                101 (1, [0, 1, 1], (.node (.node (.node .leaf 0 none .leaf) 2874 (some (1, [0, 1, 0, 1, 1, 1])) (.node .leaf 5466 (some (1, [0, 1, 0, 1, 0, 1, 0])) .leaf)) 5790 (some (1, [0, 1, 0, 1, 1, 1, 0])) (.node (.node .leaf 7656 (some (3, [1, 0, 1, 0, 1, 0, 1])) .leaf) 8382 (some (1, [0, 1, 0, 1, 0, 1, 1])) (.node .leaf 8628 (some (3, [1, 0, 1, 0, 1, 1, 1])) .leaf))))
                (.node .leaf 102 (2, [0, 1, 1], (.node .leaf 108 (some (3, [1, 1, 1])) .leaf)) .leaf))))
       104 (0, [1, 1, 1], (.node .leaf 106 (some (1, [1, 1, 1])) .leaf))
       (.node
          (.node
             (.node
                (.node
                   (.node .leaf 105 (1, [1, 1, 1], (.node .leaf 108 (some (3, [1, 1, 1])) .leaf)) .leaf)
                   106 (2, [1, 1, 1], (.node (.node (.node .leaf 0 none .leaf) 2874 (some (1, [0, 1, 0, 1, 1, 1])) (.node .leaf 5466 (some (1, [0, 1, 0, 1, 0, 1, 0])) .leaf)) 5790 (some (1, [0, 1, 0, 1, 1, 1, 0])) (.node (.node .leaf 7656 (some (3, [1, 0, 1, 0, 1, 0, 1])) .leaf) 8382 (some (1, [0, 1, 0, 1, 0, 1, 1])) (.node .leaf 8628 (some (3, [1, 0, 1, 0, 1, 1, 1])) .leaf))))
                   .leaf)
                200 (0, [1, 0, 1, 0], (.node (.node (.node .leaf 0 none .leaf) 2878 (some (1, [1, 1, 0, 1, 1, 1])) .leaf) 5470 (some (1, [1, 1, 0, 1, 0, 1, 0])) (.node (.node .leaf 5794 (some (1, [1, 1, 0, 1, 1, 1, 0])) .leaf) 8386 (some (1, [1, 1, 0, 1, 0, 1, 1])) .leaf)))
                (.node .leaf 202 (2, [1, 0, 1, 0], (.node (.node (.node .leaf 0 none .leaf) 5502 (some (1, [0, 1, 1, 1, 0, 1, 0])) (.node .leaf 5790 (some (1, [0, 1, 0, 1, 1, 1, 0])) .leaf)) 8382 (some (1, [0, 1, 0, 1, 0, 1, 1])) (.node (.node .leaf 8418 (some (1, [0, 1, 1, 1, 0, 1, 1])) .leaf) 8706 (some (1, [0, 1, 0, 1, 1, 1, 1])) .leaf))) .leaf))
             212 (0, [1, 1, 1, 0], (.node .leaf 214 (some (1, [1, 1, 1, 0])) .leaf))
             (.node
                (.node
                   (.node .leaf 214 (2, [1, 1, 1, 0], (.node (.node (.node .leaf 0 none .leaf) 2874 (some (1, [0, 1, 0, 1, 1, 1])) .leaf) 5466 (some (1, [0, 1, 0, 1, 0, 1, 0])) (.node (.node .leaf 5790 (some (1, [0, 1, 0, 1, 1, 1, 0])) .leaf) 8382 (some (1, [0, 1, 0, 1, 0, 1, 1])) .leaf))) .leaf)
                   308 (0, [1, 0, 1, 1], (.node (.node (.node .leaf 0 none .leaf) 5470 (some (1, [1, 1, 0, 1, 0, 1, 0])) (.node .leaf 5502 (some (1, [0, 1, 1, 1, 0, 1, 0])) .leaf)) 5790 (some (1, [0, 1, 0, 1, 1, 1, 0])) (.node (.node .leaf 8386 (some (1, [1, 1, 0, 1, 0, 1, 1])) .leaf) 8418 (some (1, [0, 1, 1, 1, 0, 1, 1])) .leaf)))
                   .leaf)
                310 (2, [1, 0, 1, 1], (.node .leaf 318 (some (1, [0, 1, 1, 1])) .leaf))
                (.node .leaf 317 (1, [0, 1, 1, 1], (.node (.node (.node .leaf 0 none .leaf) 5466 (some (1, [0, 1, 0, 1, 0, 1, 0])) .leaf) 7656 (some (3, [1, 0, 1, 0, 1, 0, 1])) (.node (.node .leaf 8382 (some (1, [0, 1, 0, 1, 0, 1, 1])) .leaf) 8628 (some (3, [1, 0, 1, 0, 1, 1, 1])) .leaf))) .leaf)))
          318 (2, [0, 1, 1, 1], (.node .leaf 324 (some (3, [1, 1, 1, 1])) .leaf))
          (.node
             (.node
                (.node
                   (.node .leaf 320 (0, [1, 1, 1, 1], (.node .leaf 322 (some (1, [1, 1, 1, 1])) .leaf)) .leaf)
                   321 (1, [1, 1, 1, 1], (.node .leaf 324 (some (3, [1, 1, 1, 1])) .leaf))
                   .leaf)
                322 (2, [1, 1, 1, 1], (.node (.node (.node .leaf 0 none .leaf) 5466 (some (1, [0, 1, 0, 1, 0, 1, 0])) .leaf) 7656 (some (3, [1, 0, 1, 0, 1, 0, 1])) (.node (.node .leaf 8382 (some (1, [0, 1, 0, 1, 0, 1, 1])) .leaf) 8628 (some (3, [1, 0, 1, 0, 1, 1, 1])) .leaf)))
                (.node .leaf 605 (1, [0, 1, 0, 1, 0], (.node (.node (.node .leaf 0 none .leaf) 7656 (some (3, [1, 0, 1, 0, 1, 0, 1])) .leaf) 7764 (some (3, [1, 0, 1, 1, 1, 0, 1])) (.node .leaf 8628 (some (3, [1, 0, 1, 0, 1, 1, 1])) .leaf))) .leaf))
             606 (2, [0, 1, 0, 1, 0], (.node (.node .leaf 0 none .leaf) 7668 (some (3, [1, 1, 1, 0, 1, 0, 1])) (.node .leaf 8640 (some (3, [1, 1, 1, 0, 1, 1, 1])) .leaf)))
             (.node
                (.node .leaf 609 (1, [1, 1, 0, 1, 0], (.node .leaf 612 (some (3, [1, 1, 0, 1, 0])) .leaf)) .leaf)
                641 (1, [0, 1, 1, 1, 0], (.node (.node .leaf 0 none .leaf) 7656 (some (3, [1, 0, 1, 0, 1, 0, 1])) (.node .leaf 8628 (some (3, [1, 0, 1, 0, 1, 1, 1])) .leaf)))
                (.node .leaf 642 (2, [0, 1, 1, 1, 0], (.node .leaf 648 (some (3, [1, 1, 1, 1, 0])) .leaf)) .leaf)))))
    645 (1, [1, 1, 1, 1, 0], (.node .leaf 648 (some (3, [1, 1, 1, 1, 0])) .leaf))
    (.node
       (.node
          (.node
             (.node
                (.node
                   (.node .leaf 861 (1, [1, 1, 1, 0, 1], (.node .leaf 864 (some (3, [1, 1, 1, 0, 1])) .leaf)) .leaf)
                   929 (1, [0, 1, 0, 1, 1], (.node .leaf 960 (some (3, [1, 0, 1, 1, 1])) .leaf))
                   .leaf)
                930 (2, [0, 1, 0, 1, 1], (.node (.node (.node .leaf 0 none .leaf) 7668 (some (3, [1, 1, 1, 0, 1, 0, 1])) .leaf) 7764 (some (3, [1, 0, 1, 1, 1, 0, 1])) (.node .leaf 8628 (some (3, [1, 0, 1, 0, 1, 1, 1])) .leaf)))
                (.node .leaf 933 (1, [1, 1, 0, 1, 1], (.node .leaf 936 (some (3, [1, 1, 0, 1, 1])) .leaf)) .leaf))
             956 (0, [1, 0, 1, 1, 1], (.node (.node (.node .leaf 0 none .leaf) 5470 (some (1, [1, 1, 0, 1, 0, 1, 0])) .leaf) 5502 (some (1, [0, 1, 1, 1, 0, 1, 0])) (.node (.node .leaf 8386 (some (1, [1, 1, 0, 1, 0, 1, 1])) .leaf) 8418 (some (1, [0, 1, 1, 1, 0, 1, 1])) .leaf)))
             (.node
                (.node
                   (.node .leaf 958 (2, [1, 0, 1, 1, 1], (.node .leaf 966 (some (1, [0, 1, 1, 1, 1])) .leaf)) .leaf)
                   965 (1, [0, 1, 1, 1, 1], (.node (.node (.node .leaf 0 none .leaf) 5466 (some (1, [0, 1, 0, 1, 0, 1, 0])) .leaf) 7656 (some (3, [1, 0, 1, 0, 1, 0, 1])) (.node .leaf 8382 (some (1, [0, 1, 0, 1, 0, 1, 1])) .leaf)))
                   .leaf)
                966 (2, [0, 1, 1, 1, 1], (.node .leaf 972 (some (3, [1, 1, 1, 1, 1])) .leaf))
                (.node .leaf 968 (0, [1, 1, 1, 1, 1], (.node .leaf 970 (some (1, [1, 1, 1, 1, 1])) .leaf)) .leaf)))
          969 (1, [1, 1, 1, 1, 1], (.node .leaf 972 (some (3, [1, 1, 1, 1, 1])) .leaf))
          (.node
             (.node
                (.node
                   (.node .leaf 1820 (0, [1, 0, 1, 0, 1, 0], (.node (.node (.node .leaf 0 none .leaf) 5470 (some (1, [1, 1, 0, 1, 0, 1, 0])) .leaf) 5794 (some (1, [1, 1, 0, 1, 1, 1, 0])) (.node .leaf 8386 (some (1, [1, 1, 0, 1, 0, 1, 1])) .leaf))) .leaf)
                   1822 (2, [1, 0, 1, 0, 1, 0], (.node (.node .leaf 0 none .leaf) 5502 (some (1, [0, 1, 1, 1, 0, 1, 0])) (.node .leaf 8418 (some (1, [0, 1, 1, 1, 0, 1, 1])) .leaf)))
                   .leaf)
                1832 (0, [1, 1, 1, 0, 1, 0], (.node .leaf 1834 (some (1, [1, 1, 1, 0, 1, 0])) .leaf))
                (.node .leaf 1928 (0, [1, 0, 1, 1, 1, 0], (.node (.node .leaf 0 none .leaf) 5470 (some (1, [1, 1, 0, 1, 0, 1, 0])) (.node .leaf 8386 (some (1, [1, 1, 0, 1, 0, 1, 1])) .leaf))) .leaf))
             1930 (2, [1, 0, 1, 1, 1, 0], (.node .leaf 1938 (some (1, [0, 1, 1, 1, 1, 0])) .leaf))
             (.node
                (.node .leaf 1940 (0, [1, 1, 1, 1, 1, 0], (.node .leaf 1942 (some (1, [1, 1, 1, 1, 1, 0])) .leaf)) .leaf)
                2588 (0, [1, 1, 1, 1, 0, 1], (.node .leaf 2590 (some (1, [1, 1, 1, 1, 0, 1])) .leaf))
                (.node .leaf 2792 (0, [1, 0, 1, 0, 1, 1], (.node .leaf 2878 (some (1, [1, 1, 0, 1, 1, 1])) .leaf)) .leaf))))
       2794 (2, [1, 0, 1, 0, 1, 1], (.node (.node (.node .leaf 0 none .leaf) 5502 (some (1, [0, 1, 1, 1, 0, 1, 0])) .leaf) 5790 (some (1, [0, 1, 0, 1, 1, 1, 0])) (.node .leaf 8382 (some (1, [0, 1, 0, 1, 0, 1, 1])) .leaf)))
       (.node
          (.node
             (.node
                (.node
                   (.node .leaf 2804 (0, [1, 1, 1, 0, 1, 1], (.node .leaf 2806 (some (1, [1, 1, 1, 0, 1, 1])) .leaf)) .leaf)
                   2874 (2, [0, 1, 0, 1, 1, 1], (.node (.node .leaf 0 none .leaf) 7668 (some (3, [1, 1, 1, 0, 1, 0, 1])) (.node .leaf 7764 (some (3, [1, 0, 1, 1, 1, 0, 1])) .leaf)))
                   .leaf)
                2878 (2, [1, 1, 0, 1, 1, 1], (.node .leaf 2904 (some (3, [1, 0, 1, 1, 1, 1])) .leaf))
                (.node .leaf 2900 (0, [1, 0, 1, 1, 1, 1], (.node (.node (.node .leaf 0 none .leaf) 5470 (some (1, [1, 1, 0, 1, 0, 1, 0])) .leaf) 5502 (some (1, [0, 1, 1, 1, 0, 1, 0])) (.node .leaf 8418 (some (1, [0, 1, 1, 1, 0, 1, 1])) .leaf))) .leaf))
             2910 (2, [0, 1, 1, 1, 1, 1], (.node .leaf 2916 (some (3, [1, 1, 1, 1, 1, 1])) .leaf))
             (.node
                (.node
                   (.node .leaf 2912 (0, [1, 1, 1, 1, 1, 1], (.node .leaf 2914 (some (1, [1, 1, 1, 1, 1, 1])) .leaf)) .leaf)
                   5466 (2, [0, 1, 0, 1, 0, 1, 0], (.node (.node .leaf 0 none .leaf) 7668 (some (3, [1, 1, 1, 0, 1, 0, 1])) (.node .leaf 8640 (some (3, [1, 1, 1, 0, 1, 1, 1])) .leaf)))
                   .leaf)
                5470 (2, [1, 1, 0, 1, 0, 1, 0], (.node (.node .leaf 0 none .leaf) 7764 (some (3, [1, 0, 1, 1, 1, 0, 1])) .leaf))
                (.node .leaf 5502 (2, [0, 1, 1, 1, 0, 1, 0], (.node .leaf 5508 (some (3, [1, 1, 1, 1, 0, 1, 0])) .leaf)) .leaf)))
          5790 (2, [0, 1, 0, 1, 1, 1, 0], (.node (.node .leaf 0 none .leaf) 7668 (some (3, [1, 1, 1, 0, 1, 0, 1])) .leaf))
          (.node
             (.node
                (.node
                   (.node .leaf 5794 (2, [1, 1, 0, 1, 1, 1, 0], (.node .leaf 5820 (some (3, [1, 0, 1, 1, 1, 1, 0])) .leaf)) .leaf)
                   5826 (2, [0, 1, 1, 1, 1, 1, 0], (.node .leaf 5832 (some (3, [1, 1, 1, 1, 1, 1, 0])) .leaf))
                   .leaf)
                7770 (2, [0, 1, 1, 1, 1, 0, 1], (.node .leaf 7776 (some (3, [1, 1, 1, 1, 1, 0, 1])) .leaf))
                (.node .leaf 8382 (2, [0, 1, 0, 1, 0, 1, 1], (.node .leaf 8640 (some (3, [1, 1, 1, 0, 1, 1, 1])) .leaf)) .leaf))
             8386 (2, [1, 1, 0, 1, 0, 1, 1], (.node (.node (.node .leaf 0 none .leaf) 7656 (some (3, [1, 0, 1, 0, 1, 0, 1])) .leaf) 7764 (some (3, [1, 0, 1, 1, 1, 0, 1])) (.node .leaf 8628 (some (3, [1, 0, 1, 0, 1, 1, 1])) .leaf)))
             (.node
                (.node .leaf 8418 (2, [0, 1, 1, 1, 0, 1, 1], (.node .leaf 8424 (some (3, [1, 1, 1, 1, 0, 1, 1])) .leaf)) .leaf)
                8706 (2, [0, 1, 0, 1, 1, 1, 1], (.node (.node .leaf 0 none .leaf) 7668 (some (3, [1, 1, 1, 0, 1, 0, 1])) (.node .leaf 7764 (some (3, [1, 0, 1, 1, 1, 0, 1])) .leaf)))
                (.node .leaf 8742 (2, [0, 1, 1, 1, 1, 1, 1], (.node .leaf 8748 (some (3, [1, 1, 1, 1, 1, 1, 1])) .leaf)) .leaf)))))
  glider := .node
    (.node
       (.node
          (.node .leaf 317 (1, [0, 1, 1, 1]) .leaf)
          965 (1, [0, 1, 1, 1, 1])
          .leaf)
       2909 (1, [0, 1, 1, 1, 1, 1])
       (.node .leaf 5501 (1, [0, 1, 1, 1, 0, 1, 0]) .leaf))
    5825 (1, [0, 1, 1, 1, 1, 1, 0])
    (.node
       (.node
          (.node .leaf 7769 (1, [0, 1, 1, 1, 1, 0, 1]) .leaf)
          8381 (1, [0, 1, 0, 1, 0, 1, 1])
          .leaf)
       8417 (1, [0, 1, 1, 1, 0, 1, 1])
       (.node .leaf 8741 (1, [0, 1, 1, 1, 1, 1, 1]) .leaf))
  nodes := .node
    (.node
       (.node
          (.node .leaf 1 (1, [], 5) .leaf)
          3 (3, [], 6)
          (.node .leaf 9 (1, [1], 5) .leaf))
       959 (3, [1, 0, 1, 1, 1], 4)
       (.node
          (.node .leaf 2873 (1, [0, 1, 0, 1, 1, 1], 2) .leaf)
          2877 (1, [1, 1, 0, 1, 1, 1], 3)
          (.node .leaf 5465 (1, [0, 1, 0, 1, 0, 1, 0], 1) .leaf)))
    5469 (1, [1, 1, 0, 1, 0, 1, 0], 2)
    (.node
       (.node
          (.node .leaf 5789 (1, [0, 1, 0, 1, 1, 1, 0], 1) .leaf)
          5793 (1, [1, 1, 0, 1, 1, 1, 0], 3)
          (.node .leaf 7655 (3, [1, 0, 1, 0, 1, 0, 1], 3) .leaf))
       7763 (3, [1, 0, 1, 1, 1, 0, 1], 4)
       (.node
          (.node .leaf 8385 (1, [1, 1, 0, 1, 0, 1, 1], 2) .leaf)
          8627 (3, [1, 0, 1, 0, 1, 1, 1], 3)
          (.node .leaf 8705 (1, [0, 1, 0, 1, 1, 1, 1], 2) .leaf)))

theorem m0_check : Walk.check m0 m0_cert = true := by decide +kernel

theorem m0_decided : MachineDecidedBy m0 (Walk.decide m0 m0_cert m0_check) :=
  Walk.decided m0_check

/-- Standard-format TM (4, 2): `---0LB_0LC1LD_1LA0RD_1RC1RD` -/
def m1 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

def m1_cert : Walk.Cert 4 2 where
  mirror := false
  K := 7
  esc := []
  tcs := []
  bfuel := 24
  tails := [[], [1], [0, 1], [1, 1], [0, 0, 1], [0, 1, 1], [1, 0, 1], [1, 1, 1], [0, 0, 0, 1], [0, 0, 1, 1], [0, 1, 0, 1], [0, 1, 1, 1], [1, 0, 0, 1], [1, 0, 1, 1], [1, 1, 0, 1], [1, 1, 1, 1], [0, 0, 0, 1, 1], [0, 0, 1, 0, 1], [0, 0, 1, 1, 1], [0, 1, 0, 1, 1], [0, 1, 1, 0, 1], [0, 1, 1, 1, 1], [1, 0, 0, 1, 1], [1, 0, 1, 0, 1], [1, 0, 1, 1, 1], [1, 1, 0, 1, 1], [1, 1, 1, 0, 1], [1, 1, 1, 1, 1]]
  table := .node
    (.node
       (.node
          (.node
             (.node .leaf 0 (0, [], (.node (.node .leaf 0 none .leaf) 95 (some (2, [1, 0, 1])) (.node .leaf 107 (some (2, [1, 1, 1])) .leaf))) .leaf)
             1 (1, [], (.node (.node (.node .leaf 0 none .leaf) 23 (some (2, [1, 0])) (.node .leaf 32 (some (3, [0, 1])) .leaf)) 36 (some (3, [1, 1])) (.node (.node .leaf 851 (some (2, [1, 0, 1, 0, 1])) .leaf) 959 (some (2, [1, 0, 1, 1, 1])) .leaf)))
             .leaf)
          2 (2, [], (.node (.node (.node .leaf 0 none .leaf) 8 (some (3, [0])) .leaf) 284 (some (3, [0, 1, 0, 1])) (.node .leaf 320 (some (3, [0, 1, 1, 1])) .leaf)))
          (.node
             (.node .leaf 3 (3, [], (.node (.node .leaf 11 (some (2, [1])) .leaf) 12 (some (3, [1])) .leaf)) .leaf)
             5 (1, [0], (.node (.node (.node .leaf 0 none .leaf) 23 (some (2, [1, 0])) .leaf) 851 (some (2, [1, 0, 1, 0, 1])) (.node .leaf 959 (some (2, [1, 0, 1, 1, 1])) .leaf)))
             .leaf))
       8 (0, [1], (.node (.node .leaf 0 none .leaf) 95 (some (2, [1, 0, 1])) (.node .leaf 107 (some (2, [1, 1, 1])) .leaf)))
       (.node
          (.node
             (.node .leaf 10 (2, [1], (.node .leaf 8 (some (3, [0])) .leaf)) .leaf)
             20 (0, [1, 0], (.node .leaf 0 none .leaf))
             .leaf)
          29 (1, [0, 1], (.node .leaf 23 (some (2, [1, 0])) .leaf))
          (.node
             (.node .leaf 30 (2, [0, 1], (.node (.node .leaf 0 none .leaf) 284 (some (3, [0, 1, 0, 1])) (.node .leaf 320 (some (3, [0, 1, 1, 1])) .leaf))) .leaf)
             34 (2, [1, 1], (.node .leaf 32 (some (3, [0, 1])) .leaf))
             .leaf)))
    89 (1, [0, 0, 1], (.node (.node .leaf 0 none .leaf) 851 (some (2, [1, 0, 1, 0, 1])) (.node .leaf 959 (some (2, [1, 0, 1, 1, 1])) .leaf)))
    (.node
       (.node
          (.node
             (.node .leaf 92 (0, [1, 0, 1], (.node .leaf 0 none .leaf)) .leaf)
             94 (2, [1, 0, 1], (.node .leaf 92 (some (3, [0, 0, 1])) .leaf))
             .leaf)
          101 (1, [0, 1, 1], (.node .leaf 95 (some (2, [1, 0, 1])) .leaf))
          (.node
             (.node .leaf 106 (2, [1, 1, 1], (.node .leaf 104 (some (3, [0, 1, 1])) .leaf)) .leaf)
             272 (0, [1, 0, 0, 1], (.node .leaf 0 none .leaf))
             .leaf))
       281 (1, [0, 1, 0, 1], (.node .leaf 275 (some (2, [1, 0, 0, 1])) .leaf))
       (.node
          (.node
             (.node .leaf 308 (0, [1, 0, 1, 1], (.node .leaf 0 none .leaf)) .leaf)
             317 (1, [0, 1, 1, 1], (.node .leaf 311 (some (2, [1, 0, 1, 1])) .leaf))
             .leaf)
          848 (0, [1, 0, 1, 0, 1], (.node .leaf 0 none .leaf))
          (.node .leaf 956 (0, [1, 0, 1, 1, 1], (.node .leaf 0 none .leaf)) .leaf)))
  glider := .leaf
  nodes := .node
    (.node
       (.node .leaf 2 (2, [], 3) .leaf)
       3 (3, [], 4)
       (.node .leaf 10 (2, [1], 3) .leaf))
    283 (3, [0, 1, 0, 1], 2)
    (.node
       (.node .leaf 319 (3, [0, 1, 1, 1], 2) .leaf)
       850 (2, [1, 0, 1, 0, 1], 1)
       (.node .leaf 958 (2, [1, 0, 1, 1, 1], 1) .leaf))

theorem m1_check : Walk.check m1 m1_cert = true := by decide +kernel

theorem m1_decided : MachineDecidedBy m1 (Walk.decide m1 m1_cert m1_check) :=
  Walk.decided m1_check

/-- Standard-format TM (4, 2): `---0LB_0LB1LC_1RD0LA_1RC0RD` -/
def m2 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

def m2_cert : Walk.Cert 4 2 where
  mirror := true
  K := 7
  esc := [2, 3]
  tcs := []
  bfuel := 2
  tails := [[]]
  table := .node
    (.node
       (.node
          (.node
             (.node
                (.node .leaf 2 (2, [], (.node (.node (.node (.node (.node .leaf 0 none .leaf) 5 (some (0, [0])) .leaf) 59 (some (2, [1, 0, 0])) (.node .leaf 167 (some (2, [1, 0, 0, 0])) .leaf)) 491 (some (2, [1, 0, 0, 0, 0])) (.node (.node .leaf 522 (some (1, [0, 0, 1, 0, 0])) .leaf) 1463 (some (2, [1, 0, 0, 0, 0, 0])) (.node .leaf 1494 (some (1, [0, 0, 1, 0, 0, 0])) .leaf))) 4379 (some (2, [1, 0, 0, 0, 0, 0, 0])) (.node (.node (.node (.node .leaf 4410 (some (1, [0, 0, 1, 0, 0, 0, 0])) .leaf) 4703 (some (2, [1, 0, 0, 0, 1, 0, 0])) .leaf) 4709 (some (0, [0, 1, 0, 0, 1, 0, 0])) (.node .leaf 5351 (some (2, [1, 0, 0, 0, 0, 1, 0])) .leaf)) 5382 (some (1, [0, 0, 1, 0, 0, 1, 0])) (.node (.node .leaf 7295 (some (2, [1, 0, 0, 0, 0, 0, 1])) .leaf) 7326 (some (1, [0, 0, 1, 0, 0, 0, 1])) (.node .leaf 7403 (some (2, [1, 0, 0, 1, 0, 0, 1])) .leaf))))) .leaf)
                3 (3, [], (.node (.node (.node (.node (.node .leaf 0 none .leaf) 18 (some (1, [0, 0])) .leaf) 54 (some (1, [0, 0, 0])) (.node (.node .leaf 162 (some (1, [0, 0, 0, 0])) .leaf) 173 (some (0, [0, 1, 0, 0])) .leaf)) 486 (some (1, [0, 0, 0, 0, 0])) (.node (.node (.node .leaf 497 (some (0, [0, 1, 0, 0, 0])) .leaf) 1458 (some (1, [0, 0, 0, 0, 0, 0])) .leaf) 1469 (some (0, [0, 1, 0, 0, 0, 0])) (.node (.node .leaf 1571 (some (2, [1, 0, 0, 1, 0, 0])) .leaf) 4374 (some (1, [0, 0, 0, 0, 0, 0, 0])) .leaf))) 4385 (some (0, [0, 1, 0, 0, 0, 0, 0])) (.node (.node (.node (.node .leaf 4487 (some (2, [1, 0, 0, 1, 0, 0, 0])) .leaf) 4698 (some (1, [0, 0, 0, 0, 1, 0, 0])) .leaf) 4709 (some (0, [0, 1, 0, 0, 1, 0, 0])) (.node (.node .leaf 5346 (some (1, [0, 0, 0, 0, 0, 1, 0])) .leaf) 5357 (some (0, [0, 1, 0, 0, 0, 1, 0])) .leaf)) 5382 (some (1, [0, 0, 1, 0, 0, 1, 0])) (.node (.node (.node .leaf 7290 (some (1, [0, 0, 0, 0, 0, 0, 1])) .leaf) 7301 (some (0, [0, 1, 0, 0, 0, 0, 1])) .leaf) 7398 (some (1, [0, 0, 0, 1, 0, 0, 1])) (.node .leaf 7403 (some (2, [1, 0, 0, 1, 0, 0, 1])) .leaf)))))
                (.node .leaf 6 (2, [0], (.node (.node (.node (.node (.node .leaf 0 none .leaf) 59 (some (2, [1, 0, 0])) .leaf) 167 (some (2, [1, 0, 0, 0])) (.node .leaf 491 (some (2, [1, 0, 0, 0, 0])) .leaf)) 522 (some (1, [0, 0, 1, 0, 0])) (.node (.node .leaf 1463 (some (2, [1, 0, 0, 0, 0, 0])) .leaf) 1494 (some (1, [0, 0, 1, 0, 0, 0])) (.node .leaf 4379 (some (2, [1, 0, 0, 0, 0, 0, 0])) .leaf))) 4410 (some (1, [0, 0, 1, 0, 0, 0, 0])) (.node (.node (.node .leaf 4703 (some (2, [1, 0, 0, 0, 1, 0, 0])) .leaf) 4709 (some (0, [0, 1, 0, 0, 1, 0, 0])) (.node .leaf 5351 (some (2, [1, 0, 0, 0, 0, 1, 0])) .leaf)) 5382 (some (1, [0, 0, 1, 0, 0, 1, 0])) (.node (.node .leaf 7295 (some (2, [1, 0, 0, 0, 0, 0, 1])) .leaf) 7326 (some (1, [0, 0, 1, 0, 0, 0, 1])) (.node .leaf 7403 (some (2, [1, 0, 0, 1, 0, 0, 1])) .leaf))))) .leaf))
             7 (3, [0], (.node (.node (.node (.node .leaf 0 none .leaf) 18 (some (1, [0, 0])) (.node .leaf 173 (some (0, [0, 1, 0, 0])) .leaf)) 497 (some (0, [0, 1, 0, 0, 0])) (.node (.node .leaf 1469 (some (0, [0, 1, 0, 0, 0, 0])) .leaf) 1571 (some (2, [1, 0, 0, 1, 0, 0])) .leaf)) 4385 (some (0, [0, 1, 0, 0, 0, 0, 0])) (.node (.node (.node .leaf 4487 (some (2, [1, 0, 0, 1, 0, 0, 0])) .leaf) 4709 (some (0, [0, 1, 0, 0, 1, 0, 0])) (.node .leaf 5357 (some (0, [0, 1, 0, 0, 0, 1, 0])) .leaf)) 5382 (some (1, [0, 0, 1, 0, 0, 1, 0])) (.node (.node .leaf 7301 (some (0, [0, 1, 0, 0, 0, 0, 1])) .leaf) 7403 (some (2, [1, 0, 0, 1, 0, 0, 1])) .leaf))))
             (.node
                (.node .leaf 10 (2, [1], (.node .leaf 5 (some (0, [0])) .leaf)) .leaf)
                11 (3, [1], (.node (.node (.node (.node .leaf 0 none .leaf) 54 (some (1, [0, 0, 0])) .leaf) 162 (some (1, [0, 0, 0, 0])) (.node (.node .leaf 486 (some (1, [0, 0, 0, 0, 0])) .leaf) 1458 (some (1, [0, 0, 0, 0, 0, 0])) .leaf)) 4374 (some (1, [0, 0, 0, 0, 0, 0, 0])) (.node (.node (.node .leaf 4698 (some (1, [0, 0, 0, 0, 1, 0, 0])) .leaf) 5346 (some (1, [0, 0, 0, 0, 0, 1, 0])) .leaf) 7290 (some (1, [0, 0, 0, 0, 0, 0, 1])) (.node .leaf 7398 (some (1, [0, 0, 0, 1, 0, 0, 1])) .leaf))))
                .leaf))
          18 (2, [0, 0], (.node (.node (.node (.node .leaf 0 none .leaf) 59 (some (2, [1, 0, 0])) .leaf) 522 (some (1, [0, 0, 1, 0, 0])) (.node .leaf 1494 (some (1, [0, 0, 1, 0, 0, 0])) .leaf)) 4410 (some (1, [0, 0, 1, 0, 0, 0, 0])) (.node (.node (.node .leaf 4709 (some (0, [0, 1, 0, 0, 1, 0, 0])) .leaf) 5382 (some (1, [0, 0, 1, 0, 0, 1, 0])) .leaf) 7326 (some (1, [0, 0, 1, 0, 0, 0, 1])) (.node .leaf 7403 (some (2, [1, 0, 0, 1, 0, 0, 1])) .leaf))))
          (.node
             (.node
                (.node .leaf 19 (3, [0, 0], (.node (.node (.node (.node .leaf 0 none .leaf) 173 (some (0, [0, 1, 0, 0])) (.node .leaf 497 (some (0, [0, 1, 0, 0, 0])) .leaf)) 1469 (some (0, [0, 1, 0, 0, 0, 0])) (.node (.node .leaf 1571 (some (2, [1, 0, 0, 1, 0, 0])) .leaf) 4385 (some (0, [0, 1, 0, 0, 0, 0, 0])) .leaf)) 4487 (some (2, [1, 0, 0, 1, 0, 0, 0])) (.node (.node (.node .leaf 4709 (some (0, [0, 1, 0, 0, 1, 0, 0])) .leaf) 5357 (some (0, [0, 1, 0, 0, 0, 1, 0])) .leaf) 5382 (some (1, [0, 0, 1, 0, 0, 1, 0])) (.node (.node .leaf 7301 (some (0, [0, 1, 0, 0, 0, 0, 1])) .leaf) 7403 (some (2, [1, 0, 0, 1, 0, 0, 1])) .leaf)))) .leaf)
                23 (3, [1, 0], (.node (.node .leaf 0 none .leaf) 54 (some (1, [0, 0, 0])) (.node .leaf 7398 (some (1, [0, 0, 0, 1, 0, 0, 1])) .leaf)))
                .leaf)
             30 (2, [0, 1], (.node (.node (.node (.node .leaf 0 none .leaf) 167 (some (2, [1, 0, 0, 0])) .leaf) 491 (some (2, [1, 0, 0, 0, 0])) (.node .leaf 1463 (some (2, [1, 0, 0, 0, 0, 0])) .leaf)) 4379 (some (2, [1, 0, 0, 0, 0, 0, 0])) (.node (.node .leaf 4703 (some (2, [1, 0, 0, 0, 1, 0, 0])) .leaf) 5351 (some (2, [1, 0, 0, 0, 0, 1, 0])) (.node .leaf 7295 (some (2, [1, 0, 0, 0, 0, 0, 1])) .leaf))))
             (.node
                (.node .leaf 31 (3, [0, 1], (.node .leaf 18 (some (1, [0, 0])) .leaf)) .leaf)
                54 (2, [0, 0, 0], (.node (.node (.node (.node .leaf 0 none .leaf) 522 (some (1, [0, 0, 1, 0, 0])) .leaf) 1494 (some (1, [0, 0, 1, 0, 0, 0])) (.node .leaf 4410 (some (1, [0, 0, 1, 0, 0, 0, 0])) .leaf)) 4709 (some (0, [0, 1, 0, 0, 1, 0, 0])) (.node (.node .leaf 5382 (some (1, [0, 0, 1, 0, 0, 1, 0])) .leaf) 7326 (some (1, [0, 0, 1, 0, 0, 0, 1])) (.node .leaf 7403 (some (2, [1, 0, 0, 1, 0, 0, 1])) .leaf))))
                .leaf)))
       55 (3, [0, 0, 0], (.node (.node (.node .leaf 0 none .leaf) 173 (some (0, [0, 1, 0, 0])) (.node .leaf 1571 (some (2, [1, 0, 0, 1, 0, 0])) .leaf)) 4487 (some (2, [1, 0, 0, 1, 0, 0, 0])) (.node (.node .leaf 4709 (some (0, [0, 1, 0, 0, 1, 0, 0])) .leaf) 5382 (some (1, [0, 0, 1, 0, 0, 1, 0])) (.node .leaf 7403 (some (2, [1, 0, 0, 1, 0, 0, 1])) .leaf))))
       (.node
          (.node
             (.node
                (.node .leaf 58 (2, [1, 0, 0], (.node .leaf 53 (some (0, [0, 0, 0])) .leaf)) .leaf)
                59 (3, [1, 0, 0], (.node (.node .leaf 0 none .leaf) 7398 (some (1, [0, 0, 0, 1, 0, 0, 1])) .leaf))
                .leaf)
             66 (2, [0, 1, 0], (.node (.node .leaf 0 none .leaf) 167 (some (2, [1, 0, 0, 0])) (.node .leaf 4703 (some (2, [1, 0, 0, 0, 1, 0, 0])) .leaf)))
             (.node
                (.node .leaf 90 (2, [0, 0, 1], (.node .leaf 59 (some (2, [1, 0, 0])) .leaf)) .leaf)
                91 (3, [0, 0, 1], (.node (.node (.node .leaf 0 none .leaf) 497 (some (0, [0, 1, 0, 0, 0])) (.node .leaf 1469 (some (0, [0, 1, 0, 0, 0, 0])) .leaf)) 4385 (some (0, [0, 1, 0, 0, 0, 0, 0])) (.node (.node .leaf 5357 (some (0, [0, 1, 0, 0, 0, 1, 0])) .leaf) 7301 (some (0, [0, 1, 0, 0, 0, 0, 1])) .leaf)))
                .leaf))
          162 (2, [0, 0, 0, 0], (.node (.node (.node .leaf 0 none .leaf) 522 (some (1, [0, 0, 1, 0, 0])) .leaf) 4709 (some (0, [0, 1, 0, 0, 1, 0, 0])) (.node (.node .leaf 5382 (some (1, [0, 0, 1, 0, 0, 1, 0])) .leaf) 7403 (some (2, [1, 0, 0, 1, 0, 0, 1])) .leaf)))
          (.node
             (.node
                (.node .leaf 163 (3, [0, 0, 0, 0], (.node (.node (.node .leaf 0 none .leaf) 1571 (some (2, [1, 0, 0, 1, 0, 0])) (.node .leaf 4487 (some (2, [1, 0, 0, 1, 0, 0, 0])) .leaf)) 4709 (some (0, [0, 1, 0, 0, 1, 0, 0])) (.node (.node .leaf 5382 (some (1, [0, 0, 1, 0, 0, 1, 0])) .leaf) 7403 (some (2, [1, 0, 0, 1, 0, 0, 1])) .leaf))) .leaf)
                167 (3, [1, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 7398 (some (1, [0, 0, 0, 1, 0, 0, 1])) .leaf))
                .leaf)
             174 (2, [0, 1, 0, 0], (.node (.node .leaf 0 none .leaf) 4703 (some (2, [1, 0, 0, 0, 1, 0, 0])) .leaf))
             (.node
                (.node .leaf 175 (3, [0, 1, 0, 0], (.node .leaf 162 (some (1, [0, 0, 0, 0])) .leaf)) .leaf)
                199 (3, [0, 0, 1, 0], (.node (.node .leaf 0 none .leaf) 497 (some (0, [0, 1, 0, 0, 0])) (.node .leaf 5357 (some (0, [0, 1, 0, 0, 0, 1, 0])) .leaf)))
                .leaf))))
    271 (3, [0, 0, 0, 1], (.node .leaf 173 (some (0, [0, 1, 0, 0])) .leaf))
    (.node
       (.node
          (.node
             (.node
                (.node .leaf 275 (3, [1, 0, 0, 1], (.node .leaf 0 none .leaf)) .leaf)
                486 (2, [0, 0, 0, 0, 0], (.node (.node (.node .leaf 0 none .leaf) 4709 (some (0, [0, 1, 0, 0, 1, 0, 0])) .leaf) 5382 (some (1, [0, 0, 1, 0, 0, 1, 0])) (.node .leaf 7403 (some (2, [1, 0, 0, 1, 0, 0, 1])) .leaf)))
                (.node .leaf 487 (3, [0, 0, 0, 0, 0], (.node (.node (.node .leaf 0 none .leaf) 1571 (some (2, [1, 0, 0, 1, 0, 0])) .leaf) 4709 (some (0, [0, 1, 0, 0, 1, 0, 0])) (.node (.node .leaf 5382 (some (1, [0, 0, 1, 0, 0, 1, 0])) .leaf) 7403 (some (2, [1, 0, 0, 1, 0, 0, 1])) .leaf))) .leaf))
             491 (3, [1, 0, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 7398 (some (1, [0, 0, 0, 1, 0, 0, 1])) .leaf))
             (.node
                (.node .leaf 498 (2, [0, 1, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 4703 (some (2, [1, 0, 0, 0, 1, 0, 0])) .leaf)) .leaf)
                522 (2, [0, 0, 1, 0, 0], (.node .leaf 491 (some (2, [1, 0, 0, 0, 0])) .leaf))
                .leaf))
          523 (3, [0, 0, 1, 0, 0], (.node (.node .leaf 0 none .leaf) 5357 (some (0, [0, 1, 0, 0, 0, 1, 0])) .leaf))
          (.node
             (.node
                (.node .leaf 594 (2, [0, 0, 0, 1, 0], (.node (.node .leaf 0 none .leaf) 1494 (some (1, [0, 0, 1, 0, 0, 0])) (.node .leaf 7326 (some (1, [0, 0, 1, 0, 0, 0, 1])) .leaf))) .leaf)
                810 (2, [0, 0, 0, 0, 1], (.node .leaf 522 (some (1, [0, 0, 1, 0, 0])) .leaf))
                .leaf)
             822 (2, [0, 1, 0, 0, 1], (.node .leaf 0 none .leaf))
             (.node
                (.node .leaf 1459 (3, [0, 0, 0, 0, 0, 0], (.node (.node (.node .leaf 0 none .leaf) 4709 (some (0, [0, 1, 0, 0, 1, 0, 0])) .leaf) 5382 (some (1, [0, 0, 1, 0, 0, 1, 0])) (.node .leaf 7403 (some (2, [1, 0, 0, 1, 0, 0, 1])) .leaf))) .leaf)
                1463 (3, [1, 0, 0, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 7398 (some (1, [0, 0, 0, 1, 0, 0, 1])) .leaf))
                .leaf)))
       1495 (3, [0, 0, 1, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 5357 (some (0, [0, 1, 0, 0, 0, 1, 0])) .leaf))
       (.node
          (.node
             (.node
                (.node .leaf 1567 (3, [0, 0, 0, 1, 0, 0], (.node .leaf 1469 (some (0, [0, 1, 0, 0, 0, 0])) .leaf)) .leaf)
                1571 (3, [1, 0, 0, 1, 0, 0], (.node .leaf 0 none .leaf))
                .leaf)
             1783 (3, [0, 0, 0, 0, 1, 0], (.node (.node .leaf 0 none .leaf) 4487 (some (2, [1, 0, 0, 1, 0, 0, 0])) .leaf))
             (.node
                (.node .leaf 2431 (3, [0, 0, 0, 0, 0, 1], (.node .leaf 1571 (some (2, [1, 0, 0, 1, 0, 0])) .leaf)) .leaf)
                2467 (3, [0, 0, 1, 0, 0, 1], (.node .leaf 0 none .leaf))
                .leaf))
          4379 (3, [1, 0, 0, 0, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 7398 (some (1, [0, 0, 0, 1, 0, 0, 1])) .leaf))
          (.node
             (.node
                (.node .leaf 4487 (3, [1, 0, 0, 1, 0, 0, 0], (.node .leaf 0 none .leaf)) .leaf)
                4703 (3, [1, 0, 0, 0, 1, 0, 0], (.node .leaf 0 none .leaf))
                .leaf)
             5351 (3, [1, 0, 0, 0, 0, 1, 0], (.node .leaf 0 none .leaf))
             (.node
                (.node .leaf 7295 (3, [1, 0, 0, 0, 0, 0, 1], (.node .leaf 0 none .leaf)) .leaf)
                7403 (3, [1, 0, 0, 1, 0, 0, 1], (.node .leaf 0 none .leaf))
                .leaf))))
  glider := .node
    (.node
       (.node
          (.node
             (.node .leaf 1 (1, []) .leaf)
             5 (1, [0])
             .leaf)
          17 (1, [0, 0])
          (.node .leaf 53 (1, [0, 0, 0]) .leaf))
       161 (1, [0, 0, 0, 0])
       (.node
          (.node
             (.node .leaf 485 (1, [0, 0, 0, 0, 0]) .leaf)
             521 (1, [0, 0, 1, 0, 0])
             .leaf)
          1457 (1, [0, 0, 0, 0, 0, 0])
          (.node .leaf 1493 (1, [0, 0, 1, 0, 0, 0]) .leaf)))
    1565 (1, [0, 0, 0, 1, 0, 0])
    (.node
       (.node
          (.node
             (.node .leaf 4373 (1, [0, 0, 0, 0, 0, 0, 0]) .leaf)
             4409 (1, [0, 0, 1, 0, 0, 0, 0])
             .leaf)
          4481 (1, [0, 0, 0, 1, 0, 0, 0])
          (.node .leaf 4697 (1, [0, 0, 0, 0, 1, 0, 0]) .leaf))
       5345 (1, [0, 0, 0, 0, 0, 1, 0])
       (.node
          (.node
             (.node .leaf 5381 (1, [0, 0, 1, 0, 0, 1, 0]) .leaf)
             7289 (1, [0, 0, 0, 0, 0, 0, 1])
             .leaf)
          7325 (1, [0, 0, 1, 0, 0, 0, 1])
          (.node .leaf 7397 (1, [0, 0, 0, 1, 0, 0, 1]) .leaf)))
  nodes := .node
    (.node
       (.node
          (.node .leaf 0 (0, [], 1) .leaf)
          2 (2, [], 3)
          (.node .leaf 58 (2, [1, 0, 0], 2) .leaf))
       166 (2, [1, 0, 0, 0], 2)
       (.node
          (.node .leaf 490 (2, [1, 0, 0, 0, 0], 2) .leaf)
          1462 (2, [1, 0, 0, 0, 0, 0], 2)
          .leaf))
    4378 (2, [1, 0, 0, 0, 0, 0, 0], 2)
    (.node
       (.node
          (.node .leaf 4702 (2, [1, 0, 0, 0, 1, 0, 0], 1) .leaf)
          4708 (0, [0, 1, 0, 0, 1, 0, 0], 1)
          .leaf)
       5350 (2, [1, 0, 0, 0, 0, 1, 0], 1)
       (.node
          (.node .leaf 7294 (2, [1, 0, 0, 0, 0, 0, 1], 1) .leaf)
          7402 (2, [1, 0, 0, 1, 0, 0, 1], 1)
          .leaf))

theorem m2_check : Walk.check m2 m2_cert = true := by decide +kernel

theorem m2_decided : MachineDecidedBy m2 (Walk.decide m2 m2_cert m2_check) :=
  Walk.decided m2_check

/-- Standard-format TM (4, 2): `---0LB_0LC1LB_1RD0LC_0RC1RA` -/
def m3 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | _, _ => .halt

def m3_cert : Walk.Cert 4 2 where
  mirror := true
  K := 11
  esc := [2, 3]
  tcs := []
  bfuel := 2
  tails := [[]]
  table := .node
    (.node
       (.node
          (.node
             (.node
                (.node
                   (.node
                      (.node .leaf 0 (0, [], (.node (.node .leaf 0 none .leaf) 6 (some (1, [0])) .leaf)) .leaf)
                      2 (2, [], (.node (.node (.node (.node (.node .leaf 0 none .leaf) 7 (some (2, [0])) (.node .leaf 70 (some (1, [1, 1, 0])) .leaf)) 631 (some (2, [0, 0, 1, 1, 0])) (.node (.node .leaf 1891 (some (2, [0, 0, 0, 1, 1, 0])) .leaf) 4807 (some (2, [0, 0, 0, 1, 1, 0, 0])) .leaf)) 5671 (some (2, [0, 0, 0, 0, 1, 1, 0])) (.node (.node (.node .leaf 14419 (some (2, [0, 0, 0, 0, 1, 1, 0, 0])) .leaf) 17011 (some (2, [0, 0, 0, 0, 0, 1, 1, 0])) .leaf) 40663 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0])) (.node (.node .leaf 43255 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0])) .leaf) 51031 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0])) .leaf))) 119395 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) (.node (.node (.node (.node .leaf 121987 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf) 129763 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0])) .leaf) 153091 (some (2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0])) (.node (.node .leaf 354295 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) .leaf) 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf)) 358183 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) (.node (.node (.node .leaf 365959 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf) 389287 (some (2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0])) .leaf) 459271 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0])) (.node (.node .leaf 590491 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) .leaf) 669223 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1])) .leaf)))))
                      .leaf)
                   3 (3, [], (.node (.node (.node (.node (.node .leaf 0 none .leaf) 22 (some (1, [1, 0])) (.node .leaf 211 (some (2, [0, 1, 1, 0])) .leaf)) 631 (some (2, [0, 0, 1, 1, 0])) (.node (.node .leaf 1603 (some (2, [0, 0, 1, 1, 0, 0])) .leaf) 1891 (some (2, [0, 0, 0, 1, 1, 0])) (.node .leaf 4807 (some (2, [0, 0, 0, 1, 1, 0, 0])) .leaf))) 5671 (some (2, [0, 0, 0, 0, 1, 1, 0])) (.node (.node (.node .leaf 13555 (some (2, [0, 0, 0, 1, 1, 0, 0, 0])) .leaf) 14419 (some (2, [0, 0, 0, 0, 1, 1, 0, 0])) (.node .leaf 17011 (some (2, [0, 0, 0, 0, 0, 1, 1, 0])) .leaf)) 39799 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0])) (.node (.node .leaf 40663 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf) 43255 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0])) .leaf))) 51031 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0])) (.node (.node (.node (.node .leaf 118531 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf) 119395 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) (.node .leaf 121987 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf)) 129763 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0])) (.node (.node .leaf 153091 (some (2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0])) .leaf) 354295 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) (.node .leaf 354727 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0])) .leaf))) 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) (.node (.node (.node .leaf 358183 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) .leaf) 365959 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) (.node .leaf 389287 (some (2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0])) .leaf)) 459271 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0])) (.node (.node .leaf 590491 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) .leaf) 669223 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1])) .leaf)))))
                   (.node .leaf 6 (2, [0], (.node (.node (.node (.node (.node .leaf 0 none .leaf) 70 (some (1, [1, 1, 0])) .leaf) 631 (some (2, [0, 0, 1, 1, 0])) (.node (.node .leaf 1891 (some (2, [0, 0, 0, 1, 1, 0])) .leaf) 4807 (some (2, [0, 0, 0, 1, 1, 0, 0])) .leaf)) 5671 (some (2, [0, 0, 0, 0, 1, 1, 0])) (.node (.node (.node .leaf 14419 (some (2, [0, 0, 0, 0, 1, 1, 0, 0])) .leaf) 17011 (some (2, [0, 0, 0, 0, 0, 1, 1, 0])) .leaf) 40663 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0])) (.node (.node .leaf 43255 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0])) .leaf) 51031 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0])) .leaf))) 119395 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) (.node (.node (.node (.node .leaf 121987 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf) 129763 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0])) .leaf) 153091 (some (2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0])) (.node (.node .leaf 354295 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) .leaf) 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf)) 358183 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) (.node (.node (.node .leaf 365959 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf) 389287 (some (2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0])) .leaf) 459271 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0])) (.node (.node .leaf 590491 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) .leaf) 669223 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1])) .leaf))))) .leaf))
                7 (3, [0], (.node (.node (.node (.node (.node .leaf 0 none .leaf) 211 (some (2, [0, 1, 1, 0])) (.node .leaf 631 (some (2, [0, 0, 1, 1, 0])) .leaf)) 1603 (some (2, [0, 0, 1, 1, 0, 0])) (.node (.node .leaf 1891 (some (2, [0, 0, 0, 1, 1, 0])) .leaf) 4807 (some (2, [0, 0, 0, 1, 1, 0, 0])) (.node .leaf 5671 (some (2, [0, 0, 0, 0, 1, 1, 0])) .leaf))) 13555 (some (2, [0, 0, 0, 1, 1, 0, 0, 0])) (.node (.node (.node .leaf 14419 (some (2, [0, 0, 0, 0, 1, 1, 0, 0])) .leaf) 17011 (some (2, [0, 0, 0, 0, 0, 1, 1, 0])) (.node .leaf 39799 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0])) .leaf)) 40663 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0])) (.node (.node .leaf 43255 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0])) .leaf) 51031 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0])) .leaf))) 118531 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) (.node (.node (.node (.node .leaf 119395 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) .leaf) 121987 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) (.node .leaf 129763 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0])) .leaf)) 153091 (some (2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0])) (.node (.node .leaf 354295 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) .leaf) 354727 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0])) .leaf)) 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) (.node (.node (.node .leaf 358183 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) .leaf) 365959 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) (.node .leaf 389287 (some (2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0])) .leaf)) 459271 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0])) (.node (.node .leaf 590491 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) .leaf) 669223 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1])) .leaf)))))
                (.node
                   (.node .leaf 10 (2, [1], (.node .leaf 7 (some (2, [0])) .leaf)) .leaf)
                   11 (3, [1], (.node (.node .leaf 0 none .leaf) 22 (some (1, [1, 0])) .leaf))
                   (.node .leaf 18 (2, [0, 0], (.node (.node (.node (.node (.node .leaf 0 none .leaf) 631 (some (2, [0, 0, 1, 1, 0])) .leaf) 1891 (some (2, [0, 0, 0, 1, 1, 0])) (.node (.node .leaf 4807 (some (2, [0, 0, 0, 1, 1, 0, 0])) .leaf) 5671 (some (2, [0, 0, 0, 0, 1, 1, 0])) .leaf)) 14419 (some (2, [0, 0, 0, 0, 1, 1, 0, 0])) (.node (.node (.node .leaf 17011 (some (2, [0, 0, 0, 0, 0, 1, 1, 0])) .leaf) 40663 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf) 43255 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0])) (.node (.node .leaf 51031 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0])) .leaf) 119395 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) .leaf))) 121987 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) (.node (.node (.node (.node .leaf 129763 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0])) .leaf) 153091 (some (2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0])) .leaf) 354295 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) (.node (.node .leaf 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf) 358183 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) .leaf)) 365959 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) (.node (.node (.node .leaf 389287 (some (2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0])) .leaf) 459271 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0])) .leaf) 590491 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) (.node .leaf 669223 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1])) .leaf))))) .leaf)))
             19 (3, [0, 0], (.node (.node (.node (.node .leaf 0 none .leaf) 211 (some (2, [0, 1, 1, 0])) .leaf) 1603 (some (2, [0, 0, 1, 1, 0, 0])) (.node .leaf 13555 (some (2, [0, 0, 0, 1, 1, 0, 0, 0])) .leaf)) 39799 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0])) (.node (.node (.node .leaf 40663 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf) 118531 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf) 354727 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0])) (.node .leaf 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf))))
             (.node
                (.node
                   (.node
                      (.node .leaf 20 (0, [1, 0], (.node .leaf 18 (some (1, [0, 0])) .leaf)) .leaf)
                      22 (2, [1, 0], (.node .leaf 19 (some (2, [0, 0])) .leaf))
                      .leaf)
                   30 (2, [0, 1], (.node (.node .leaf 0 none .leaf) 70 (some (1, [1, 1, 0])) .leaf))
                   (.node .leaf 31 (3, [0, 1], (.node (.node (.node (.node (.node .leaf 0 none .leaf) 631 (some (2, [0, 0, 1, 1, 0])) .leaf) 1891 (some (2, [0, 0, 0, 1, 1, 0])) (.node (.node .leaf 4807 (some (2, [0, 0, 0, 1, 1, 0, 0])) .leaf) 5671 (some (2, [0, 0, 0, 0, 1, 1, 0])) .leaf)) 14419 (some (2, [0, 0, 0, 0, 1, 1, 0, 0])) (.node (.node (.node .leaf 17011 (some (2, [0, 0, 0, 0, 0, 1, 1, 0])) .leaf) 40663 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf) 43255 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0])) (.node (.node .leaf 51031 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0])) .leaf) 119395 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) .leaf))) 121987 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) (.node (.node (.node (.node .leaf 129763 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0])) .leaf) 153091 (some (2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0])) .leaf) 354295 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) (.node (.node .leaf 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf) 358183 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) .leaf)) 365959 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) (.node (.node (.node .leaf 389287 (some (2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0])) .leaf) 459271 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0])) .leaf) 590491 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) (.node .leaf 669223 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1])) .leaf))))) .leaf))
                34 (2, [1, 1], (.node .leaf 31 (some (2, [0, 1])) .leaf))
                (.node
                   (.node .leaf 54 (2, [0, 0, 0], (.node (.node (.node (.node .leaf 0 none .leaf) 631 (some (2, [0, 0, 1, 1, 0])) .leaf) 4807 (some (2, [0, 0, 0, 1, 1, 0, 0])) (.node .leaf 40663 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf)) 119395 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) (.node (.node .leaf 121987 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf) 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) (.node .leaf 358183 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) .leaf)))) .leaf)
                   55 (3, [0, 0, 0], (.node (.node (.node (.node .leaf 0 none .leaf) 1603 (some (2, [0, 0, 1, 1, 0, 0])) .leaf) 13555 (some (2, [0, 0, 0, 1, 1, 0, 0, 0])) (.node .leaf 39799 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0])) .leaf)) 40663 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0])) (.node (.node .leaf 118531 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf) 354727 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0])) (.node .leaf 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf))))
                   (.node .leaf 56 (0, [1, 0, 0], (.node .leaf 54 (some (1, [0, 0, 0])) .leaf)) .leaf))))
          58 (2, [1, 0, 0], (.node .leaf 55 (some (2, [0, 0, 0])) .leaf))
          (.node
             (.node
                (.node
                   (.node
                      (.node .leaf 67 (3, [0, 1, 0], (.node (.node (.node (.node .leaf 0 none .leaf) 631 (some (2, [0, 0, 1, 1, 0])) .leaf) 4807 (some (2, [0, 0, 0, 1, 1, 0, 0])) (.node .leaf 40663 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf)) 119395 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) (.node (.node .leaf 121987 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf) 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) (.node .leaf 358183 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) .leaf)))) .leaf)
                      70 (2, [1, 1, 0], (.node .leaf 67 (some (2, [0, 1, 0])) .leaf))
                      .leaf)
                   71 (3, [1, 1, 0], (.node .leaf 58 (some (1, [1, 0, 0])) .leaf))
                   (.node .leaf 91 (3, [0, 0, 1], (.node (.node .leaf 0 none .leaf) 211 (some (2, [0, 1, 1, 0])) .leaf)) .leaf))
                103 (3, [0, 1, 1], (.node (.node (.node (.node (.node .leaf 0 none .leaf) 1891 (some (2, [0, 0, 0, 1, 1, 0])) .leaf) 5671 (some (2, [0, 0, 0, 0, 1, 1, 0])) (.node .leaf 14419 (some (2, [0, 0, 0, 0, 1, 1, 0, 0])) .leaf)) 17011 (some (2, [0, 0, 0, 0, 0, 1, 1, 0])) (.node (.node .leaf 43255 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0])) .leaf) 51031 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0])) (.node .leaf 121987 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf))) 129763 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0])) (.node (.node (.node (.node .leaf 153091 (some (2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0])) .leaf) 354295 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) .leaf) 358183 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) (.node .leaf 365959 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf)) 389287 (some (2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0])) (.node (.node .leaf 459271 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0])) .leaf) 590491 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) (.node .leaf 669223 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1])) .leaf)))))
                (.node
                   (.node .leaf 162 (2, [0, 0, 0, 0], (.node (.node (.node .leaf 0 none .leaf) 4807 (some (2, [0, 0, 0, 1, 1, 0, 0])) (.node .leaf 40663 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf)) 119395 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) (.node (.node .leaf 121987 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf) 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) (.node .leaf 358183 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) .leaf)))) .leaf)
                   163 (3, [0, 0, 0, 0], (.node (.node (.node .leaf 0 none .leaf) 1603 (some (2, [0, 0, 1, 1, 0, 0])) .leaf) 118531 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) (.node .leaf 354727 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0])) .leaf)))
                   (.node .leaf 164 (0, [1, 0, 0, 0], (.node .leaf 162 (some (1, [0, 0, 0, 0])) .leaf)) .leaf)))
             166 (2, [1, 0, 0, 0], (.node .leaf 163 (some (2, [0, 0, 0, 0])) .leaf))
             (.node
                (.node
                   (.node .leaf 175 (3, [0, 1, 0, 0], (.node (.node (.node .leaf 0 none .leaf) 4807 (some (2, [0, 0, 0, 1, 1, 0, 0])) (.node .leaf 40663 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf)) 119395 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) (.node (.node .leaf 121987 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf) 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) (.node .leaf 358183 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) .leaf)))) .leaf)
                   178 (2, [1, 1, 0, 0], (.node .leaf 175 (some (2, [0, 1, 0, 0])) .leaf))
                   (.node .leaf 179 (3, [1, 1, 0, 0], (.node .leaf 166 (some (1, [1, 0, 0, 0])) .leaf)) .leaf))
                210 (2, [0, 1, 1, 0], (.node .leaf 178 (some (1, [1, 1, 0, 0])) .leaf))
                (.node
                   (.node .leaf 211 (3, [0, 1, 1, 0], (.node (.node (.node .leaf 0 none .leaf) 1891 (some (2, [0, 0, 0, 1, 1, 0])) (.node .leaf 14419 (some (2, [0, 0, 0, 0, 1, 1, 0, 0])) .leaf)) 121987 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) (.node (.node .leaf 358183 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) .leaf) 365959 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf))) .leaf)
                   270 (2, [0, 0, 0, 1], (.node (.node .leaf 0 none .leaf) 631 (some (2, [0, 0, 1, 1, 0])) .leaf))
                   (.node .leaf 306 (2, [0, 0, 1, 1], (.node (.node (.node (.node .leaf 0 none .leaf) 5671 (some (2, [0, 0, 0, 0, 1, 1, 0])) (.node .leaf 17011 (some (2, [0, 0, 0, 0, 0, 1, 1, 0])) .leaf)) 43255 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0])) (.node (.node .leaf 51031 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0])) .leaf) 129763 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0])) .leaf)) 153091 (some (2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0])) (.node (.node (.node .leaf 354295 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) .leaf) 365959 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) (.node .leaf 389287 (some (2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0])) .leaf)) 459271 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0])) (.node (.node .leaf 590491 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) .leaf) 669223 (some (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1])) .leaf)))) .leaf)))))
       486 (2, [0, 0, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 4807 (some (2, [0, 0, 0, 1, 1, 0, 0])) (.node .leaf 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf)))
       (.node
          (.node
             (.node
                (.node
                   (.node
                      (.node .leaf 487 (3, [0, 0, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 118531 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) (.node .leaf 354727 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0])) .leaf))) .leaf)
                      488 (0, [1, 0, 0, 0, 0], (.node .leaf 486 (some (1, [0, 0, 0, 0, 0])) .leaf))
                      .leaf)
                   490 (2, [1, 0, 0, 0, 0], (.node .leaf 487 (some (2, [0, 0, 0, 0, 0])) .leaf))
                   (.node .leaf 499 (3, [0, 1, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 4807 (some (2, [0, 0, 0, 1, 1, 0, 0])) (.node .leaf 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf))) .leaf))
                502 (2, [1, 1, 0, 0, 0], (.node .leaf 499 (some (2, [0, 1, 0, 0, 0])) .leaf))
                (.node
                   (.node .leaf 503 (3, [1, 1, 0, 0, 0], (.node .leaf 490 (some (1, [1, 0, 0, 0, 0])) .leaf)) .leaf)
                   534 (2, [0, 1, 1, 0, 0], (.node .leaf 502 (some (1, [1, 1, 0, 0, 0])) .leaf))
                   (.node .leaf 535 (3, [0, 1, 1, 0, 0], (.node (.node (.node .leaf 0 none .leaf) 14419 (some (2, [0, 0, 0, 0, 1, 1, 0, 0])) .leaf) 121987 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) (.node (.node .leaf 358183 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) .leaf) 365959 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf))) .leaf)))
             630 (2, [0, 0, 1, 1, 0], (.node (.node (.node .leaf 0 none .leaf) 5671 (some (2, [0, 0, 0, 0, 1, 1, 0])) .leaf) 43255 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0])) (.node (.node .leaf 365959 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf) 389287 (some (2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0])) .leaf)))
             (.node
                (.node
                   (.node .leaf 631 (3, [0, 0, 1, 1, 0], (.node .leaf 535 (some (2, [0, 1, 1, 0, 0])) .leaf)) .leaf)
                   811 (3, [0, 0, 0, 0, 1], (.node (.node .leaf 0 none .leaf) 1603 (some (2, [0, 0, 1, 1, 0, 0])) .leaf))
                   (.node .leaf 919 (3, [0, 0, 0, 1, 1], (.node (.node .leaf 0 none .leaf) 13555 (some (2, [0, 0, 0, 1, 1, 0, 0, 0])) (.node .leaf 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf))) .leaf))
                1458 (2, [0, 0, 0, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf))
                (.node
                   (.node .leaf 1459 (3, [0, 0, 0, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 354727 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0])) .leaf)) .leaf)
                   1460 (0, [1, 0, 0, 0, 0, 0], (.node .leaf 1458 (some (1, [0, 0, 0, 0, 0, 0])) .leaf))
                   (.node .leaf 1462 (2, [1, 0, 0, 0, 0, 0], (.node .leaf 1459 (some (2, [0, 0, 0, 0, 0, 0])) .leaf)) .leaf))))
          1471 (3, [0, 1, 0, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf))
          (.node
             (.node
                (.node
                   (.node
                      (.node .leaf 1474 (2, [1, 1, 0, 0, 0, 0], (.node .leaf 1471 (some (2, [0, 1, 0, 0, 0, 0])) .leaf)) .leaf)
                      1475 (3, [1, 1, 0, 0, 0, 0], (.node .leaf 1462 (some (1, [1, 0, 0, 0, 0, 0])) .leaf))
                      .leaf)
                   1506 (2, [0, 1, 1, 0, 0, 0], (.node .leaf 1474 (some (1, [1, 1, 0, 0, 0, 0])) .leaf))
                   (.node .leaf 1507 (3, [0, 1, 1, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 14419 (some (2, [0, 0, 0, 0, 1, 1, 0, 0])) (.node .leaf 358183 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) .leaf))) .leaf))
                1602 (2, [0, 0, 1, 1, 0, 0], (.node (.node (.node .leaf 0 none .leaf) 43255 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0])) .leaf) 365959 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) (.node .leaf 389287 (some (2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0])) .leaf)))
                (.node
                   (.node .leaf 1603 (3, [0, 0, 1, 1, 0, 0], (.node .leaf 1507 (some (2, [0, 1, 1, 0, 0, 0])) .leaf)) .leaf)
                   1890 (2, [0, 0, 0, 1, 1, 0], (.node .leaf 1603 (some (2, [0, 0, 1, 1, 0, 0])) .leaf))
                   (.node .leaf 1891 (3, [0, 0, 0, 1, 1, 0], (.node (.node .leaf 0 none .leaf) 13555 (some (2, [0, 0, 0, 1, 1, 0, 0, 0])) .leaf)) .leaf)))
             2430 (2, [0, 0, 0, 0, 0, 1], (.node (.node .leaf 0 none .leaf) 4807 (some (2, [0, 0, 0, 1, 1, 0, 0])) .leaf))
             (.node
                (.node
                   (.node .leaf 2754 (2, [0, 0, 0, 0, 1, 1], (.node (.node .leaf 0 none .leaf) 40663 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0])) (.node .leaf 358183 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) .leaf))) .leaf)
                   4375 (3, [0, 0, 0, 0, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 354727 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0])) .leaf))
                   (.node .leaf 4376 (0, [1, 0, 0, 0, 0, 0, 0], (.node .leaf 4374 (some (1, [0, 0, 0, 0, 0, 0, 0])) .leaf)) .leaf))
                4378 (2, [1, 0, 0, 0, 0, 0, 0], (.node .leaf 4375 (some (2, [0, 0, 0, 0, 0, 0, 0])) .leaf))
                (.node
                   (.node .leaf 4387 (3, [0, 1, 0, 0, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf)) .leaf)
                   4390 (2, [1, 1, 0, 0, 0, 0, 0], (.node .leaf 4387 (some (2, [0, 1, 0, 0, 0, 0, 0])) .leaf))
                   (.node .leaf 4391 (3, [1, 1, 0, 0, 0, 0, 0], (.node .leaf 4378 (some (1, [1, 0, 0, 0, 0, 0, 0])) .leaf)) .leaf))))))
    4422 (2, [0, 1, 1, 0, 0, 0, 0], (.node .leaf 4390 (some (1, [1, 1, 0, 0, 0, 0, 0])) .leaf))
    (.node
       (.node
          (.node
             (.node
                (.node
                   (.node
                      (.node .leaf 4423 (3, [0, 1, 1, 0, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 358183 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) .leaf)) .leaf)
                      4518 (2, [0, 0, 1, 1, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 43255 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0])) (.node .leaf 365959 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf)))
                      .leaf)
                   4519 (3, [0, 0, 1, 1, 0, 0, 0], (.node .leaf 4423 (some (2, [0, 1, 1, 0, 0, 0, 0])) .leaf))
                   (.node .leaf 4806 (2, [0, 0, 0, 1, 1, 0, 0], (.node .leaf 4519 (some (2, [0, 0, 1, 1, 0, 0, 0])) .leaf)) .leaf))
                4807 (3, [0, 0, 0, 1, 1, 0, 0], (.node .leaf 0 none .leaf))
                (.node
                   (.node .leaf 5670 (2, [0, 0, 0, 0, 1, 1, 0], (.node (.node .leaf 0 none .leaf) 40663 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf)) .leaf)
                   5671 (3, [0, 0, 0, 0, 1, 1, 0], (.node .leaf 4519 (some (2, [0, 0, 1, 1, 0, 0, 0])) .leaf))
                   (.node .leaf 7291 (3, [0, 0, 0, 0, 0, 0, 1], (.node .leaf 0 none .leaf)) .leaf)))
             8263 (3, [0, 0, 0, 0, 0, 1, 1], (.node (.node .leaf 0 none .leaf) 118531 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf))
             (.node
                (.node
                   (.node
                      (.node .leaf 13122 (2, [0, 0, 0, 0, 0, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf)) .leaf)
                      13124 (0, [1, 0, 0, 0, 0, 0, 0, 0], (.node .leaf 13122 (some (1, [0, 0, 0, 0, 0, 0, 0, 0])) .leaf))
                      .leaf)
                   13135 (3, [0, 1, 0, 0, 0, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf))
                   (.node .leaf 13138 (2, [1, 1, 0, 0, 0, 0, 0, 0], (.node .leaf 13135 (some (2, [0, 1, 0, 0, 0, 0, 0, 0])) .leaf)) .leaf))
                13139 (3, [1, 1, 0, 0, 0, 0, 0, 0], (.node .leaf 13126 (some (1, [1, 0, 0, 0, 0, 0, 0, 0])) .leaf))
                (.node
                   (.node .leaf 13170 (2, [0, 1, 1, 0, 0, 0, 0, 0], (.node .leaf 13138 (some (1, [1, 1, 0, 0, 0, 0, 0, 0])) .leaf)) .leaf)
                   13171 (3, [0, 1, 1, 0, 0, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 358183 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) .leaf))
                   (.node .leaf 13266 (2, [0, 0, 1, 1, 0, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 365959 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf)) .leaf))))
          13267 (3, [0, 0, 1, 1, 0, 0, 0, 0], (.node .leaf 13171 (some (2, [0, 1, 1, 0, 0, 0, 0, 0])) .leaf))
          (.node
             (.node
                (.node
                   (.node
                      (.node .leaf 13554 (2, [0, 0, 0, 1, 1, 0, 0, 0], (.node .leaf 13267 (some (2, [0, 0, 1, 1, 0, 0, 0, 0])) .leaf)) .leaf)
                      13555 (3, [0, 0, 0, 1, 1, 0, 0, 0], (.node .leaf 0 none .leaf))
                      .leaf)
                   14418 (2, [0, 0, 0, 0, 1, 1, 0, 0], (.node .leaf 0 none .leaf))
                   (.node .leaf 14419 (3, [0, 0, 0, 0, 1, 1, 0, 0], (.node .leaf 13267 (some (2, [0, 0, 1, 1, 0, 0, 0, 0])) .leaf)) .leaf))
                17010 (2, [0, 0, 0, 0, 0, 1, 1, 0], (.node .leaf 13555 (some (2, [0, 0, 0, 1, 1, 0, 0, 0])) .leaf))
                (.node
                   (.node .leaf 17011 (3, [0, 0, 0, 0, 0, 1, 1, 0], (.node (.node .leaf 0 none .leaf) 118531 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf)) .leaf)
                   21870 (2, [0, 0, 0, 0, 0, 0, 0, 1], (.node .leaf 0 none .leaf))
                   (.node .leaf 24786 (2, [0, 0, 0, 0, 0, 0, 1, 1], (.node (.node .leaf 0 none .leaf) 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf)) .leaf)))
             39367 (3, [0, 0, 0, 0, 0, 0, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 354727 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0])) .leaf))
             (.node
                (.node
                   (.node .leaf 39383 (3, [1, 1, 0, 0, 0, 0, 0, 0, 0], (.node .leaf 39370 (some (1, [1, 0, 0, 0, 0, 0, 0, 0, 0])) .leaf)) .leaf)
                   39414 (2, [0, 1, 1, 0, 0, 0, 0, 0, 0], (.node .leaf 39382 (some (1, [1, 1, 0, 0, 0, 0, 0, 0, 0])) .leaf))
                   (.node .leaf 39415 (3, [0, 1, 1, 0, 0, 0, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 358183 (some (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0])) .leaf)) .leaf))
                39510 (2, [0, 0, 1, 1, 0, 0, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 365959 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf))
                (.node
                   (.node .leaf 39511 (3, [0, 0, 1, 1, 0, 0, 0, 0, 0], (.node .leaf 39415 (some (2, [0, 1, 1, 0, 0, 0, 0, 0, 0])) .leaf)) .leaf)
                   39798 (2, [0, 0, 0, 1, 1, 0, 0, 0, 0], (.node .leaf 39511 (some (2, [0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf))
                   (.node .leaf 39799 (3, [0, 0, 0, 1, 1, 0, 0, 0, 0], (.node .leaf 0 none .leaf)) .leaf)))))
       40662 (2, [0, 0, 0, 0, 1, 1, 0, 0, 0], (.node .leaf 0 none .leaf))
       (.node
          (.node
             (.node
                (.node
                   (.node
                      (.node .leaf 40663 (3, [0, 0, 0, 0, 1, 1, 0, 0, 0], (.node .leaf 39511 (some (2, [0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf)) .leaf)
                      43254 (2, [0, 0, 0, 0, 0, 1, 1, 0, 0], (.node .leaf 39799 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0])) .leaf))
                      .leaf)
                   43255 (3, [0, 0, 0, 0, 0, 1, 1, 0, 0], (.node .leaf 0 none .leaf))
                   (.node .leaf 51030 (2, [0, 0, 0, 0, 0, 0, 1, 1, 0], (.node (.node .leaf 0 none .leaf) 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf)) .leaf))
                51031 (3, [0, 0, 0, 0, 0, 0, 1, 1, 0], (.node .leaf 0 none .leaf))
                (.node
                   (.node .leaf 65611 (3, [0, 0, 0, 0, 0, 0, 0, 0, 1], (.node .leaf 0 none .leaf)) .leaf)
                   74359 (3, [0, 0, 0, 0, 0, 0, 0, 1, 1], (.node (.node .leaf 0 none .leaf) 354727 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0])) .leaf))
                   (.node .leaf 118098 (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf)) .leaf)))
             118146 (2, [0, 1, 1, 0, 0, 0, 0, 0, 0, 0], (.node .leaf 118114 (some (1, [1, 1, 0, 0, 0, 0, 0, 0, 0, 0])) .leaf))
             (.node
                (.node
                   (.node .leaf 118242 (2, [0, 0, 1, 1, 0, 0, 0, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 365959 (some (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0])) .leaf)) .leaf)
                   118243 (3, [0, 0, 1, 1, 0, 0, 0, 0, 0, 0], (.node .leaf 118147 (some (2, [0, 1, 1, 0, 0, 0, 0, 0, 0, 0])) .leaf))
                   (.node .leaf 118530 (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0], (.node .leaf 118243 (some (2, [0, 0, 1, 1, 0, 0, 0, 0, 0, 0])) .leaf)) .leaf))
                118531 (3, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0], (.node .leaf 0 none .leaf))
                (.node
                   (.node .leaf 119394 (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0], (.node .leaf 0 none .leaf)) .leaf)
                   119395 (3, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0], (.node .leaf 118243 (some (2, [0, 0, 1, 1, 0, 0, 0, 0, 0, 0])) .leaf))
                   (.node .leaf 121986 (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0], (.node .leaf 118531 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf)) .leaf))))
          121987 (3, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0], (.node .leaf 0 none .leaf))
          (.node
             (.node
                (.node
                   (.node
                      (.node .leaf 129762 (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0], (.node .leaf 0 none .leaf)) .leaf)
                      129763 (3, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0], (.node .leaf 0 none .leaf))
                      .leaf)
                   153090 (2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0], (.node .leaf 0 none .leaf))
                   (.node .leaf 153091 (3, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0], (.node (.node .leaf 0 none .leaf) 354727 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0])) .leaf)) .leaf))
                196830 (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], (.node .leaf 0 none .leaf))
                (.node
                   (.node .leaf 223074 (2, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1], (.node (.node .leaf 0 none .leaf) 355591 (some (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0])) .leaf)) .leaf)
                   354295 (3, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], (.node (.node .leaf 0 none .leaf) 354727 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0])) .leaf))
                   (.node .leaf 354439 (3, [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], (.node .leaf 354343 (some (2, [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0])) .leaf)) .leaf)))
             354727 (3, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], (.node .leaf 0 none .leaf))
             (.node
                (.node
                   (.node .leaf 355591 (3, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], (.node .leaf 354439 (some (2, [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0])) .leaf)) .leaf)
                   358183 (3, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], (.node .leaf 0 none .leaf))
                   (.node .leaf 365959 (3, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0], (.node .leaf 0 none .leaf)) .leaf))
                389287 (3, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], (.node .leaf 0 none .leaf))
                (.node
                   (.node .leaf 459271 (3, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], (.node .leaf 0 none .leaf)) .leaf)
                   590491 (3, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], (.node .leaf 0 none .leaf))
                   (.node .leaf 669223 (3, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], (.node (.node .leaf 0 none .leaf) 354727 (some (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0])) .leaf)) .leaf))))))
  glider := .node
    (.node
       (.node .leaf 630 (2, [0, 0, 1, 1, 0]) .leaf)
       1602 (2, [0, 0, 1, 1, 0, 0])
       (.node .leaf 4518 (2, [0, 0, 1, 1, 0, 0, 0]) .leaf))
    13266 (2, [0, 0, 1, 1, 0, 0, 0, 0])
    (.node
       (.node .leaf 39510 (2, [0, 0, 1, 1, 0, 0, 0, 0, 0]) .leaf)
       118242 (2, [0, 0, 1, 1, 0, 0, 0, 0, 0, 0])
       (.node .leaf 354438 (2, [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0]) .leaf))
  nodes := .node
    (.node
       (.node
          (.node
             (.node .leaf 1 (1, [], 5) .leaf)
             2 (2, [], 5)
             (.node .leaf 6 (2, [0], 4) .leaf))
          69 (1, [1, 1, 0], 4)
          (.node
             (.node .leaf 210 (2, [0, 1, 1, 0], 3) .leaf)
             1890 (2, [0, 0, 0, 1, 1, 0], 3)
             (.node .leaf 4806 (2, [0, 0, 0, 1, 1, 0, 0], 1) .leaf)))
       5670 (2, [0, 0, 0, 0, 1, 1, 0], 2)
       (.node
          (.node
             (.node .leaf 13554 (2, [0, 0, 0, 1, 1, 0, 0, 0], 1) .leaf)
             14418 (2, [0, 0, 0, 0, 1, 1, 0, 0], 2)
             (.node .leaf 17010 (2, [0, 0, 0, 0, 0, 1, 1, 0], 3) .leaf))
          39798 (2, [0, 0, 0, 1, 1, 0, 0, 0, 0], 1)
          (.node
             (.node .leaf 40662 (2, [0, 0, 0, 0, 1, 1, 0, 0, 0], 2) .leaf)
             43254 (2, [0, 0, 0, 0, 0, 1, 1, 0, 0], 1)
             .leaf)))
    51030 (2, [0, 0, 0, 0, 0, 0, 1, 1, 0], 1)
    (.node
       (.node
          (.node
             (.node .leaf 118530 (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0], 1) .leaf)
             119394 (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0], 2)
             (.node .leaf 121986 (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0], 1) .leaf))
          129762 (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0], 1)
          (.node
             (.node .leaf 153090 (2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0], 3) .leaf)
             354294 (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 3)
             (.node .leaf 354726 (2, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], 1) .leaf)))
       355590 (2, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], 2)
       (.node
          (.node
             (.node .leaf 358182 (2, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], 1) .leaf)
             365958 (2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0], 1)
             (.node .leaf 389286 (2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], 1) .leaf))
          459270 (2, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], 1)
          (.node
             (.node .leaf 590490 (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1) .leaf)
             669222 (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], 3)
             .leaf)))

theorem m3_check : Walk.check m3 m3_cert = true := by decide +kernel

theorem m3_decided : MachineDecidedBy m3 (Walk.decide m3 m3_cert m3_check) :=
  Walk.decided m3_check

/-- Standard-format TM (4, 2): `---1LB_1RC0LD_1RD0RB_0LA1LD` -/
def m4 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | _, _ => .halt

def m4_cert : Walk.Cert 4 2 where
  mirror := true
  K := 11
  esc := []
  tcs := []
  bfuel := 24
  tails := [[], [1], [0, 1], [1, 1], [0, 0, 1], [0, 1, 1], [1, 0, 1], [1, 1, 1], [0, 0, 0, 1], [0, 0, 1, 1], [0, 1, 0, 1], [0, 1, 1, 1], [1, 0, 0, 1], [1, 0, 1, 1], [1, 1, 0, 1], [1, 1, 1, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1, 1], [0, 0, 1, 0, 1], [0, 0, 1, 1, 1], [0, 1, 0, 0, 1], [0, 1, 0, 1, 1], [0, 1, 1, 0, 1], [0, 1, 1, 1, 1], [1, 0, 0, 0, 1], [1, 0, 0, 1, 1], [1, 0, 1, 0, 1], [1, 0, 1, 1, 1], [1, 1, 0, 0, 1], [1, 1, 0, 1, 1], [1, 1, 1, 0, 1], [1, 1, 1, 1, 1], [0, 0, 0, 1, 1, 1], [0, 0, 1, 1, 1, 1], [0, 1, 0, 1, 1, 1], [0, 1, 1, 1, 1, 1], [1, 0, 0, 1, 1, 1], [1, 0, 1, 1, 1, 1], [1, 1, 0, 1, 1, 1], [1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 1, 1, 1], [0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 1, 1, 1, 1], [0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 1, 1, 1, 1], [0, 1, 1, 0, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1], [1, 0, 0, 0, 1, 1, 1], [1, 0, 0, 1, 1, 1, 1], [1, 0, 1, 0, 1, 1, 1], [1, 0, 1, 1, 1, 1, 1], [1, 1, 0, 0, 1, 1, 1], [1, 1, 0, 1, 1, 1, 1], [1, 1, 1, 0, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1]]
  table := .node
    (.node
       (.node
          (.node
             (.node
                (.node
                   (.node .leaf 1 (1, [], (.node (.node (.node (.node (.node .leaf 8 (some (3, [0])) .leaf) 58 (some (1, [1, 0, 0])) .leaf) 68 (some (3, [0, 1, 0])) (.node (.node .leaf 108 (some (3, [1, 1, 1])) .leaf) 598 (some (1, [1, 0, 0, 1, 0])) .leaf)) 958 (some (1, [1, 0, 1, 1, 1])) (.node (.node (.node .leaf 1796 (some (3, [0, 1, 0, 0, 1, 0])) .leaf) 2876 (some (3, [0, 1, 0, 1, 1, 1])) .leaf) 5792 (some (3, [0, 1, 0, 1, 1, 1, 0])) (.node .leaf 8628 (some (3, [1, 0, 1, 0, 1, 1, 1])) .leaf))) 16150 (some (1, [1, 0, 0, 1, 0, 0, 1, 0])) (.node (.node (.node (.node .leaf 25870 (some (1, [1, 0, 0, 1, 0, 1, 1, 1])) .leaf) 52114 (some (1, [1, 0, 0, 1, 0, 1, 1, 1, 0])) .leaf) 77638 (some (1, [1, 0, 1, 0, 1, 0, 1, 1, 1])) (.node (.node .leaf 145760 (some (3, [0, 1, 0, 1, 1, 1, 0, 0, 1, 0])) .leaf) 233240 (some (3, [0, 1, 0, 1, 1, 1, 0, 1, 1, 1])) .leaf)) 469436 (some (3, [0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0])) (.node (.node (.node .leaf 603238 (some (1, [1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1])) .leaf) 628762 (some (1, [1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1])) .leaf) 681970 (some (1, [1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1])) (.node .leaf 699720 (some (3, [1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1])) .leaf))))) .leaf)
                   2 (2, [], (.node (.node (.node (.node (.node .leaf 17 (some (0, [0, 0])) .leaf) 22 (some (1, [1, 0])) .leaf) 36 (some (3, [1, 1])) (.node (.node .leaf 197 (some (0, [0, 0, 1, 0])) .leaf) 317 (some (0, [0, 1, 1, 1])) .leaf)) 598 (some (1, [1, 0, 0, 1, 0])) (.node (.node (.node .leaf 958 (some (1, [1, 0, 1, 1, 1])) .leaf) 1930 (some (1, [1, 0, 1, 1, 1, 0])) .leaf) 2876 (some (3, [0, 1, 0, 1, 1, 1])) (.node (.node .leaf 5381 (some (0, [0, 0, 1, 0, 0, 1, 0])) .leaf) 8621 (some (0, [0, 0, 1, 0, 1, 1, 1])) .leaf))) 17369 (some (0, [0, 0, 1, 0, 1, 1, 1, 0])) (.node (.node (.node (.node .leaf 25877 (some (0, [0, 1, 0, 1, 0, 1, 1, 1])) .leaf) 48586 (some (1, [1, 0, 1, 1, 1, 0, 0, 1, 0])) .leaf) 77746 (some (1, [1, 0, 1, 1, 1, 0, 1, 1, 1])) (.node (.node .leaf 156478 (some (1, [1, 0, 1, 1, 1, 0, 1, 1, 1, 0])) .leaf) 233240 (some (3, [0, 1, 0, 1, 1, 1, 0, 1, 1, 1])) .leaf)) 392674 (some (1, [1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0])) (.node (.node (.node .leaf 437273 (some (0, [0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0])) .leaf) 469436 (some (3, [0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0])) .leaf) 628870 (some (1, [1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1])) (.node (.node .leaf 681977 (some (0, [0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1])) .leaf) 699713 (some (0, [0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1])) .leaf)))))
                   .leaf)
                3 (3, [], (.node (.node .leaf 5 (some (0, [0])) .leaf) 12 (some (3, [1])) .leaf))
                (.node
                   (.node .leaf 6 (2, [0], (.node (.node .leaf 22 (some (1, [1, 0])) .leaf) 36 (some (3, [1, 1])) .leaf)) .leaf)
                   11 (3, [1], (.node .leaf 12 (some (3, [1])) .leaf))
                   .leaf))
             17 (1, [0, 0], (.node (.node .leaf 68 (some (3, [0, 1, 0])) .leaf) 108 (some (3, [1, 1, 1])) .leaf))
             (.node
                (.node
                   (.node .leaf 23 (3, [1, 0], (.node .leaf 24 (some (3, [1, 0])) .leaf)) .leaf)
                   30 (2, [0, 1], (.node .leaf 36 (some (3, [1, 1])) .leaf))
                   .leaf)
                33 (1, [1, 1], (.node .leaf 32 (some (3, [0, 1])) .leaf))
                (.node .leaf 58 (2, [1, 0, 0], (.node (.node .leaf 197 (some (0, [0, 0, 1, 0])) .leaf) 317 (some (0, [0, 1, 1, 1])) .leaf)) .leaf)))
          66 (2, [0, 1, 0], (.node .leaf 72 (some (3, [1, 1, 0])) .leaf))
          (.node
             (.node
                (.node
                   (.node .leaf 69 (1, [1, 1, 0], (.node .leaf 68 (some (3, [0, 1, 0])) .leaf)) .leaf)
                   89 (1, [0, 0, 1], (.node .leaf 108 (some (3, [1, 1, 1])) .leaf))
                   .leaf)
                95 (3, [1, 0, 1], (.node .leaf 96 (some (3, [1, 0, 1])) .leaf))
                (.node
                   (.node .leaf 106 (2, [1, 1, 1], (.node .leaf 89 (some (0, [0, 0, 1])) .leaf)) .leaf)
                   197 (1, [0, 0, 1, 0], (.node .leaf 216 (some (3, [1, 1, 1, 0])) .leaf))
                   .leaf))
             214 (2, [1, 1, 1, 0], (.node .leaf 197 (some (0, [0, 0, 1, 0])) .leaf))
             (.node
                (.node
                   (.node .leaf 274 (2, [1, 0, 0, 1], (.node .leaf 317 (some (0, [0, 1, 1, 1])) .leaf)) .leaf)
                   282 (2, [0, 1, 0, 1], (.node .leaf 288 (some (3, [1, 1, 0, 1])) .leaf))
                   .leaf)
                285 (1, [1, 1, 0, 1], (.node .leaf 284 (some (3, [0, 1, 0, 1])) .leaf))
                (.node .leaf 317 (1, [0, 1, 1, 1], (.node .leaf 274 (some (1, [1, 0, 0, 1])) .leaf)) .leaf))))
       598 (2, [1, 0, 0, 1, 0], (.node .leaf 641 (some (0, [0, 1, 1, 1, 0])) .leaf))
       (.node
          (.node
             (.node
                (.node
                   (.node .leaf 599 (3, [1, 0, 0, 1, 0], (.node .leaf 600 (some (3, [1, 0, 0, 1, 0])) .leaf)) .leaf)
                   641 (1, [0, 1, 1, 1, 0], (.node .leaf 598 (some (1, [1, 0, 0, 1, 0])) .leaf))
                   .leaf)
                845 (1, [0, 0, 1, 0, 1], (.node .leaf 864 (some (3, [1, 1, 1, 0, 1])) .leaf))
                (.node
                   (.node .leaf 862 (2, [1, 1, 1, 0, 1], (.node .leaf 845 (some (0, [0, 0, 1, 0, 1])) .leaf)) .leaf)
                   958 (2, [1, 0, 1, 1, 1], (.node .leaf 958 (some (1, [1, 0, 1, 1, 1])) .leaf))
                   .leaf))
             959 (3, [1, 0, 1, 1, 1], (.node .leaf 960 (some (3, [1, 0, 1, 1, 1])) .leaf))
             (.node
                (.node
                   (.node .leaf 1794 (2, [0, 1, 0, 0, 1, 0], (.node .leaf 1800 (some (3, [1, 1, 0, 0, 1, 0])) .leaf)) .leaf)
                   1797 (1, [1, 1, 0, 0, 1, 0], (.node .leaf 1796 (some (3, [0, 1, 0, 0, 1, 0])) .leaf))
                   .leaf)
                1930 (2, [1, 0, 1, 1, 1, 0], (.node .leaf 1930 (some (1, [1, 0, 1, 1, 1, 0])) .leaf))
                (.node .leaf 1931 (3, [1, 0, 1, 1, 1, 0], (.node .leaf 1932 (some (3, [1, 0, 1, 1, 1, 0])) .leaf)) .leaf)))
          2542 (2, [1, 0, 0, 1, 0, 1], (.node .leaf 2585 (some (0, [0, 1, 1, 1, 0, 1])) .leaf))
          (.node
             (.node
                (.node
                   (.node .leaf 2585 (1, [0, 1, 1, 1, 0, 1], (.node .leaf 2542 (some (1, [1, 0, 0, 1, 0, 1])) .leaf)) .leaf)
                   2873 (1, [0, 1, 0, 1, 1, 1], (.node .leaf 2876 (some (3, [0, 1, 0, 1, 1, 1])) .leaf))
                   .leaf)
                2874 (2, [0, 1, 0, 1, 1, 1], (.node .leaf 2880 (some (3, [1, 1, 0, 1, 1, 1])) .leaf))
                (.node
                   (.node .leaf 2877 (1, [1, 1, 0, 1, 1, 1], (.node .leaf 2876 (some (3, [0, 1, 0, 1, 1, 1])) .leaf)) .leaf)
                   4847 (3, [1, 0, 1, 1, 1, 0, 0], (.node .leaf 4848 (some (3, [1, 0, 1, 1, 1, 0, 0])) .leaf))
                   .leaf))
             5381 (1, [0, 0, 1, 0, 0, 1, 0], (.node .leaf 5400 (some (3, [1, 1, 1, 0, 0, 1, 0])) .leaf))
             (.node
                (.node
                   (.node .leaf 5398 (2, [1, 1, 1, 0, 0, 1, 0], (.node .leaf 5381 (some (0, [0, 0, 1, 0, 0, 1, 0])) .leaf)) .leaf)
                   5790 (2, [0, 1, 0, 1, 1, 1, 0], (.node .leaf 5796 (some (3, [1, 1, 0, 1, 1, 1, 0])) .leaf))
                   .leaf)
                5793 (1, [1, 1, 0, 1, 1, 1, 0], (.node .leaf 5792 (some (3, [0, 1, 0, 1, 1, 1, 0])) .leaf))
                (.node .leaf 7762 (2, [1, 0, 1, 1, 1, 0, 1], (.node .leaf 7762 (some (1, [1, 0, 1, 1, 1, 0, 1])) .leaf)) .leaf)))))
    7763 (3, [1, 0, 1, 1, 1, 0, 1], (.node .leaf 7764 (some (3, [1, 0, 1, 1, 1, 0, 1])) .leaf))
    (.node
       (.node
          (.node
             (.node
                (.node
                   (.node .leaf 8621 (1, [0, 0, 1, 0, 1, 1, 1], (.node .leaf 8640 (some (3, [1, 1, 1, 0, 1, 1, 1])) .leaf)) .leaf)
                   8626 (2, [1, 0, 1, 0, 1, 1, 1], (.node .leaf 8621 (some (0, [0, 0, 1, 0, 1, 1, 1])) .leaf))
                   .leaf)
                8638 (2, [1, 1, 1, 0, 1, 1, 1], (.node .leaf 8621 (some (0, [0, 0, 1, 0, 1, 1, 1])) .leaf))
                (.node
                   (.node .leaf 14538 (2, [0, 1, 0, 1, 1, 1, 0, 0], (.node .leaf 14544 (some (3, [1, 1, 0, 1, 1, 1, 0, 0])) .leaf)) .leaf)
                   14541 (1, [1, 1, 0, 1, 1, 1, 0, 0], (.node .leaf 14540 (some (3, [0, 1, 0, 1, 1, 1, 0, 0])) .leaf))
                   .leaf))
             16150 (2, [1, 0, 0, 1, 0, 0, 1, 0], (.node .leaf 16193 (some (0, [0, 1, 1, 1, 0, 0, 1, 0])) .leaf))
             (.node
                (.node
                   (.node .leaf 16193 (1, [0, 1, 1, 1, 0, 0, 1, 0], (.node .leaf 16150 (some (1, [1, 0, 0, 1, 0, 0, 1, 0])) .leaf)) .leaf)
                   17369 (1, [0, 0, 1, 0, 1, 1, 1, 0], (.node .leaf 17388 (some (3, [1, 1, 1, 0, 1, 1, 1, 0])) .leaf))
                   .leaf)
                17386 (2, [1, 1, 1, 0, 1, 1, 1, 0], (.node .leaf 17369 (some (0, [0, 0, 1, 0, 1, 1, 1, 0])) .leaf))
                (.node .leaf 22343 (3, [1, 0, 1, 1, 1, 0, 0, 1], (.node .leaf 22344 (some (3, [1, 0, 1, 1, 1, 0, 0, 1])) .leaf)) .leaf)))
          23285 (1, [0, 1, 0, 1, 1, 1, 0, 1], (.node .leaf 23288 (some (3, [0, 1, 0, 1, 1, 1, 0, 1])) .leaf))
          (.node
             (.node
                (.node
                   (.node .leaf 23286 (2, [0, 1, 0, 1, 1, 1, 0, 1], (.node .leaf 23292 (some (3, [1, 1, 0, 1, 1, 1, 0, 1])) .leaf)) .leaf)
                   23289 (1, [1, 1, 0, 1, 1, 1, 0, 1], (.node .leaf 23288 (some (3, [0, 1, 0, 1, 1, 1, 0, 1])) .leaf))
                   .leaf)
                25259 (3, [1, 0, 1, 1, 1, 0, 1, 1], (.node .leaf 25260 (some (3, [1, 0, 1, 1, 1, 0, 1, 1])) .leaf))
                (.node
                   (.node .leaf 25870 (2, [1, 0, 0, 1, 0, 1, 1, 1], (.node .leaf 25913 (some (0, [0, 1, 1, 1, 0, 1, 1, 1])) .leaf)) .leaf)
                   25877 (1, [0, 1, 0, 1, 0, 1, 1, 1], (.node .leaf 25870 (some (1, [1, 0, 0, 1, 0, 1, 1, 1])) .leaf))
                   .leaf))
             25913 (1, [0, 1, 1, 1, 0, 1, 1, 1], (.node .leaf 25870 (some (1, [1, 0, 0, 1, 0, 1, 1, 1])) .leaf))
             (.node
                (.node
                   (.node .leaf 43613 (1, [0, 0, 1, 0, 1, 1, 1, 0, 0], (.node .leaf 43632 (some (3, [1, 1, 1, 0, 1, 1, 1, 0, 0])) .leaf)) .leaf)
                   43630 (2, [1, 1, 1, 0, 1, 1, 1, 0, 0], (.node .leaf 43613 (some (0, [0, 0, 1, 0, 1, 1, 1, 0, 0])) .leaf))
                   .leaf)
                48586 (2, [1, 0, 1, 1, 1, 0, 0, 1, 0], (.node .leaf 48586 (some (1, [1, 0, 1, 1, 1, 0, 0, 1, 0])) .leaf))
                (.node .leaf 52114 (2, [1, 0, 0, 1, 0, 1, 1, 1, 0], (.node .leaf 52157 (some (0, [0, 1, 1, 1, 0, 1, 1, 1, 0])) .leaf)) .leaf))))
       52157 (1, [0, 1, 1, 1, 0, 1, 1, 1, 0], (.node .leaf 52114 (some (1, [1, 0, 0, 1, 0, 1, 1, 1, 0])) .leaf))
       (.node
          (.node
             (.node
                (.node
                   (.node .leaf 67026 (2, [0, 1, 0, 1, 1, 1, 0, 0, 1], (.node .leaf 67032 (some (3, [1, 1, 0, 1, 1, 1, 0, 0, 1])) .leaf)) .leaf)
                   69857 (1, [0, 0, 1, 0, 1, 1, 1, 0, 1], (.node .leaf 69876 (some (3, [1, 1, 1, 0, 1, 1, 1, 0, 1])) .leaf))
                   .leaf)
                69862 (2, [1, 0, 1, 0, 1, 1, 1, 0, 1], (.node .leaf 69857 (some (0, [0, 0, 1, 0, 1, 1, 1, 0, 1])) .leaf))
                (.node
                   (.node .leaf 69874 (2, [1, 1, 1, 0, 1, 1, 1, 0, 1], (.node .leaf 69857 (some (0, [0, 0, 1, 0, 1, 1, 1, 0, 1])) .leaf)) .leaf)
                   75774 (2, [0, 1, 0, 1, 1, 1, 0, 1, 1], (.node .leaf 75780 (some (3, [1, 1, 0, 1, 1, 1, 0, 1, 1])) .leaf))
                   .leaf))
             77638 (2, [1, 0, 1, 0, 1, 0, 1, 1, 1], (.node .leaf 77746 (some (1, [1, 0, 1, 1, 1, 0, 1, 1, 1])) .leaf))
             (.node
                (.node
                   (.node .leaf 77746 (2, [1, 0, 1, 1, 1, 0, 1, 1, 1], (.node .leaf 77746 (some (1, [1, 0, 1, 1, 1, 0, 1, 1, 1])) .leaf)) .leaf)
                   130846 (2, [1, 0, 0, 1, 0, 1, 1, 1, 0, 0], (.node .leaf 130889 (some (0, [0, 1, 1, 1, 0, 1, 1, 1, 0, 0])) .leaf))
                   .leaf)
                130889 (1, [0, 1, 1, 1, 0, 1, 1, 1, 0, 0], (.node .leaf 130846 (some (1, [1, 0, 0, 1, 0, 1, 1, 1, 0, 0])) .leaf))
                (.node .leaf 156478 (2, [1, 0, 1, 1, 1, 0, 1, 1, 1, 0], (.node .leaf 156478 (some (1, [1, 0, 1, 1, 1, 0, 1, 1, 1, 0])) .leaf)) .leaf)))
          201077 (1, [0, 0, 1, 0, 1, 1, 1, 0, 0, 1], (.node .leaf 201096 (some (3, [1, 1, 1, 0, 1, 1, 1, 0, 0, 1])) .leaf))
          (.node
             (.node
                (.node
                   (.node .leaf 209578 (2, [1, 0, 0, 1, 0, 1, 1, 1, 0, 1], (.node .leaf 209621 (some (0, [0, 1, 1, 1, 0, 1, 1, 1, 0, 1])) .leaf)) .leaf)
                   209585 (1, [0, 1, 0, 1, 0, 1, 1, 1, 0, 1], (.node .leaf 209578 (some (1, [1, 0, 0, 1, 0, 1, 1, 1, 0, 1])) .leaf))
                   .leaf)
                209621 (1, [0, 1, 1, 1, 0, 1, 1, 1, 0, 1], (.node .leaf 209578 (some (1, [1, 0, 0, 1, 0, 1, 1, 1, 0, 1])) .leaf))
                (.node .leaf 227321 (1, [0, 0, 1, 0, 1, 1, 1, 0, 1, 1], (.node .leaf 227340 (some (3, [1, 1, 1, 0, 1, 1, 1, 0, 1, 1])) .leaf)) .leaf))
             392674 (2, [1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0], (.node .leaf 392674 (some (1, [1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0])) .leaf))
             (.node
                (.node
                   (.node .leaf 603238 (2, [1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1], (.node .leaf 603281 (some (0, [0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1])) .leaf)) .leaf)
                   628762 (2, [1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1], (.node .leaf 628870 (some (1, [1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1])) .leaf))
                   .leaf)
                628870 (2, [1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1], (.node .leaf 628870 (some (1, [1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1])) .leaf))
                (.node .leaf 681970 (2, [1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1], (.node .leaf 682013 (some (0, [0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1])) .leaf)) .leaf)))))
  glider := .leaf
  nodes := .node
    (.node
       (.node
          (.node
             (.node
                (.node .leaf 0 (0, [], 1) .leaf)
                1 (1, [], 6)
                .leaf)
             3 (3, [], 2)
             (.node .leaf 4 (0, [0], 1) .leaf))
          57 (1, [1, 0, 0], 5)
          (.node
             (.node
                (.node .leaf 67 (3, [0, 1, 0], 2) .leaf)
                107 (3, [1, 1, 1], 2)
                .leaf)
             196 (0, [0, 0, 1, 0], 1)
             (.node .leaf 316 (0, [0, 1, 1, 1], 1) .leaf)))
       597 (1, [1, 0, 0, 1, 0], 4)
       (.node
          (.node
             (.node
                (.node .leaf 957 (1, [1, 0, 1, 1, 1], 3) .leaf)
                1795 (3, [0, 1, 0, 0, 1, 0], 2)
                .leaf)
             1929 (1, [1, 0, 1, 1, 1, 0], 3)
             (.node .leaf 2875 (3, [0, 1, 0, 1, 1, 1], 2) .leaf))
          5380 (0, [0, 0, 1, 0, 0, 1, 0], 1)
          (.node
             (.node
                (.node .leaf 5791 (3, [0, 1, 0, 1, 1, 1, 0], 2) .leaf)
                8620 (0, [0, 0, 1, 0, 1, 1, 1], 1)
                .leaf)
             8627 (3, [1, 0, 1, 0, 1, 1, 1], 2)
             (.node .leaf 16149 (1, [1, 0, 0, 1, 0, 0, 1, 0], 4) .leaf))))
    17368 (0, [0, 0, 1, 0, 1, 1, 1, 0], 1)
    (.node
       (.node
          (.node
             (.node
                (.node .leaf 25869 (1, [1, 0, 0, 1, 0, 1, 1, 1], 4) .leaf)
                25876 (0, [0, 1, 0, 1, 0, 1, 1, 1], 1)
                .leaf)
             48585 (1, [1, 0, 1, 1, 1, 0, 0, 1, 0], 3)
             (.node .leaf 52113 (1, [1, 0, 0, 1, 0, 1, 1, 1, 0], 4) .leaf))
          77637 (1, [1, 0, 1, 0, 1, 0, 1, 1, 1], 3)
          (.node
             (.node
                (.node .leaf 77745 (1, [1, 0, 1, 1, 1, 0, 1, 1, 1], 3) .leaf)
                145759 (3, [0, 1, 0, 1, 1, 1, 0, 0, 1, 0], 2)
                .leaf)
             156477 (1, [1, 0, 1, 1, 1, 0, 1, 1, 1, 0], 3)
             (.node .leaf 233239 (3, [0, 1, 0, 1, 1, 1, 0, 1, 1, 1], 2) .leaf)))
       392673 (1, [1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0], 3)
       (.node
          (.node
             (.node
                (.node .leaf 437272 (0, [0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0], 1) .leaf)
                469435 (3, [0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0], 2)
                .leaf)
             603237 (1, [1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1], 4)
             (.node .leaf 628761 (1, [1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1], 3) .leaf))
          628869 (1, [1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1], 3)
          (.node
             (.node
                (.node .leaf 681969 (1, [1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1], 4) .leaf)
                681976 (0, [0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1], 1)
                .leaf)
             699712 (0, [0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1], 1)
             (.node .leaf 699719 (3, [1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1], 2) .leaf))))

theorem m4_check : Walk.check m4 m4_cert = true := by decide +kernel

theorem m4_decided : MachineDecidedBy m4 (Walk.decide m4 m4_cert m4_check) :=
  Walk.decided m4_check

/-- Standard-format TM (4, 2): `---1LB_1LA0RC_0RC1RD_1RB0LD` -/
def m5 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | _, _ => .halt

def m5_cert : Walk.Cert 4 2 where
  mirror := false
  K := 7
  esc := []
  tcs := []
  bfuel := 7
  tails := [[], [1]]
  table := .node
    (.node
       (.node .leaf 0 (0, [], (.node (.node .leaf 0 none .leaf) 24 (some (3, [1, 0])) .leaf)) .leaf)
       1 (1, [], (.node (.node .leaf 0 none .leaf) 7 (some (2, [0])) .leaf))
       (.node .leaf 3 (3, [], (.node (.node .leaf 0 none .leaf) 10 (some (1, [1])) .leaf)) .leaf))
    7 (3, [0], (.node .leaf 10 (some (1, [1])) .leaf))
    (.node
       (.node .leaf 8 (0, [1], (.node (.node .leaf 0 none .leaf) 24 (some (3, [1, 0])) .leaf)) .leaf)
       23 (3, [1, 0], (.node .leaf 0 none .leaf))
       .leaf)
  glider := .node
    (.node
       (.node
          (.node .leaf 2 (2, []) .leaf)
          6 (2, [0])
          .leaf)
       18 (2, [0, 0])
       (.node .leaf 54 (2, [0, 0, 0]) .leaf))
    162 (2, [0, 0, 0, 0])
    (.node
       (.node .leaf 486 (2, [0, 0, 0, 0, 0]) .leaf)
       1458 (2, [0, 0, 0, 0, 0, 0])
       (.node .leaf 4374 (2, [0, 0, 0, 0, 0, 0, 0]) .leaf))
  nodes := .node
    (.node .leaf 1 (1, [], 1) .leaf)
    3 (3, [], 2)
    (.node .leaf 9 (1, [1], 1) .leaf)

theorem m5_check : Walk.check m5 m5_cert = true := by decide +kernel

theorem m5_decided : MachineDecidedBy m5 (Walk.decide m5 m5_cert m5_check) :=
  Walk.decided m5_check

/-- Standard-format TM (4, 2): `0LB0RC_1LC---_1RA1RD_1LD1LA` -/
def m6 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .halt
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

def m6_cert : Walk.Cert 4 2 where
  mirror := true
  K := 11
  esc := []
  tcs := []
  bfuel := 24
  tails := [[], [1], [1, 1], [0, 1, 1], [1, 1, 1], [1, 0, 1, 1], [1, 1, 1, 1]]
  table := .node
    (.node
       (.node
          (.node
             (.node
                (.node .leaf 0 (0, [], (.node (.node (.node (.node .leaf 0 none .leaf) 6 (some (1, [0])) .leaf) 102 (some (1, [0, 1, 1])) (.node (.node .leaf 311 (some (2, [1, 0, 1, 1])) .leaf) 2903 (some (2, [1, 0, 1, 1, 1, 1])) .leaf)) 8742 (some (1, [0, 1, 1, 1, 1, 1, 1])) (.node (.node (.node .leaf 26231 (some (2, [1, 0, 1, 1, 1, 1, 1, 1])) .leaf) 236183 (some (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf) 708575 (some (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1])) (.node .leaf 708582 (some (1, [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf)))) .leaf)
                2 (2, [], (.node (.node (.node (.node .leaf 0 none .leaf) 33 (some (0, [1, 1])) .leaf) 102 (some (1, [0, 1, 1])) (.node (.node .leaf 311 (some (2, [1, 0, 1, 1])) .leaf) 966 (some (1, [0, 1, 1, 1, 1])) .leaf)) 8742 (some (1, [0, 1, 1, 1, 1, 1, 1])) (.node (.node (.node .leaf 26231 (some (2, [1, 0, 1, 1, 1, 1, 1, 1])) .leaf) 78726 (some (1, [0, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf) 708575 (some (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1])) (.node .leaf 708582 (some (1, [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf))))
                (.node .leaf 3 (3, [], (.node (.node .leaf 9 (some (0, [1])) .leaf) 12 (some (3, [1])) .leaf)) .leaf))
             6 (2, [0], (.node (.node (.node .leaf 0 none .leaf) 966 (some (1, [0, 1, 1, 1, 1])) .leaf) 8742 (some (1, [0, 1, 1, 1, 1, 1, 1])) (.node (.node .leaf 78726 (some (1, [0, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf) 708582 (some (1, [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf)))
             (.node
                (.node .leaf 8 (0, [1], (.node (.node (.node (.node .leaf 0 none .leaf) 102 (some (1, [0, 1, 1])) .leaf) 311 (some (2, [1, 0, 1, 1])) (.node .leaf 2903 (some (2, [1, 0, 1, 1, 1, 1])) .leaf)) 8742 (some (1, [0, 1, 1, 1, 1, 1, 1])) (.node (.node (.node .leaf 26231 (some (2, [1, 0, 1, 1, 1, 1, 1, 1])) .leaf) 236183 (some (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf) 708575 (some (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1])) (.node .leaf 708582 (some (1, [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf)))) .leaf)
                10 (2, [1], (.node (.node (.node (.node .leaf 0 none .leaf) 33 (some (0, [1, 1])) .leaf) 102 (some (1, [0, 1, 1])) (.node .leaf 311 (some (2, [1, 0, 1, 1])) .leaf)) 8742 (some (1, [0, 1, 1, 1, 1, 1, 1])) (.node (.node .leaf 26231 (some (2, [1, 0, 1, 1, 1, 1, 1, 1])) .leaf) 708575 (some (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1])) (.node .leaf 708582 (some (1, [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf))))
                .leaf))
          11 (3, [1], (.node .leaf 9 (some (0, [1])) .leaf))
          (.node
             (.node
                (.node .leaf 20 (0, [1, 0], (.node (.node (.node .leaf 0 none .leaf) 2903 (some (2, [1, 0, 1, 1, 1, 1])) .leaf) 26231 (some (2, [1, 0, 1, 1, 1, 1, 1, 1])) (.node (.node .leaf 236183 (some (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf) 708575 (some (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf))) .leaf)
                32 (0, [1, 1], (.node (.node (.node .leaf 0 none .leaf) 102 (some (1, [0, 1, 1])) (.node .leaf 311 (some (2, [1, 0, 1, 1])) .leaf)) 8742 (some (1, [0, 1, 1, 1, 1, 1, 1])) (.node (.node .leaf 26231 (some (2, [1, 0, 1, 1, 1, 1, 1, 1])) .leaf) 708575 (some (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1])) (.node .leaf 708582 (some (1, [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf))))
                .leaf)
             34 (2, [1, 1], (.node (.node (.node .leaf 0 none .leaf) 102 (some (1, [0, 1, 1])) (.node .leaf 311 (some (2, [1, 0, 1, 1])) .leaf)) 8742 (some (1, [0, 1, 1, 1, 1, 1, 1])) (.node (.node .leaf 26231 (some (2, [1, 0, 1, 1, 1, 1, 1, 1])) .leaf) 708575 (some (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1])) (.node .leaf 708582 (some (1, [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf))))
             (.node
                (.node .leaf 35 (3, [1, 1], (.node .leaf 33 (some (0, [1, 1])) .leaf)) .leaf)
                102 (2, [0, 1, 1], (.node (.node (.node .leaf 0 none .leaf) 966 (some (1, [0, 1, 1, 1, 1])) .leaf) 78726 (some (1, [0, 1, 1, 1, 1, 1, 1, 1, 1])) (.node .leaf 708582 (some (1, [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf)))
                .leaf)))
       103 (3, [0, 1, 1], (.node .leaf 108 (some (3, [1, 1, 1])) .leaf))
       (.node
          (.node
             (.node
                (.node .leaf 106 (2, [1, 1, 1], (.node (.node (.node .leaf 0 none .leaf) 311 (some (2, [1, 0, 1, 1])) (.node .leaf 8742 (some (1, [0, 1, 1, 1, 1, 1, 1])) .leaf)) 26231 (some (2, [1, 0, 1, 1, 1, 1, 1, 1])) (.node (.node .leaf 708575 (some (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf) 708582 (some (1, [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf))) .leaf)
                107 (3, [1, 1, 1], (.node .leaf 105 (some (0, [1, 1, 1])) .leaf))
                (.node .leaf 308 (0, [1, 0, 1, 1], (.node (.node (.node .leaf 0 none .leaf) 2903 (some (2, [1, 0, 1, 1, 1, 1])) .leaf) 236183 (some (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1])) (.node .leaf 708575 (some (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf))) .leaf))
             310 (2, [1, 0, 1, 1], (.node .leaf 321 (some (0, [1, 1, 1, 1])) .leaf))
             (.node
                (.node .leaf 311 (3, [1, 0, 1, 1], (.node .leaf 309 (some (0, [1, 0, 1, 1])) .leaf)) .leaf)
                320 (0, [1, 1, 1, 1], (.node (.node (.node .leaf 0 none .leaf) 8742 (some (1, [0, 1, 1, 1, 1, 1, 1])) .leaf) 26231 (some (2, [1, 0, 1, 1, 1, 1, 1, 1])) (.node (.node .leaf 708575 (some (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf) 708582 (some (1, [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf)))
                .leaf))
          322 (2, [1, 1, 1, 1], (.node (.node (.node .leaf 0 none .leaf) 8742 (some (1, [0, 1, 1, 1, 1, 1, 1])) .leaf) 26231 (some (2, [1, 0, 1, 1, 1, 1, 1, 1])) (.node (.node .leaf 708575 (some (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf) 708582 (some (1, [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf)))
          (.node
             (.node
                (.node .leaf 323 (3, [1, 1, 1, 1], (.node .leaf 321 (some (0, [1, 1, 1, 1])) .leaf)) .leaf)
                966 (2, [0, 1, 1, 1, 1], (.node (.node .leaf 0 none .leaf) 78726 (some (1, [0, 1, 1, 1, 1, 1, 1, 1, 1])) (.node .leaf 708582 (some (1, [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf)))
                .leaf)
             967 (3, [0, 1, 1, 1, 1], (.node .leaf 972 (some (3, [1, 1, 1, 1, 1])) .leaf))
             (.node
                (.node .leaf 970 (2, [1, 1, 1, 1, 1], (.node (.node .leaf 0 none .leaf) 26231 (some (2, [1, 0, 1, 1, 1, 1, 1, 1])) (.node .leaf 708575 (some (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf))) .leaf)
                971 (3, [1, 1, 1, 1, 1], (.node .leaf 969 (some (0, [1, 1, 1, 1, 1])) .leaf))
                .leaf))))
    2900 (0, [1, 0, 1, 1, 1, 1], (.node (.node .leaf 0 none .leaf) 236183 (some (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1])) (.node .leaf 708575 (some (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf)))
    (.node
       (.node
          (.node
             (.node
                (.node .leaf 2902 (2, [1, 0, 1, 1, 1, 1], (.node .leaf 2913 (some (0, [1, 1, 1, 1, 1, 1])) .leaf)) .leaf)
                2903 (3, [1, 0, 1, 1, 1, 1], (.node .leaf 2901 (some (0, [1, 0, 1, 1, 1, 1])) .leaf))
                (.node .leaf 2912 (0, [1, 1, 1, 1, 1, 1], (.node .leaf 0 none .leaf)) .leaf))
             2914 (2, [1, 1, 1, 1, 1, 1], (.node .leaf 0 none .leaf))
             (.node
                (.node .leaf 2915 (3, [1, 1, 1, 1, 1, 1], (.node .leaf 2913 (some (0, [1, 1, 1, 1, 1, 1])) .leaf)) .leaf)
                8742 (2, [0, 1, 1, 1, 1, 1, 1], (.node .leaf 0 none .leaf))
                .leaf))
          8743 (3, [0, 1, 1, 1, 1, 1, 1], (.node .leaf 8748 (some (3, [1, 1, 1, 1, 1, 1, 1])) .leaf))
          (.node
             (.node
                (.node .leaf 8746 (2, [1, 1, 1, 1, 1, 1, 1], (.node .leaf 0 none .leaf)) .leaf)
                8747 (3, [1, 1, 1, 1, 1, 1, 1], (.node .leaf 8745 (some (0, [1, 1, 1, 1, 1, 1, 1])) .leaf))
                .leaf)
             26228 (0, [1, 0, 1, 1, 1, 1, 1, 1], (.node .leaf 0 none .leaf))
             (.node
                (.node .leaf 26230 (2, [1, 0, 1, 1, 1, 1, 1, 1], (.node .leaf 26241 (some (0, [1, 1, 1, 1, 1, 1, 1, 1])) .leaf)) .leaf)
                26231 (3, [1, 0, 1, 1, 1, 1, 1, 1], (.node .leaf 26229 (some (0, [1, 0, 1, 1, 1, 1, 1, 1])) .leaf))
                .leaf)))
       26240 (0, [1, 1, 1, 1, 1, 1, 1, 1], (.node .leaf 0 none .leaf))
       (.node
          (.node
             (.node
                (.node .leaf 26242 (2, [1, 1, 1, 1, 1, 1, 1, 1], (.node .leaf 0 none .leaf)) .leaf)
                78726 (2, [0, 1, 1, 1, 1, 1, 1, 1, 1], (.node .leaf 0 none .leaf))
                (.node .leaf 78727 (3, [0, 1, 1, 1, 1, 1, 1, 1, 1], (.node .leaf 78732 (some (3, [1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf)) .leaf))
             78728 (0, [1, 1, 1, 1, 1, 1, 1, 1, 1], (.node .leaf 0 none .leaf))
             (.node
                (.node .leaf 236180 (0, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1], (.node .leaf 0 none .leaf)) .leaf)
                236182 (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1], (.node .leaf 236193 (some (0, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf))
                .leaf))
          236183 (3, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1], (.node .leaf 236181 (some (0, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf))
          (.node
             (.node
                (.node .leaf 236190 (2, [0, 1, 1, 1, 1, 1, 1, 1, 1, 1], (.node .leaf 0 none .leaf)) .leaf)
                236191 (3, [0, 1, 1, 1, 1, 1, 1, 1, 1, 1], (.node .leaf 236196 (some (3, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf))
                .leaf)
             708572 (0, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], (.node .leaf 0 none .leaf))
             (.node
                (.node .leaf 708574 (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], (.node .leaf 708585 (some (0, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf)) .leaf)
                708575 (3, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], (.node .leaf 708573 (some (0, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1])) .leaf))
                .leaf))))
  glider := .node
    (.node
       (.node
          (.node .leaf 3 (3, []) .leaf)
          11 (3, [1])
          (.node .leaf 35 (3, [1, 1]) .leaf))
       107 (3, [1, 1, 1])
       (.node
          (.node .leaf 323 (3, [1, 1, 1, 1]) .leaf)
          971 (3, [1, 1, 1, 1, 1])
          .leaf))
    2915 (3, [1, 1, 1, 1, 1, 1])
    (.node
       (.node
          (.node .leaf 8747 (3, [1, 1, 1, 1, 1, 1, 1]) .leaf)
          26243 (3, [1, 1, 1, 1, 1, 1, 1, 1])
          .leaf)
       78731 (3, [1, 1, 1, 1, 1, 1, 1, 1, 1])
       (.node
          (.node .leaf 236195 (3, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) .leaf)
          708587 (3, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
          .leaf))
  nodes := .node
    (.node
       (.node
          (.node .leaf 0 (0, [], 5) .leaf)
          1 (1, [], 6)
          (.node .leaf 2 (2, [], 5) .leaf))
       5 (1, [0], 4)
       (.node
          (.node .leaf 10 (2, [1], 5) .leaf)
          22 (2, [1, 0], 3)
          (.node .leaf 965 (1, [0, 1, 1, 1, 1], 4) .leaf)))
    2902 (2, [1, 0, 1, 1, 1, 1], 3)
    (.node
       (.node
          (.node .leaf 8741 (1, [0, 1, 1, 1, 1, 1, 1], 2) .leaf)
          26230 (2, [1, 0, 1, 1, 1, 1, 1, 1], 1)
          (.node .leaf 78725 (1, [0, 1, 1, 1, 1, 1, 1, 1, 1], 2) .leaf))
       236182 (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1], 1)
       (.node
          (.node .leaf 708574 (2, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1) .leaf)
          708581 (1, [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2)
          .leaf))

theorem m6_check : Walk.check m6 m6_cert = true := by decide +kernel

theorem m6_decided : MachineDecidedBy m6 (Walk.decide m6 m6_cert m6_check) :=
  Walk.decided m6_check

/-- Standard-format TM (4, 2): `0LB---_0LC0LD_1RC0RD_1LA0RD` -/
def m7 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

def m7_cert : Walk.Cert 4 2 where
  mirror := false
  K := 7
  esc := []
  tcs := [(0, [1, 0, 0, 1, 0, 1, 0, 1], 14), (1, [0, 1, 0, 0, 1, 0, 1, 0], 14), (2, [0, 0, 1, 0, 0, 1, 0, 1], 14), (3, [0, 0, 1, 0, 1, 0, 1, 0], 14)]
  bfuel := 25
  tails := [[], [1], [0, 1], [1, 1], [0, 1, 1], [1, 1, 1], [0, 1, 1, 1], [1, 1, 1, 1]]
  table := .node
    (.node
       (.node
          (.node .leaf 0 (0, [], (.node (.node .leaf 0 none .leaf) 107 (some (2, [1, 1, 1])) .leaf)) .leaf)
          1 (1, [], (.node (.node .leaf 0 none .leaf) 35 (some (2, [1, 1])) (.node .leaf 320 (some (3, [0, 1, 1, 1])) .leaf)))
          .leaf)
       2 (2, [], (.node (.node .leaf 8 (some (3, [0])) .leaf) 11 (some (2, [1])) .leaf))
       (.node
          (.node .leaf 3 (3, [], (.node (.node .leaf 0 none .leaf) 8 (some (3, [0])) (.node .leaf 320 (some (3, [0, 1, 1, 1])) .leaf))) .leaf)
          4 (0, [0], (.node (.node .leaf 0 none .leaf) 107 (some (2, [1, 1, 1])) .leaf))
          .leaf))
    9 (1, [1], (.node (.node .leaf 0 none .leaf) 320 (some (3, [0, 1, 1, 1])) .leaf))
    (.node
       (.node
          (.node .leaf 28 (0, [0, 1], (.node .leaf 0 none .leaf)) .leaf)
          35 (3, [1, 1], (.node .leaf 32 (some (3, [0, 1])) .leaf))
          .leaf)
       105 (1, [1, 1, 1], (.node .leaf 0 none .leaf))
       (.node .leaf 316 (0, [0, 1, 1, 1], (.node .leaf 0 none .leaf)) .leaf))
  glider := .node
    (.node
       (.node
          (.node .leaf 2 (2, []) .leaf)
          10 (2, [1])
          .leaf)
       34 (2, [1, 1])
       (.node .leaf 106 (2, [1, 1, 1]) .leaf))
    322 (2, [1, 1, 1, 1])
    (.node
       (.node .leaf 970 (2, [1, 1, 1, 1, 1]) .leaf)
       2914 (2, [1, 1, 1, 1, 1, 1])
       (.node .leaf 8746 (2, [1, 1, 1, 1, 1, 1, 1]) .leaf))
  nodes := .node
    (.node .leaf 3 (3, [], 2) .leaf)
    319 (3, [0, 1, 1, 1], 1)
    .leaf

theorem m7_check : Walk.check m7 m7_cert = true := by decide +kernel

theorem m7_decided : MachineDecidedBy m7 (Walk.decide m7 m7_cert m7_check) :=
  Walk.decided m7_check

end Decidability.WalkSamples
