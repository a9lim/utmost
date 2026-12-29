import Utmost.ExtentEsc

/-!
# The extent family with a key whose visits never come back

`Utmost.ExtentEsc` is the extent family with a list of keys of the table that
have no outcomes: the table covers every visit that halts or comes back, so
the visits on the words such a key describes do neither, and the measure of
visits need not fall at a sub-visit on one of them
(`decidability/targets/4x2-precision.md`, sections 4 to 6). The certificate
is what `decidability/docket4x2/esccert.py` emits, and the check runs in the
kernel. No frontier cell rests on this file.

`m0` is the `(4, 2)` core machine `---0LB_1LC1LB_1LA0RD_1RD1RC`, a hole of
`Decidability.M4N2.ByCore` until this family (`decidability/data/4x2-escape-pass.tsv`).
Its certificate is for its mirror image, with the classes of the tail language
(`decidability/docket4x2/tailcert.py`) at `K = 3`, and lists one key: `D` on a
word that starts `110` and goes on in class 1. From `D` on such a word the
visit either runs off the far end over blanks for ever, or shifts the word one
cell further on and starts again from `D` on all of it, nested inside itself
(on `1101`, after 8 steps). The key calls itself, so `Utmost.Extent` finds a call
cycle with no descent; here the call is let through, and the decider stops
when a visit from `D` on such a word starts.

`lake build ExtentEscBatch` checks every machine of the pass list the same
way; its modules are emitted, not committed (`ExtentEscBatch.lean`).
-/

set_option maxRecDepth 100000

namespace Decidability.ExtentEscSamples

open Utmost

/-- Standard-format TM (4, 2): `---0LB_1LC1LB_1LA0RD_1RD1RC` -/
def m0 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | _, _ => .halt

def m0_cert : Extent.Cert 4 2 where
  mirror := true
  K := 3
  cap := 4
  fuel := 3
  esc := [3]
  tcs := []
  bfuel := 12
  B := 39
  dfa := ⟨[[0, 1], [2, 3], [8, 5], [4, 3], [8, 6], [8, 7], [8, 1], [8, 8], [8, 8]]⟩
  tl := [1, 2, 3, 4, 5, 6, 7]
  wt := []
  wv := false
  scale := 0
  sim := 3
  table := .node
    (.node
       (.node
          (.node
             (.node
                (.node
                   (.node .leaf 18 (2, ([], 0), (.node .leaf 362 ((some (0, ([1], 0), 1)), none) .leaf)) .leaf)
                   19 (2, ([], 1), (.node .leaf 4246 ((some (2, ([1, 0, 1], 3), 0)), none) .leaf))
                   (.node .leaf 20 (2, ([], 2), (.node .leaf 366 ((some (0, ([1], 1), 0)), none) .leaf)) .leaf))
                21 (2, ([], 3), (.node (.node (.node .leaf 3076 ((some (0, ([1, 1, 0], 3), 0)), none) .leaf) 3077 ((some (0, ([1, 1, 0], 3), 1)), none) .leaf) 4232 ((some (2, ([1, 0, 1], 0), 1)), none) (.node (.node .leaf 4261 ((some (2, ([1, 0, 1], 6), 0)), none) .leaf) 4262 ((some (2, ([1, 0, 1], 6), 1)), none) .leaf)))
                (.node
                   (.node .leaf 22 (2, ([], 4), (.node .leaf 376 ((some (0, ([1], 3), 0)), none) .leaf)) .leaf)
                   23 (2, ([], 5), (.node (.node .leaf 3156 ((some (2, ([1, 1, 0], 1), 0)), none) .leaf) 3157 ((some (2, ([1, 1, 0], 1), 1)), none) .leaf))
                   (.node .leaf 24 (2, ([], 6), (.node (.node (.node .leaf 3076 ((some (0, ([1, 1, 0], 3), 0)), none) .leaf) 3077 ((some (0, ([1, 1, 0], 3), 1)), none) .leaf) 3156 ((some (2, ([1, 1, 0], 1), 0)), none) (.node .leaf 3157 ((some (2, ([1, 1, 0], 1), 1)), none) .leaf))) .leaf)))
             25 (2, ([], 7), (.node .leaf 4236 ((some (2, ([1, 0, 1], 1), 0)), none) .leaf))
             (.node
                (.node
                   (.node .leaf 26 (2, ([], 8), (.node (.node (.node (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 371 ((some (0, ([1], 2), 0)), none) .leaf) 381 ((some (0, ([1], 4), 0)), none) (.node (.node .leaf 386 ((some (0, ([1], 5), 0)), none) .leaf) 391 ((some (0, ([1], 6), 0)), none) .leaf)) 396 ((some (0, ([1], 7), 0)), none) (.node (.node (.node .leaf 401 ((some (0, ([1], 8), 0)), none) .leaf) 3066 ((some (0, ([1, 1, 0], 1), 0)), none) .leaf) 3067 ((some (0, ([1, 1, 0], 1), 1)), none) (.node .leaf 3068 ((some (0, ([1, 1, 0], 1), 2)), none) .leaf))) 3069 ((some (0, ([1, 1, 0], 1), 3)), none) (.node (.node (.node (.node .leaf 3070 ((some (0, ([1, 1, 0], 1), 4)), none) .leaf) 3076 ((some (0, ([1, 1, 0], 3), 0)), none) .leaf) 3077 ((some (0, ([1, 1, 0], 3), 1)), none) (.node (.node .leaf 3078 ((some (0, ([1, 1, 0], 3), 2)), none) .leaf) 3079 ((some (0, ([1, 1, 0], 3), 3)), none) .leaf)) 3080 ((some (0, ([1, 1, 0], 3), 4)), none) (.node (.node (.node .leaf 3096 ((some (0, ([1, 1, 0], 7), 0)), none) .leaf) 3097 ((some (0, ([1, 1, 0], 7), 1)), none) .leaf) 3098 ((some (0, ([1, 1, 0], 7), 2)), none) (.node .leaf 3099 ((some (0, ([1, 1, 0], 7), 3)), none) .leaf)))) 3100 ((some (0, ([1, 1, 0], 7), 4)), none) (.node (.node (.node (.node (.node .leaf 3101 ((some (0, ([1, 1, 0], 8), 0)), none) .leaf) 3102 ((some (0, ([1, 1, 0], 8), 1)), none) .leaf) 3103 ((some (0, ([1, 1, 0], 8), 2)), none) (.node (.node .leaf 3104 ((some (0, ([1, 1, 0], 8), 3)), none) .leaf) 3105 ((some (0, ([1, 1, 0], 8), 4)), none) .leaf)) 3156 ((some (2, ([1, 1, 0], 1), 0)), none) (.node (.node (.node .leaf 3157 ((some (2, ([1, 1, 0], 1), 1)), none) .leaf) 3158 ((some (2, ([1, 1, 0], 1), 2)), none) .leaf) 3159 ((some (2, ([1, 1, 0], 1), 3)), none) (.node .leaf 3160 ((some (2, ([1, 1, 0], 1), 4)), none) .leaf))) 3166 ((some (2, ([1, 1, 0], 3), 0)), none) (.node (.node (.node (.node .leaf 3176 ((some (2, ([1, 1, 0], 5), 0)), none) .leaf) 3181 ((some (2, ([1, 1, 0], 6), 0)), none) .leaf) 3186 ((some (2, ([1, 1, 0], 7), 0)), none) (.node (.node .leaf 3187 ((some (2, ([1, 1, 0], 7), 1)), none) .leaf) 3188 ((some (2, ([1, 1, 0], 7), 2)), none) .leaf)) 3189 ((some (2, ([1, 1, 0], 7), 3)), none) (.node (.node (.node .leaf 3190 ((some (2, ([1, 1, 0], 7), 4)), none) .leaf) 3191 ((some (2, ([1, 1, 0], 8), 0)), none) .leaf) 3192 ((some (2, ([1, 1, 0], 8), 1)), none) (.node .leaf 3193 ((some (2, ([1, 1, 0], 8), 2)), none) .leaf))))) 3194 ((some (2, ([1, 1, 0], 8), 3)), none) (.node (.node (.node (.node (.node (.node .leaf 3195 ((some (2, ([1, 1, 0], 8), 4)), none) .leaf) 4241 ((some (2, ([1, 0, 1], 2), 0)), none) .leaf) 4251 ((some (2, ([1, 0, 1], 4), 0)), none) (.node (.node .leaf 4256 ((some (2, ([1, 0, 1], 5), 0)), none) .leaf) 4257 ((some (2, ([1, 0, 1], 5), 1)), none) .leaf)) 4258 ((some (2, ([1, 0, 1], 5), 2)), none) (.node (.node (.node .leaf 4259 ((some (2, ([1, 0, 1], 5), 3)), none) .leaf) 4260 ((some (2, ([1, 0, 1], 5), 4)), none) .leaf) 4261 ((some (2, ([1, 0, 1], 6), 0)), none) (.node .leaf 4262 ((some (2, ([1, 0, 1], 6), 1)), none) .leaf))) 4263 ((some (2, ([1, 0, 1], 6), 2)), none) (.node (.node (.node (.node .leaf 4264 ((some (2, ([1, 0, 1], 6), 3)), none) .leaf) 4265 ((some (2, ([1, 0, 1], 6), 4)), none) .leaf) 4266 ((some (2, ([1, 0, 1], 7), 0)), none) (.node (.node .leaf 4271 ((some (2, ([1, 0, 1], 8), 0)), none) .leaf) 4272 ((some (2, ([1, 0, 1], 8), 1)), none) .leaf)) 4273 ((some (2, ([1, 0, 1], 8), 2)), none) (.node (.node (.node .leaf 4274 ((some (2, ([1, 0, 1], 8), 3)), none) .leaf) 4275 ((some (2, ([1, 0, 1], 8), 4)), none) .leaf) 4776 ((some (2, ([1, 1, 1], 1), 0)), none) (.node .leaf 4781 ((some (2, ([1, 1, 1], 2), 0)), none) .leaf)))) 4782 ((some (2, ([1, 1, 1], 2), 1)), none) (.node (.node (.node (.node (.node .leaf 4783 ((some (2, ([1, 1, 1], 2), 2)), none) .leaf) 4784 ((some (2, ([1, 1, 1], 2), 3)), none) .leaf) 4785 ((some (2, ([1, 1, 1], 2), 4)), none) (.node (.node .leaf 4786 ((some (2, ([1, 1, 1], 3), 0)), none) .leaf) 4791 ((some (2, ([1, 1, 1], 4), 0)), none) .leaf)) 4796 ((some (2, ([1, 1, 1], 5), 0)), none) (.node (.node (.node .leaf 4797 ((some (2, ([1, 1, 1], 5), 1)), none) .leaf) 4798 ((some (2, ([1, 1, 1], 5), 2)), none) .leaf) 4799 ((some (2, ([1, 1, 1], 5), 3)), none) (.node .leaf 4800 ((some (2, ([1, 1, 1], 5), 4)), none) .leaf))) 4801 ((some (2, ([1, 1, 1], 6), 0)), none) (.node (.node (.node (.node .leaf 4806 ((some (2, ([1, 1, 1], 7), 0)), none) .leaf) 4807 ((some (2, ([1, 1, 1], 7), 1)), none) .leaf) 4808 ((some (2, ([1, 1, 1], 7), 2)), none) (.node (.node .leaf 4809 ((some (2, ([1, 1, 1], 7), 3)), none) .leaf) 4810 ((some (2, ([1, 1, 1], 7), 4)), none) .leaf)) 4811 ((some (2, ([1, 1, 1], 8), 0)), none) (.node (.node (.node .leaf 4812 ((some (2, ([1, 1, 1], 8), 1)), none) .leaf) 4813 ((some (2, ([1, 1, 1], 8), 2)), none) .leaf) 4814 ((some (2, ([1, 1, 1], 8), 3)), none) (.node .leaf 4815 ((some (2, ([1, 1, 1], 8), 4)), none) .leaf))))))) .leaf)
                   27 (3, ([], 0), .leaf)
                   (.node .leaf 28 (3, ([], 1), (.node (.node .leaf 1307 ((some (1, ([0, 1], 0), 1)), none) .leaf) 4566 ((some (1, ([0, 1, 1], 4), 0)), none) (.node .leaf 4567 ((some (1, ([0, 1, 1], 4), 1)), none) .leaf))) .leaf))
                29 (3, ([], 2), (.node (.node .leaf 4187 ((some (1, ([1, 0, 1], 0), 1)), none) .leaf) 4216 ((some (1, ([1, 0, 1], 6), 0)), none) (.node .leaf 4217 ((some (1, ([1, 0, 1], 6), 1)), none) .leaf)))
                (.node
                   (.node .leaf 30 (3, ([], 3), (.node (.node (.node .leaf 4236 ((some (2, ([1, 0, 1], 1), 0)), none) .leaf) 4237 ((some (2, ([1, 0, 1], 1), 1)), none) .leaf) 4246 ((some (2, ([1, 0, 1], 3), 0)), none) (.node (.node .leaf 4566 ((some (1, ([0, 1, 1], 4), 0)), none) .leaf) 4567 ((some (1, ([0, 1, 1], 4), 1)), none) .leaf))) .leaf)
                   31 (3, ([], 4), (.node (.node (.node .leaf 4216 ((some (1, ([1, 0, 1], 6), 0)), none) .leaf) 4217 ((some (1, ([1, 0, 1], 6), 1)), none) .leaf) 4246 ((some (2, ([1, 0, 1], 3), 0)), none) (.node .leaf 4247 ((some (2, ([1, 0, 1], 3), 1)), none) .leaf)))
                   .leaf)))
          32 (3, ([], 5), (.node .leaf 1311 ((some (1, ([0, 1], 1), 0)), none) .leaf))
          (.node
             (.node
                (.node
                   (.node .leaf 33 (3, ([], 6), (.node .leaf 1321 ((some (1, ([0, 1], 3), 0)), none) .leaf)) .leaf)
                   34 (3, ([], 7), .leaf)
                   (.node .leaf 35 (3, ([], 8), (.node (.node (.node (.node (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 1316 ((some (1, ([0, 1], 2), 0)), none) .leaf) 1326 ((some (1, ([0, 1], 4), 0)), none) (.node .leaf 1331 ((some (1, ([0, 1], 5), 0)), none) .leaf)) 1336 ((some (1, ([0, 1], 6), 0)), none) (.node (.node .leaf 1341 ((some (1, ([0, 1], 7), 0)), none) .leaf) 1346 ((some (1, ([0, 1], 8), 0)), none) (.node .leaf 3066 ((some (0, ([1, 1, 0], 1), 0)), none) .leaf))) 3067 ((some (0, ([1, 1, 0], 1), 1)), none) (.node (.node (.node .leaf 3068 ((some (0, ([1, 1, 0], 1), 2)), none) .leaf) 3069 ((some (0, ([1, 1, 0], 1), 3)), none) (.node .leaf 3070 ((some (0, ([1, 1, 0], 1), 4)), none) .leaf)) 3076 ((some (0, ([1, 1, 0], 3), 0)), none) (.node (.node .leaf 3077 ((some (0, ([1, 1, 0], 3), 1)), none) .leaf) 3078 ((some (0, ([1, 1, 0], 3), 2)), none) (.node .leaf 3079 ((some (0, ([1, 1, 0], 3), 3)), none) .leaf)))) 3080 ((some (0, ([1, 1, 0], 3), 4)), none) (.node (.node (.node (.node (.node .leaf 3096 ((some (0, ([1, 1, 0], 7), 0)), none) .leaf) 3097 ((some (0, ([1, 1, 0], 7), 1)), none) .leaf) 3098 ((some (0, ([1, 1, 0], 7), 2)), none) (.node .leaf 3099 ((some (0, ([1, 1, 0], 7), 3)), none) .leaf)) 3100 ((some (0, ([1, 1, 0], 7), 4)), none) (.node (.node .leaf 3101 ((some (0, ([1, 1, 0], 8), 0)), none) .leaf) 3102 ((some (0, ([1, 1, 0], 8), 1)), none) (.node .leaf 3103 ((some (0, ([1, 1, 0], 8), 2)), none) .leaf))) 3104 ((some (0, ([1, 1, 0], 8), 3)), none) (.node (.node (.node .leaf 3105 ((some (0, ([1, 1, 0], 8), 4)), none) .leaf) 3111 ((some (1, ([1, 1, 0], 1), 0)), none) (.node .leaf 3112 ((some (1, ([1, 1, 0], 1), 1)), none) .leaf)) 3113 ((some (1, ([1, 1, 0], 1), 2)), none) (.node (.node .leaf 3114 ((some (1, ([1, 1, 0], 1), 3)), none) .leaf) 3115 ((some (1, ([1, 1, 0], 1), 4)), none) (.node .leaf 3121 ((some (1, ([1, 1, 0], 3), 0)), none) .leaf))))) 3131 ((some (1, ([1, 1, 0], 5), 0)), none) (.node (.node (.node (.node (.node (.node .leaf 3136 ((some (1, ([1, 1, 0], 6), 0)), none) .leaf) 3141 ((some (1, ([1, 1, 0], 7), 0)), none) .leaf) 3142 ((some (1, ([1, 1, 0], 7), 1)), none) (.node .leaf 3143 ((some (1, ([1, 1, 0], 7), 2)), none) .leaf)) 3144 ((some (1, ([1, 1, 0], 7), 3)), none) (.node (.node .leaf 3145 ((some (1, ([1, 1, 0], 7), 4)), none) .leaf) 3146 ((some (1, ([1, 1, 0], 8), 0)), none) (.node .leaf 3147 ((some (1, ([1, 1, 0], 8), 1)), none) .leaf))) 3148 ((some (1, ([1, 1, 0], 8), 2)), none) (.node (.node (.node .leaf 3149 ((some (1, ([1, 1, 0], 8), 3)), none) .leaf) 3150 ((some (1, ([1, 1, 0], 8), 4)), none) (.node .leaf 4191 ((some (1, ([1, 0, 1], 1), 0)), none) .leaf)) 4196 ((some (1, ([1, 0, 1], 2), 0)), none) (.node (.node .leaf 4201 ((some (1, ([1, 0, 1], 3), 0)), none) .leaf) 4206 ((some (1, ([1, 0, 1], 4), 0)), none) (.node .leaf 4211 ((some (1, ([1, 0, 1], 5), 0)), none) .leaf)))) 4212 ((some (1, ([1, 0, 1], 5), 1)), none) (.node (.node (.node (.node (.node .leaf 4213 ((some (1, ([1, 0, 1], 5), 2)), none) .leaf) 4214 ((some (1, ([1, 0, 1], 5), 3)), none) .leaf) 4215 ((some (1, ([1, 0, 1], 5), 4)), none) (.node .leaf 4216 ((some (1, ([1, 0, 1], 6), 0)), none) .leaf)) 4217 ((some (1, ([1, 0, 1], 6), 1)), none) (.node (.node .leaf 4218 ((some (1, ([1, 0, 1], 6), 2)), none) .leaf) 4219 ((some (1, ([1, 0, 1], 6), 3)), none) (.node .leaf 4220 ((some (1, ([1, 0, 1], 6), 4)), none) .leaf))) 4221 ((some (1, ([1, 0, 1], 7), 0)), none) (.node (.node (.node .leaf 4226 ((some (1, ([1, 0, 1], 8), 0)), none) .leaf) 4227 ((some (1, ([1, 0, 1], 8), 1)), none) (.node .leaf 4228 ((some (1, ([1, 0, 1], 8), 2)), none) .leaf)) 4229 ((some (1, ([1, 0, 1], 8), 3)), none) (.node (.node .leaf 4230 ((some (1, ([1, 0, 1], 8), 4)), none) .leaf) 4236 ((some (2, ([1, 0, 1], 1), 0)), none) (.node .leaf 4237 ((some (2, ([1, 0, 1], 1), 1)), none) .leaf)))))) 4238 ((some (2, ([1, 0, 1], 1), 2)), none) (.node (.node (.node (.node (.node (.node (.node .leaf 4239 ((some (2, ([1, 0, 1], 1), 3)), none) .leaf) 4240 ((some (2, ([1, 0, 1], 1), 4)), none) .leaf) 4246 ((some (2, ([1, 0, 1], 3), 0)), none) (.node .leaf 4247 ((some (2, ([1, 0, 1], 3), 1)), none) .leaf)) 4248 ((some (2, ([1, 0, 1], 3), 2)), none) (.node (.node .leaf 4249 ((some (2, ([1, 0, 1], 3), 3)), none) .leaf) 4250 ((some (2, ([1, 0, 1], 3), 4)), none) (.node .leaf 4256 ((some (2, ([1, 0, 1], 5), 0)), none) .leaf))) 4257 ((some (2, ([1, 0, 1], 5), 1)), none) (.node (.node (.node .leaf 4258 ((some (2, ([1, 0, 1], 5), 2)), none) .leaf) 4259 ((some (2, ([1, 0, 1], 5), 3)), none) (.node .leaf 4260 ((some (2, ([1, 0, 1], 5), 4)), none) .leaf)) 4261 ((some (2, ([1, 0, 1], 6), 0)), none) (.node (.node .leaf 4262 ((some (2, ([1, 0, 1], 6), 1)), none) .leaf) 4263 ((some (2, ([1, 0, 1], 6), 2)), none) (.node .leaf 4264 ((some (2, ([1, 0, 1], 6), 3)), none) .leaf)))) 4265 ((some (2, ([1, 0, 1], 6), 4)), none) (.node (.node (.node (.node (.node .leaf 4266 ((some (2, ([1, 0, 1], 7), 0)), none) .leaf) 4267 ((some (2, ([1, 0, 1], 7), 1)), none) .leaf) 4268 ((some (2, ([1, 0, 1], 7), 2)), none) (.node .leaf 4269 ((some (2, ([1, 0, 1], 7), 3)), none) .leaf)) 4270 ((some (2, ([1, 0, 1], 7), 4)), none) (.node (.node .leaf 4271 ((some (2, ([1, 0, 1], 8), 0)), none) .leaf) 4272 ((some (2, ([1, 0, 1], 8), 1)), none) (.node .leaf 4273 ((some (2, ([1, 0, 1], 8), 2)), none) .leaf))) 4274 ((some (2, ([1, 0, 1], 8), 3)), none) (.node (.node (.node .leaf 4275 ((some (2, ([1, 0, 1], 8), 4)), none) .leaf) 4556 ((some (1, ([0, 1, 1], 2), 0)), none) (.node .leaf 4557 ((some (1, ([0, 1, 1], 2), 1)), none) .leaf)) 4558 ((some (1, ([0, 1, 1], 2), 2)), none) (.node (.node .leaf 4559 ((some (1, ([0, 1, 1], 2), 3)), none) .leaf) 4560 ((some (1, ([0, 1, 1], 2), 4)), none) (.node .leaf 4566 ((some (1, ([0, 1, 1], 4), 0)), none) .leaf))))) 4567 ((some (1, ([0, 1, 1], 4), 1)), none) (.node (.node (.node (.node (.node (.node .leaf 4568 ((some (1, ([0, 1, 1], 4), 2)), none) .leaf) 4569 ((some (1, ([0, 1, 1], 4), 3)), none) .leaf) 4570 ((some (1, ([0, 1, 1], 4), 4)), none) (.node .leaf 4586 ((some (1, ([0, 1, 1], 8), 0)), none) .leaf)) 4587 ((some (1, ([0, 1, 1], 8), 1)), none) (.node (.node .leaf 4588 ((some (1, ([0, 1, 1], 8), 2)), none) .leaf) 4589 ((some (1, ([0, 1, 1], 8), 3)), none) (.node .leaf 4590 ((some (1, ([0, 1, 1], 8), 4)), none) .leaf))) 4731 ((some (1, ([1, 1, 1], 1), 0)), none) (.node (.node (.node .leaf 4736 ((some (1, ([1, 1, 1], 2), 0)), none) .leaf) 4737 ((some (1, ([1, 1, 1], 2), 1)), none) (.node .leaf 4738 ((some (1, ([1, 1, 1], 2), 2)), none) .leaf)) 4739 ((some (1, ([1, 1, 1], 2), 3)), none) (.node (.node .leaf 4740 ((some (1, ([1, 1, 1], 2), 4)), none) .leaf) 4741 ((some (1, ([1, 1, 1], 3), 0)), none) (.node .leaf 4746 ((some (1, ([1, 1, 1], 4), 0)), none) .leaf)))) 4751 ((some (1, ([1, 1, 1], 5), 0)), none) (.node (.node (.node (.node .leaf 4752 ((some (1, ([1, 1, 1], 5), 1)), none) .leaf) 4753 ((some (1, ([1, 1, 1], 5), 2)), none) (.node .leaf 4754 ((some (1, ([1, 1, 1], 5), 3)), none) .leaf)) 4755 ((some (1, ([1, 1, 1], 5), 4)), none) (.node (.node .leaf 4756 ((some (1, ([1, 1, 1], 6), 0)), none) .leaf) 4761 ((some (1, ([1, 1, 1], 7), 0)), none) (.node .leaf 4762 ((some (1, ([1, 1, 1], 7), 1)), none) .leaf))) 4763 ((some (1, ([1, 1, 1], 7), 2)), none) (.node (.node (.node .leaf 4764 ((some (1, ([1, 1, 1], 7), 3)), none) .leaf) 4765 ((some (1, ([1, 1, 1], 7), 4)), none) (.node .leaf 4766 ((some (1, ([1, 1, 1], 8), 0)), none) .leaf)) 4767 ((some (1, ([1, 1, 1], 8), 1)), none) (.node (.node .leaf 4768 ((some (1, ([1, 1, 1], 8), 2)), none) .leaf) 4769 ((some (1, ([1, 1, 1], 8), 3)), none) (.node .leaf 4770 ((some (1, ([1, 1, 1], 8), 4)), none) .leaf)))))))) .leaf))
                55 (2, ([0], 1), (.node .leaf 366 ((some (0, ([1], 1), 0)), none) .leaf))
                (.node
                   (.node .leaf 57 (2, ([0], 3), (.node .leaf 376 ((some (0, ([1], 3), 0)), none) .leaf)) .leaf)
                   64 (3, ([0], 1), (.node (.node .leaf 4187 ((some (1, ([1, 0, 1], 0), 1)), none) .leaf) 4216 ((some (1, ([1, 0, 1], 6), 0)), none) (.node .leaf 4217 ((some (1, ([1, 0, 1], 6), 1)), none) .leaf)))
                   .leaf))
             66 (3, ([0], 3), (.node (.node (.node .leaf 4216 ((some (1, ([1, 0, 1], 6), 0)), none) .leaf) 4217 ((some (1, ([1, 0, 1], 6), 1)), none) .leaf) 4246 ((some (2, ([1, 0, 1], 3), 0)), none) (.node .leaf 4247 ((some (2, ([1, 0, 1], 3), 1)), none) .leaf)))
             (.node
                (.node
                   (.node .leaf 68 (3, ([0], 5), (.node .leaf 4191 ((some (1, ([1, 0, 1], 1), 0)), none) .leaf)) .leaf)
                   69 (3, ([0], 6), (.node .leaf 4201 ((some (1, ([1, 0, 1], 3), 0)), none) .leaf))
                   (.node .leaf 70 (3, ([0], 7), .leaf) .leaf))
                71 (3, ([0], 8), (.node (.node (.node (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 3111 ((some (1, ([1, 1, 0], 1), 0)), none) (.node .leaf 3112 ((some (1, ([1, 1, 0], 1), 1)), none) .leaf)) 3113 ((some (1, ([1, 1, 0], 1), 2)), none) (.node (.node .leaf 3114 ((some (1, ([1, 1, 0], 1), 3)), none) .leaf) 3115 ((some (1, ([1, 1, 0], 1), 4)), none) .leaf)) 3121 ((some (1, ([1, 1, 0], 3), 0)), none) (.node (.node (.node .leaf 3131 ((some (1, ([1, 1, 0], 5), 0)), none) .leaf) 3136 ((some (1, ([1, 1, 0], 6), 0)), none) .leaf) 3141 ((some (1, ([1, 1, 0], 7), 0)), none) (.node (.node .leaf 3142 ((some (1, ([1, 1, 0], 7), 1)), none) .leaf) 3143 ((some (1, ([1, 1, 0], 7), 2)), none) .leaf))) 3144 ((some (1, ([1, 1, 0], 7), 3)), none) (.node (.node (.node (.node .leaf 3145 ((some (1, ([1, 1, 0], 7), 4)), none) .leaf) 3146 ((some (1, ([1, 1, 0], 8), 0)), none) .leaf) 3147 ((some (1, ([1, 1, 0], 8), 1)), none) (.node (.node .leaf 3148 ((some (1, ([1, 1, 0], 8), 2)), none) .leaf) 3149 ((some (1, ([1, 1, 0], 8), 3)), none) .leaf)) 3150 ((some (1, ([1, 1, 0], 8), 4)), none) (.node (.node (.node .leaf 4196 ((some (1, ([1, 0, 1], 2), 0)), none) .leaf) 4206 ((some (1, ([1, 0, 1], 4), 0)), none) .leaf) 4211 ((some (1, ([1, 0, 1], 5), 0)), none) (.node (.node .leaf 4212 ((some (1, ([1, 0, 1], 5), 1)), none) .leaf) 4213 ((some (1, ([1, 0, 1], 5), 2)), none) .leaf)))) 4214 ((some (1, ([1, 0, 1], 5), 3)), none) (.node (.node (.node (.node (.node .leaf 4215 ((some (1, ([1, 0, 1], 5), 4)), none) .leaf) 4216 ((some (1, ([1, 0, 1], 6), 0)), none) .leaf) 4217 ((some (1, ([1, 0, 1], 6), 1)), none) (.node (.node .leaf 4218 ((some (1, ([1, 0, 1], 6), 2)), none) .leaf) 4219 ((some (1, ([1, 0, 1], 6), 3)), none) .leaf)) 4220 ((some (1, ([1, 0, 1], 6), 4)), none) (.node (.node (.node .leaf 4221 ((some (1, ([1, 0, 1], 7), 0)), none) .leaf) 4226 ((some (1, ([1, 0, 1], 8), 0)), none) .leaf) 4227 ((some (1, ([1, 0, 1], 8), 1)), none) (.node (.node .leaf 4228 ((some (1, ([1, 0, 1], 8), 2)), none) .leaf) 4229 ((some (1, ([1, 0, 1], 8), 3)), none) .leaf))) 4230 ((some (1, ([1, 0, 1], 8), 4)), none) (.node (.node (.node (.node .leaf 4236 ((some (2, ([1, 0, 1], 1), 0)), none) .leaf) 4237 ((some (2, ([1, 0, 1], 1), 1)), none) .leaf) 4238 ((some (2, ([1, 0, 1], 1), 2)), none) (.node (.node .leaf 4239 ((some (2, ([1, 0, 1], 1), 3)), none) .leaf) 4240 ((some (2, ([1, 0, 1], 1), 4)), none) .leaf)) 4246 ((some (2, ([1, 0, 1], 3), 0)), none) (.node (.node (.node .leaf 4247 ((some (2, ([1, 0, 1], 3), 1)), none) .leaf) 4248 ((some (2, ([1, 0, 1], 3), 2)), none) .leaf) 4249 ((some (2, ([1, 0, 1], 3), 3)), none) (.node (.node .leaf 4250 ((some (2, ([1, 0, 1], 3), 4)), none) .leaf) 4266 ((some (2, ([1, 0, 1], 7), 0)), none) .leaf))))) 4267 ((some (2, ([1, 0, 1], 7), 1)), none) (.node (.node (.node (.node (.node (.node .leaf 4268 ((some (2, ([1, 0, 1], 7), 2)), none) .leaf) 4269 ((some (2, ([1, 0, 1], 7), 3)), none) .leaf) 4270 ((some (2, ([1, 0, 1], 7), 4)), none) (.node (.node .leaf 4271 ((some (2, ([1, 0, 1], 8), 0)), none) .leaf) 4272 ((some (2, ([1, 0, 1], 8), 1)), none) .leaf)) 4273 ((some (2, ([1, 0, 1], 8), 2)), none) (.node (.node (.node .leaf 4274 ((some (2, ([1, 0, 1], 8), 3)), none) .leaf) 4275 ((some (2, ([1, 0, 1], 8), 4)), none) .leaf) 4556 ((some (1, ([0, 1, 1], 2), 0)), none) (.node (.node .leaf 4557 ((some (1, ([0, 1, 1], 2), 1)), none) .leaf) 4558 ((some (1, ([0, 1, 1], 2), 2)), none) .leaf))) 4559 ((some (1, ([0, 1, 1], 2), 3)), none) (.node (.node (.node (.node .leaf 4560 ((some (1, ([0, 1, 1], 2), 4)), none) .leaf) 4566 ((some (1, ([0, 1, 1], 4), 0)), none) .leaf) 4567 ((some (1, ([0, 1, 1], 4), 1)), none) (.node (.node .leaf 4568 ((some (1, ([0, 1, 1], 4), 2)), none) .leaf) 4569 ((some (1, ([0, 1, 1], 4), 3)), none) .leaf)) 4570 ((some (1, ([0, 1, 1], 4), 4)), none) (.node (.node (.node .leaf 4586 ((some (1, ([0, 1, 1], 8), 0)), none) .leaf) 4587 ((some (1, ([0, 1, 1], 8), 1)), none) .leaf) 4588 ((some (1, ([0, 1, 1], 8), 2)), none) (.node (.node .leaf 4589 ((some (1, ([0, 1, 1], 8), 3)), none) .leaf) 4590 ((some (1, ([0, 1, 1], 8), 4)), none) .leaf)))) 4731 ((some (1, ([1, 1, 1], 1), 0)), none) (.node (.node (.node (.node (.node .leaf 4736 ((some (1, ([1, 1, 1], 2), 0)), none) .leaf) 4737 ((some (1, ([1, 1, 1], 2), 1)), none) .leaf) 4738 ((some (1, ([1, 1, 1], 2), 2)), none) (.node (.node .leaf 4739 ((some (1, ([1, 1, 1], 2), 3)), none) .leaf) 4740 ((some (1, ([1, 1, 1], 2), 4)), none) .leaf)) 4741 ((some (1, ([1, 1, 1], 3), 0)), none) (.node (.node (.node .leaf 4746 ((some (1, ([1, 1, 1], 4), 0)), none) .leaf) 4751 ((some (1, ([1, 1, 1], 5), 0)), none) .leaf) 4752 ((some (1, ([1, 1, 1], 5), 1)), none) (.node (.node .leaf 4753 ((some (1, ([1, 1, 1], 5), 2)), none) .leaf) 4754 ((some (1, ([1, 1, 1], 5), 3)), none) .leaf))) 4755 ((some (1, ([1, 1, 1], 5), 4)), none) (.node (.node (.node (.node .leaf 4756 ((some (1, ([1, 1, 1], 6), 0)), none) .leaf) 4761 ((some (1, ([1, 1, 1], 7), 0)), none) .leaf) 4762 ((some (1, ([1, 1, 1], 7), 1)), none) (.node (.node .leaf 4763 ((some (1, ([1, 1, 1], 7), 2)), none) .leaf) 4764 ((some (1, ([1, 1, 1], 7), 3)), none) .leaf)) 4765 ((some (1, ([1, 1, 1], 7), 4)), none) (.node (.node (.node .leaf 4766 ((some (1, ([1, 1, 1], 8), 0)), none) .leaf) 4767 ((some (1, ([1, 1, 1], 8), 1)), none) .leaf) 4768 ((some (1, ([1, 1, 1], 8), 2)), none) (.node (.node .leaf 4769 ((some (1, ([1, 1, 1], 8), 3)), none) .leaf) 4770 ((some (1, ([1, 1, 1], 8), 4)), none) .leaf)))))))
                (.node
                   (.node .leaf 90 (2, ([1], 0), .leaf) .leaf)
                   91 (2, ([1], 1), (.node (.node .leaf 4232 ((some (2, ([1, 0, 1], 0), 1)), none) .leaf) 4261 ((some (2, ([1, 0, 1], 6), 0)), none) (.node .leaf 4262 ((some (2, ([1, 0, 1], 6), 1)), none) .leaf)))
                   .leaf))))
       93 (2, ([1], 3), (.node (.node (.node .leaf 3076 ((some (0, ([1, 1, 0], 3), 0)), none) .leaf) 3077 ((some (0, ([1, 1, 0], 3), 1)), none) .leaf) 4261 ((some (2, ([1, 0, 1], 6), 0)), none) (.node .leaf 4262 ((some (2, ([1, 0, 1], 6), 1)), none) .leaf)))
       (.node
          (.node
             (.node
                (.node
                   (.node .leaf 94 (2, ([1], 4), (.node (.node (.node .leaf 3076 ((some (0, ([1, 1, 0], 3), 0)), none) .leaf) 3077 ((some (0, ([1, 1, 0], 3), 1)), none) .leaf) 3156 ((some (2, ([1, 1, 0], 1), 0)), none) (.node .leaf 3157 ((some (2, ([1, 1, 0], 1), 1)), none) .leaf))) .leaf)
                   96 (2, ([1], 6), (.node .leaf 4246 ((some (2, ([1, 0, 1], 3), 0)), none) .leaf))
                   (.node .leaf 99 (3, ([1], 0), (.node .leaf 1307 ((some (1, ([0, 1], 0), 1)), none) .leaf)) .leaf))
                100 (3, ([1], 1), (.node .leaf 4246 ((some (2, ([1, 0, 1], 3), 0)), none) .leaf))
                (.node
                   (.node .leaf 101 (3, ([1], 2), (.node .leaf 1311 ((some (1, ([0, 1], 1), 0)), none) .leaf)) .leaf)
                   102 (3, ([1], 3), (.node (.node (.node .leaf 4236 ((some (2, ([1, 0, 1], 1), 0)), none) .leaf) 4237 ((some (2, ([1, 0, 1], 1), 1)), none) .leaf) 4566 ((some (1, ([0, 1, 1], 4), 0)), none) (.node .leaf 4567 ((some (1, ([0, 1, 1], 4), 1)), none) .leaf)))
                   (.node .leaf 103 (3, ([1], 4), (.node .leaf 1321 ((some (1, ([0, 1], 3), 0)), none) .leaf)) .leaf)))
             104 (3, ([1], 5), .leaf)
             (.node
                (.node
                   (.node .leaf 105 (3, ([1], 6), (.node (.node .leaf 4566 ((some (1, ([0, 1, 1], 4), 0)), none) .leaf) 4567 ((some (1, ([0, 1, 1], 4), 1)), none) .leaf)) .leaf)
                   106 (3, ([1], 7), (.node .leaf 4246 ((some (2, ([1, 0, 1], 3), 0)), none) .leaf))
                   (.node .leaf 107 (3, ([1], 8), (.node (.node (.node (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 1316 ((some (1, ([0, 1], 2), 0)), none) .leaf) 1326 ((some (1, ([0, 1], 4), 0)), none) (.node .leaf 1331 ((some (1, ([0, 1], 5), 0)), none) .leaf)) 1336 ((some (1, ([0, 1], 6), 0)), none) (.node (.node .leaf 1341 ((some (1, ([0, 1], 7), 0)), none) .leaf) 1346 ((some (1, ([0, 1], 8), 0)), none) (.node .leaf 3066 ((some (0, ([1, 1, 0], 1), 0)), none) .leaf))) 3067 ((some (0, ([1, 1, 0], 1), 1)), none) (.node (.node (.node .leaf 3068 ((some (0, ([1, 1, 0], 1), 2)), none) .leaf) 3069 ((some (0, ([1, 1, 0], 1), 3)), none) (.node .leaf 3070 ((some (0, ([1, 1, 0], 1), 4)), none) .leaf)) 3076 ((some (0, ([1, 1, 0], 3), 0)), none) (.node (.node .leaf 3077 ((some (0, ([1, 1, 0], 3), 1)), none) .leaf) 3078 ((some (0, ([1, 1, 0], 3), 2)), none) (.node .leaf 3079 ((some (0, ([1, 1, 0], 3), 3)), none) .leaf)))) 3080 ((some (0, ([1, 1, 0], 3), 4)), none) (.node (.node (.node (.node (.node .leaf 3096 ((some (0, ([1, 1, 0], 7), 0)), none) .leaf) 3097 ((some (0, ([1, 1, 0], 7), 1)), none) .leaf) 3098 ((some (0, ([1, 1, 0], 7), 2)), none) (.node .leaf 3099 ((some (0, ([1, 1, 0], 7), 3)), none) .leaf)) 3100 ((some (0, ([1, 1, 0], 7), 4)), none) (.node (.node .leaf 3101 ((some (0, ([1, 1, 0], 8), 0)), none) .leaf) 3102 ((some (0, ([1, 1, 0], 8), 1)), none) (.node .leaf 3103 ((some (0, ([1, 1, 0], 8), 2)), none) .leaf))) 3104 ((some (0, ([1, 1, 0], 8), 3)), none) (.node (.node (.node .leaf 3105 ((some (0, ([1, 1, 0], 8), 4)), none) .leaf) 4236 ((some (2, ([1, 0, 1], 1), 0)), none) (.node .leaf 4237 ((some (2, ([1, 0, 1], 1), 1)), none) .leaf)) 4238 ((some (2, ([1, 0, 1], 1), 2)), none) (.node (.node .leaf 4239 ((some (2, ([1, 0, 1], 1), 3)), none) .leaf) 4240 ((some (2, ([1, 0, 1], 1), 4)), none) (.node .leaf 4256 ((some (2, ([1, 0, 1], 5), 0)), none) .leaf))))) 4257 ((some (2, ([1, 0, 1], 5), 1)), none) (.node (.node (.node (.node (.node (.node .leaf 4258 ((some (2, ([1, 0, 1], 5), 2)), none) .leaf) 4259 ((some (2, ([1, 0, 1], 5), 3)), none) .leaf) 4260 ((some (2, ([1, 0, 1], 5), 4)), none) (.node .leaf 4261 ((some (2, ([1, 0, 1], 6), 0)), none) .leaf)) 4262 ((some (2, ([1, 0, 1], 6), 1)), none) (.node (.node .leaf 4263 ((some (2, ([1, 0, 1], 6), 2)), none) .leaf) 4264 ((some (2, ([1, 0, 1], 6), 3)), none) (.node .leaf 4265 ((some (2, ([1, 0, 1], 6), 4)), none) .leaf))) 4266 ((some (2, ([1, 0, 1], 7), 0)), none) (.node (.node (.node .leaf 4267 ((some (2, ([1, 0, 1], 7), 1)), none) .leaf) 4268 ((some (2, ([1, 0, 1], 7), 2)), none) (.node .leaf 4269 ((some (2, ([1, 0, 1], 7), 3)), none) .leaf)) 4270 ((some (2, ([1, 0, 1], 7), 4)), none) (.node (.node .leaf 4271 ((some (2, ([1, 0, 1], 8), 0)), none) .leaf) 4272 ((some (2, ([1, 0, 1], 8), 1)), none) (.node .leaf 4273 ((some (2, ([1, 0, 1], 8), 2)), none) .leaf)))) 4274 ((some (2, ([1, 0, 1], 8), 3)), none) (.node (.node (.node (.node (.node .leaf 4275 ((some (2, ([1, 0, 1], 8), 4)), none) .leaf) 4556 ((some (1, ([0, 1, 1], 2), 0)), none) .leaf) 4557 ((some (1, ([0, 1, 1], 2), 1)), none) (.node .leaf 4558 ((some (1, ([0, 1, 1], 2), 2)), none) .leaf)) 4559 ((some (1, ([0, 1, 1], 2), 3)), none) (.node (.node .leaf 4560 ((some (1, ([0, 1, 1], 2), 4)), none) .leaf) 4566 ((some (1, ([0, 1, 1], 4), 0)), none) (.node .leaf 4567 ((some (1, ([0, 1, 1], 4), 1)), none) .leaf))) 4568 ((some (1, ([0, 1, 1], 4), 2)), none) (.node (.node (.node .leaf 4569 ((some (1, ([0, 1, 1], 4), 3)), none) .leaf) 4570 ((some (1, ([0, 1, 1], 4), 4)), none) (.node .leaf 4586 ((some (1, ([0, 1, 1], 8), 0)), none) .leaf)) 4587 ((some (1, ([0, 1, 1], 8), 1)), none) (.node (.node .leaf 4588 ((some (1, ([0, 1, 1], 8), 2)), none) .leaf) 4589 ((some (1, ([0, 1, 1], 8), 3)), none) (.node .leaf 4590 ((some (1, ([0, 1, 1], 8), 4)), none) .leaf))))))) .leaf))
                199 (2, ([1, 0], 1), (.node (.node .leaf 3156 ((some (2, ([1, 1, 0], 1), 0)), none) .leaf) 3157 ((some (2, ([1, 1, 0], 1), 1)), none) .leaf))
                (.node
                   (.node .leaf 201 (2, ([1, 0], 3), (.node (.node (.node .leaf 3076 ((some (0, ([1, 1, 0], 3), 0)), none) .leaf) 3077 ((some (0, ([1, 1, 0], 3), 1)), none) .leaf) 3156 ((some (2, ([1, 1, 0], 1), 0)), none) (.node .leaf 3157 ((some (2, ([1, 1, 0], 1), 1)), none) .leaf))) .leaf)
                   203 (2, ([1, 0], 5), (.node .leaf 3166 ((some (2, ([1, 1, 0], 3), 0)), none) .leaf))
                   .leaf)))
          204 (2, ([1, 0], 6), (.node .leaf 3166 ((some (2, ([1, 1, 0], 3), 0)), none) .leaf))
          (.node
             (.node
                (.node
                   (.node .leaf 205 (2, ([1, 0], 7), .leaf) .leaf)
                   206 (2, ([1, 0], 8), (.node (.node (.node (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 3076 ((some (0, ([1, 1, 0], 3), 0)), none) .leaf) 3077 ((some (0, ([1, 1, 0], 3), 1)), none) (.node .leaf 3078 ((some (0, ([1, 1, 0], 3), 2)), none) .leaf)) 3079 ((some (0, ([1, 1, 0], 3), 3)), none) (.node (.node .leaf 3080 ((some (0, ([1, 1, 0], 3), 4)), none) .leaf) 3101 ((some (0, ([1, 1, 0], 8), 0)), none) (.node .leaf 3102 ((some (0, ([1, 1, 0], 8), 1)), none) .leaf))) 3103 ((some (0, ([1, 1, 0], 8), 2)), none) (.node (.node (.node .leaf 3104 ((some (0, ([1, 1, 0], 8), 3)), none) .leaf) 3105 ((some (0, ([1, 1, 0], 8), 4)), none) (.node .leaf 3156 ((some (2, ([1, 1, 0], 1), 0)), none) .leaf)) 3157 ((some (2, ([1, 1, 0], 1), 1)), none) (.node (.node .leaf 3158 ((some (2, ([1, 1, 0], 1), 2)), none) .leaf) 3159 ((some (2, ([1, 1, 0], 1), 3)), none) (.node .leaf 3160 ((some (2, ([1, 1, 0], 1), 4)), none) .leaf)))) 3176 ((some (2, ([1, 1, 0], 5), 0)), none) (.node (.node (.node (.node (.node .leaf 3181 ((some (2, ([1, 1, 0], 6), 0)), none) .leaf) 3186 ((some (2, ([1, 1, 0], 7), 0)), none) .leaf) 3187 ((some (2, ([1, 1, 0], 7), 1)), none) (.node .leaf 3188 ((some (2, ([1, 1, 0], 7), 2)), none) .leaf)) 3189 ((some (2, ([1, 1, 0], 7), 3)), none) (.node (.node .leaf 3190 ((some (2, ([1, 1, 0], 7), 4)), none) .leaf) 3191 ((some (2, ([1, 1, 0], 8), 0)), none) (.node .leaf 3192 ((some (2, ([1, 1, 0], 8), 1)), none) .leaf))) 3193 ((some (2, ([1, 1, 0], 8), 2)), none) (.node (.node (.node .leaf 3194 ((some (2, ([1, 1, 0], 8), 3)), none) .leaf) 3195 ((some (2, ([1, 1, 0], 8), 4)), none) (.node .leaf 4256 ((some (2, ([1, 0, 1], 5), 0)), none) .leaf)) 4257 ((some (2, ([1, 0, 1], 5), 1)), none) (.node (.node .leaf 4258 ((some (2, ([1, 0, 1], 5), 2)), none) .leaf) 4259 ((some (2, ([1, 0, 1], 5), 3)), none) (.node .leaf 4260 ((some (2, ([1, 0, 1], 5), 4)), none) .leaf))))) 4261 ((some (2, ([1, 0, 1], 6), 0)), none) (.node (.node (.node (.node (.node (.node .leaf 4262 ((some (2, ([1, 0, 1], 6), 1)), none) .leaf) 4263 ((some (2, ([1, 0, 1], 6), 2)), none) .leaf) 4264 ((some (2, ([1, 0, 1], 6), 3)), none) (.node .leaf 4265 ((some (2, ([1, 0, 1], 6), 4)), none) .leaf)) 4271 ((some (2, ([1, 0, 1], 8), 0)), none) (.node (.node .leaf 4272 ((some (2, ([1, 0, 1], 8), 1)), none) .leaf) 4273 ((some (2, ([1, 0, 1], 8), 2)), none) (.node .leaf 4274 ((some (2, ([1, 0, 1], 8), 3)), none) .leaf))) 4275 ((some (2, ([1, 0, 1], 8), 4)), none) (.node (.node (.node .leaf 4776 ((some (2, ([1, 1, 1], 1), 0)), none) .leaf) 4781 ((some (2, ([1, 1, 1], 2), 0)), none) (.node .leaf 4782 ((some (2, ([1, 1, 1], 2), 1)), none) .leaf)) 4783 ((some (2, ([1, 1, 1], 2), 2)), none) (.node (.node .leaf 4784 ((some (2, ([1, 1, 1], 2), 3)), none) .leaf) 4785 ((some (2, ([1, 1, 1], 2), 4)), none) (.node .leaf 4786 ((some (2, ([1, 1, 1], 3), 0)), none) .leaf)))) 4791 ((some (2, ([1, 1, 1], 4), 0)), none) (.node (.node (.node (.node (.node .leaf 4796 ((some (2, ([1, 1, 1], 5), 0)), none) .leaf) 4797 ((some (2, ([1, 1, 1], 5), 1)), none) .leaf) 4798 ((some (2, ([1, 1, 1], 5), 2)), none) (.node .leaf 4799 ((some (2, ([1, 1, 1], 5), 3)), none) .leaf)) 4800 ((some (2, ([1, 1, 1], 5), 4)), none) (.node (.node .leaf 4801 ((some (2, ([1, 1, 1], 6), 0)), none) .leaf) 4806 ((some (2, ([1, 1, 1], 7), 0)), none) (.node .leaf 4807 ((some (2, ([1, 1, 1], 7), 1)), none) .leaf))) 4808 ((some (2, ([1, 1, 1], 7), 2)), none) (.node (.node (.node .leaf 4809 ((some (2, ([1, 1, 1], 7), 3)), none) .leaf) 4810 ((some (2, ([1, 1, 1], 7), 4)), none) (.node .leaf 4811 ((some (2, ([1, 1, 1], 8), 0)), none) .leaf)) 4812 ((some (2, ([1, 1, 1], 8), 1)), none) (.node (.node .leaf 4813 ((some (2, ([1, 1, 1], 8), 2)), none) .leaf) 4814 ((some (2, ([1, 1, 1], 8), 3)), none) (.node .leaf 4815 ((some (2, ([1, 1, 1], 8), 4)), none) .leaf)))))))
                   (.node .leaf 208 (3, ([1, 0], 1), (.node .leaf 1311 ((some (1, ([0, 1], 1), 0)), none) .leaf)) .leaf))
                210 (3, ([1, 0], 3), (.node .leaf 1321 ((some (1, ([0, 1], 3), 0)), none) .leaf))
                (.node
                   (.node .leaf 270 (2, ([0, 1], 0), (.node .leaf 1441 ((some (0, ([1, 1], 0), 0)), none) .leaf)) .leaf)
                   271 (2, ([0, 1], 1), (.node .leaf 1446 ((some (0, ([1, 1], 1), 0)), none) .leaf))
                   .leaf))
             272 (2, ([0, 1], 2), (.node .leaf 1451 ((some (0, ([1, 1], 2), 0)), none) .leaf))
             (.node
                (.node
                   (.node .leaf 273 (2, ([0, 1], 3), (.node .leaf 1456 ((some (0, ([1, 1], 3), 0)), none) .leaf)) .leaf)
                   274 (2, ([0, 1], 4), (.node .leaf 1461 ((some (0, ([1, 1], 4), 0)), none) .leaf))
                   (.node .leaf 275 (2, ([0, 1], 5), (.node .leaf 1466 ((some (0, ([1, 1], 5), 0)), none) .leaf)) .leaf))
                276 (2, ([0, 1], 6), (.node .leaf 1471 ((some (0, ([1, 1], 6), 0)), none) .leaf))
                (.node
                   (.node .leaf 277 (2, ([0, 1], 7), (.node .leaf 1476 ((some (0, ([1, 1], 7), 0)), none) .leaf)) .leaf)
                   278 (2, ([0, 1], 8), (.node .leaf 1481 ((some (0, ([1, 1], 8), 0)), none) .leaf))
                   .leaf)))))
    279 (3, ([0, 1], 0), (.node .leaf 4187 ((some (1, ([1, 0, 1], 0), 1)), none) .leaf))
    (.node
       (.node
          (.node
             (.node
                (.node
                   (.node .leaf 280 (3, ([0, 1], 1), (.node .leaf 4246 ((some (2, ([1, 0, 1], 3), 0)), none) .leaf)) .leaf)
                   282 (3, ([0, 1], 3), (.node (.node (.node .leaf 4216 ((some (1, ([1, 0, 1], 6), 0)), none) .leaf) 4217 ((some (1, ([1, 0, 1], 6), 1)), none) .leaf) 4246 ((some (2, ([1, 0, 1], 3), 0)), none) (.node .leaf 4247 ((some (2, ([1, 0, 1], 3), 1)), none) .leaf)))
                   (.node .leaf 285 (3, ([0, 1], 6), (.node (.node .leaf 4216 ((some (1, ([1, 0, 1], 6), 0)), none) .leaf) 4217 ((some (1, ([1, 0, 1], 6), 1)), none) .leaf)) .leaf))
                306 (2, ([1, 1], 0), (.node .leaf 4232 ((some (2, ([1, 0, 1], 0), 1)), none) .leaf))
                (.node
                   (.node .leaf 307 (2, ([1, 1], 1), (.node .leaf 3076 ((some (0, ([1, 1, 0], 3), 0)), none) .leaf)) .leaf)
                   308 (2, ([1, 1], 2), (.node .leaf 4236 ((some (2, ([1, 0, 1], 1), 0)), none) .leaf))
                   (.node .leaf 309 (2, ([1, 1], 3), (.node (.node (.node .leaf 3076 ((some (0, ([1, 1, 0], 3), 0)), none) .leaf) 3077 ((some (0, ([1, 1, 0], 3), 1)), none) .leaf) 4261 ((some (2, ([1, 0, 1], 6), 0)), none) (.node .leaf 4262 ((some (2, ([1, 0, 1], 6), 1)), none) .leaf))) .leaf)))
             310 (2, ([1, 1], 4), (.node .leaf 4246 ((some (2, ([1, 0, 1], 3), 0)), none) .leaf))
             (.node
                (.node
                   (.node .leaf 311 (2, ([1, 1], 5), .leaf) .leaf)
                   312 (2, ([1, 1], 6), (.node (.node .leaf 4261 ((some (2, ([1, 0, 1], 6), 0)), none) .leaf) 4262 ((some (2, ([1, 0, 1], 6), 1)), none) .leaf))
                   (.node .leaf 313 (2, ([1, 1], 7), (.node .leaf 3076 ((some (0, ([1, 1, 0], 3), 0)), none) .leaf)) .leaf))
                314 (2, ([1, 1], 8), (.node (.node (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 3066 ((some (0, ([1, 1, 0], 1), 0)), none) .leaf) 3067 ((some (0, ([1, 1, 0], 1), 1)), none) (.node .leaf 3068 ((some (0, ([1, 1, 0], 1), 2)), none) .leaf)) 3069 ((some (0, ([1, 1, 0], 1), 3)), none) (.node (.node (.node .leaf 3070 ((some (0, ([1, 1, 0], 1), 4)), none) .leaf) 3076 ((some (0, ([1, 1, 0], 3), 0)), none) .leaf) 3077 ((some (0, ([1, 1, 0], 3), 1)), none) (.node .leaf 3078 ((some (0, ([1, 1, 0], 3), 2)), none) .leaf))) 3079 ((some (0, ([1, 1, 0], 3), 3)), none) (.node (.node (.node (.node .leaf 3080 ((some (0, ([1, 1, 0], 3), 4)), none) .leaf) 3096 ((some (0, ([1, 1, 0], 7), 0)), none) .leaf) 3097 ((some (0, ([1, 1, 0], 7), 1)), none) (.node .leaf 3098 ((some (0, ([1, 1, 0], 7), 2)), none) .leaf)) 3099 ((some (0, ([1, 1, 0], 7), 3)), none) (.node (.node (.node .leaf 3100 ((some (0, ([1, 1, 0], 7), 4)), none) .leaf) 3101 ((some (0, ([1, 1, 0], 8), 0)), none) .leaf) 3102 ((some (0, ([1, 1, 0], 8), 1)), none) (.node .leaf 3103 ((some (0, ([1, 1, 0], 8), 2)), none) .leaf)))) 3104 ((some (0, ([1, 1, 0], 8), 3)), none) (.node (.node (.node (.node (.node .leaf 3105 ((some (0, ([1, 1, 0], 8), 4)), none) .leaf) 4241 ((some (2, ([1, 0, 1], 2), 0)), none) .leaf) 4251 ((some (2, ([1, 0, 1], 4), 0)), none) (.node .leaf 4256 ((some (2, ([1, 0, 1], 5), 0)), none) .leaf)) 4257 ((some (2, ([1, 0, 1], 5), 1)), none) (.node (.node (.node .leaf 4258 ((some (2, ([1, 0, 1], 5), 2)), none) .leaf) 4259 ((some (2, ([1, 0, 1], 5), 3)), none) .leaf) 4260 ((some (2, ([1, 0, 1], 5), 4)), none) (.node .leaf 4261 ((some (2, ([1, 0, 1], 6), 0)), none) .leaf))) 4262 ((some (2, ([1, 0, 1], 6), 1)), none) (.node (.node (.node (.node .leaf 4263 ((some (2, ([1, 0, 1], 6), 2)), none) .leaf) 4264 ((some (2, ([1, 0, 1], 6), 3)), none) .leaf) 4265 ((some (2, ([1, 0, 1], 6), 4)), none) (.node .leaf 4266 ((some (2, ([1, 0, 1], 7), 0)), none) .leaf)) 4271 ((some (2, ([1, 0, 1], 8), 0)), none) (.node (.node (.node .leaf 4272 ((some (2, ([1, 0, 1], 8), 1)), none) .leaf) 4273 ((some (2, ([1, 0, 1], 8), 2)), none) .leaf) 4274 ((some (2, ([1, 0, 1], 8), 3)), none) (.node .leaf 4275 ((some (2, ([1, 0, 1], 8), 4)), none) .leaf))))))
                (.node
                   (.node .leaf 315 (3, ([1, 1], 0), .leaf) .leaf)
                   316 (3, ([1, 1], 1), (.node (.node .leaf 4236 ((some (2, ([1, 0, 1], 1), 0)), none) .leaf) 4237 ((some (2, ([1, 0, 1], 1), 1)), none) .leaf))
                   .leaf)))
          318 (3, ([1, 1], 3), (.node (.node (.node .leaf 4236 ((some (2, ([1, 0, 1], 1), 0)), none) .leaf) 4237 ((some (2, ([1, 0, 1], 1), 1)), none) .leaf) 4566 ((some (1, ([0, 1, 1], 4), 0)), none) (.node .leaf 4567 ((some (1, ([0, 1, 1], 4), 1)), none) .leaf)))
          (.node
             (.node
                (.node
                   (.node .leaf 319 (3, ([1, 1], 4), (.node (.node .leaf 4566 ((some (1, ([0, 1, 1], 4), 0)), none) .leaf) 4567 ((some (1, ([0, 1, 1], 4), 1)), none) .leaf)) .leaf)
                   321 (3, ([1, 1], 6), (.node .leaf 4246 ((some (2, ([1, 0, 1], 3), 0)), none) .leaf))
                   (.node .leaf 633 (2, ([1, 1, 0], 3), (.node .leaf 4246 ((some (2, ([1, 0, 1], 3), 0)), none) .leaf)) .leaf))
                640 (3, ([1, 1, 0], 1), .leaf)
                (.node
                   (.node .leaf 642 (3, ([1, 1, 0], 3), (.node (.node .leaf 4566 ((some (1, ([0, 1, 1], 4), 0)), none) .leaf) 4567 ((some (1, ([0, 1, 1], 4), 1)), none) .leaf)) .leaf)
                   644 (3, ([1, 1, 0], 5), (.node (.node .leaf 4261 ((some (2, ([1, 0, 1], 6), 0)), none) .leaf) 4262 ((some (2, ([1, 0, 1], 6), 1)), none) .leaf))
                   .leaf))
             645 (3, ([1, 1, 0], 6), (.node (.node .leaf 4261 ((some (2, ([1, 0, 1], 6), 0)), none) .leaf) 4262 ((some (2, ([1, 0, 1], 6), 1)), none) .leaf))
             (.node
                (.node
                   (.node .leaf 646 (3, ([1, 1, 0], 7), .leaf) .leaf)
                   647 (3, ([1, 1, 0], 8), (.node (.node (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 3066 ((some (0, ([1, 1, 0], 1), 0)), none) (.node .leaf 3067 ((some (0, ([1, 1, 0], 1), 1)), none) .leaf)) 3068 ((some (0, ([1, 1, 0], 1), 2)), none) (.node (.node .leaf 3069 ((some (0, ([1, 1, 0], 1), 3)), none) .leaf) 3070 ((some (0, ([1, 1, 0], 1), 4)), none) (.node .leaf 3076 ((some (0, ([1, 1, 0], 3), 0)), none) .leaf))) 3077 ((some (0, ([1, 1, 0], 3), 1)), none) (.node (.node (.node .leaf 3078 ((some (0, ([1, 1, 0], 3), 2)), none) .leaf) 3079 ((some (0, ([1, 1, 0], 3), 3)), none) (.node .leaf 3080 ((some (0, ([1, 1, 0], 3), 4)), none) .leaf)) 3096 ((some (0, ([1, 1, 0], 7), 0)), none) (.node (.node .leaf 3097 ((some (0, ([1, 1, 0], 7), 1)), none) .leaf) 3098 ((some (0, ([1, 1, 0], 7), 2)), none) .leaf))) 3099 ((some (0, ([1, 1, 0], 7), 3)), none) (.node (.node (.node (.node .leaf 3100 ((some (0, ([1, 1, 0], 7), 4)), none) .leaf) 3101 ((some (0, ([1, 1, 0], 8), 0)), none) (.node .leaf 3102 ((some (0, ([1, 1, 0], 8), 1)), none) .leaf)) 3103 ((some (0, ([1, 1, 0], 8), 2)), none) (.node (.node .leaf 3104 ((some (0, ([1, 1, 0], 8), 3)), none) .leaf) 3105 ((some (0, ([1, 1, 0], 8), 4)), none) .leaf)) 4236 ((some (2, ([1, 0, 1], 1), 0)), none) (.node (.node (.node .leaf 4237 ((some (2, ([1, 0, 1], 1), 1)), none) .leaf) 4238 ((some (2, ([1, 0, 1], 1), 2)), none) (.node .leaf 4239 ((some (2, ([1, 0, 1], 1), 3)), none) .leaf)) 4240 ((some (2, ([1, 0, 1], 1), 4)), none) (.node (.node .leaf 4256 ((some (2, ([1, 0, 1], 5), 0)), none) .leaf) 4257 ((some (2, ([1, 0, 1], 5), 1)), none) .leaf)))) 4258 ((some (2, ([1, 0, 1], 5), 2)), none) (.node (.node (.node (.node (.node .leaf 4259 ((some (2, ([1, 0, 1], 5), 3)), none) .leaf) 4260 ((some (2, ([1, 0, 1], 5), 4)), none) (.node .leaf 4261 ((some (2, ([1, 0, 1], 6), 0)), none) .leaf)) 4262 ((some (2, ([1, 0, 1], 6), 1)), none) (.node (.node .leaf 4263 ((some (2, ([1, 0, 1], 6), 2)), none) .leaf) 4264 ((some (2, ([1, 0, 1], 6), 3)), none) .leaf)) 4265 ((some (2, ([1, 0, 1], 6), 4)), none) (.node (.node (.node .leaf 4266 ((some (2, ([1, 0, 1], 7), 0)), none) .leaf) 4267 ((some (2, ([1, 0, 1], 7), 1)), none) (.node .leaf 4268 ((some (2, ([1, 0, 1], 7), 2)), none) .leaf)) 4269 ((some (2, ([1, 0, 1], 7), 3)), none) (.node (.node .leaf 4270 ((some (2, ([1, 0, 1], 7), 4)), none) .leaf) 4271 ((some (2, ([1, 0, 1], 8), 0)), none) .leaf))) 4272 ((some (2, ([1, 0, 1], 8), 1)), none) (.node (.node (.node (.node .leaf 4273 ((some (2, ([1, 0, 1], 8), 2)), none) .leaf) 4274 ((some (2, ([1, 0, 1], 8), 3)), none) (.node .leaf 4275 ((some (2, ([1, 0, 1], 8), 4)), none) .leaf)) 4566 ((some (1, ([0, 1, 1], 4), 0)), none) (.node (.node .leaf 4567 ((some (1, ([0, 1, 1], 4), 1)), none) .leaf) 4568 ((some (1, ([0, 1, 1], 4), 2)), none) .leaf)) 4569 ((some (1, ([0, 1, 1], 4), 3)), none) (.node (.node (.node .leaf 4570 ((some (1, ([0, 1, 1], 4), 4)), none) .leaf) 4586 ((some (1, ([0, 1, 1], 8), 0)), none) (.node .leaf 4587 ((some (1, ([0, 1, 1], 8), 1)), none) .leaf)) 4588 ((some (1, ([0, 1, 1], 8), 2)), none) (.node (.node .leaf 4589 ((some (1, ([0, 1, 1], 8), 3)), none) .leaf) 4590 ((some (1, ([0, 1, 1], 8), 4)), none) .leaf))))))
                   (.node .leaf 847 (2, ([1, 0, 1], 1), (.node .leaf 3076 ((some (0, ([1, 1, 0], 3), 0)), none) .leaf)) .leaf))
                849 (2, ([1, 0, 1], 3), (.node (.node (.node .leaf 3076 ((some (0, ([1, 1, 0], 3), 0)), none) .leaf) 3077 ((some (0, ([1, 1, 0], 3), 1)), none) .leaf) 3156 ((some (2, ([1, 1, 0], 1), 0)), none) (.node .leaf 3157 ((some (2, ([1, 1, 0], 1), 1)), none) .leaf)))
                (.node
                   (.node .leaf 852 (2, ([1, 0, 1], 6), (.node (.node .leaf 3156 ((some (2, ([1, 1, 0], 1), 0)), none) .leaf) 3157 ((some (2, ([1, 1, 0], 1), 1)), none) .leaf)) .leaf)
                   855 (3, ([1, 0, 1], 0), (.node .leaf 4546 ((some (1, ([0, 1, 1], 0), 0)), none) .leaf))
                   .leaf))))
       856 (3, ([1, 0, 1], 1), (.node .leaf 4551 ((some (1, ([0, 1, 1], 1), 0)), none) .leaf))
       (.node
          (.node
             (.node
                (.node
                   (.node .leaf 857 (3, ([1, 0, 1], 2), (.node .leaf 4556 ((some (1, ([0, 1, 1], 2), 0)), none) .leaf)) .leaf)
                   858 (3, ([1, 0, 1], 3), (.node .leaf 4561 ((some (1, ([0, 1, 1], 3), 0)), none) .leaf))
                   (.node .leaf 859 (3, ([1, 0, 1], 4), (.node .leaf 4566 ((some (1, ([0, 1, 1], 4), 0)), none) .leaf)) .leaf))
                860 (3, ([1, 0, 1], 5), (.node .leaf 4571 ((some (1, ([0, 1, 1], 5), 0)), none) .leaf))
                (.node
                   (.node .leaf 861 (3, ([1, 0, 1], 6), (.node .leaf 4576 ((some (1, ([0, 1, 1], 6), 0)), none) .leaf)) .leaf)
                   862 (3, ([1, 0, 1], 7), (.node .leaf 4581 ((some (1, ([0, 1, 1], 7), 0)), none) .leaf))
                   .leaf))
             863 (3, ([1, 0, 1], 8), (.node .leaf 4586 ((some (1, ([0, 1, 1], 8), 0)), none) .leaf))
             (.node
                (.node
                   (.node .leaf 919 (2, ([0, 1, 1], 1), (.node .leaf 4686 ((some (0, ([1, 1, 1], 1), 0)), none) .leaf)) .leaf)
                   921 (2, ([0, 1, 1], 3), (.node .leaf 4696 ((some (0, ([1, 1, 1], 3), 0)), none) .leaf))
                   (.node .leaf 922 (2, ([0, 1, 1], 4), (.node .leaf 4701 ((some (0, ([1, 1, 1], 4), 0)), none) .leaf)) .leaf))
                924 (2, ([0, 1, 1], 6), (.node .leaf 4711 ((some (0, ([1, 1, 1], 6), 0)), none) .leaf))
                (.node
                   (.node .leaf 928 (3, ([0, 1, 1], 1), (.node (.node .leaf 4246 ((some (2, ([1, 0, 1], 3), 0)), none) .leaf) 4247 ((some (2, ([1, 0, 1], 3), 1)), none) .leaf)) .leaf)
                   930 (3, ([0, 1, 1], 3), (.node (.node (.node .leaf 4216 ((some (1, ([1, 0, 1], 6), 0)), none) .leaf) 4217 ((some (1, ([1, 0, 1], 6), 1)), none) .leaf) 4246 ((some (2, ([1, 0, 1], 3), 0)), none) (.node .leaf 4247 ((some (2, ([1, 0, 1], 3), 1)), none) .leaf)))
                   .leaf)))
          931 (3, ([0, 1, 1], 4), (.node (.node .leaf 4216 ((some (1, ([1, 0, 1], 6), 0)), none) .leaf) 4217 ((some (1, ([1, 0, 1], 6), 1)), none) .leaf))
          (.node
             (.node
                (.node
                   (.node .leaf 933 (3, ([0, 1, 1], 6), (.node .leaf 4246 ((some (2, ([1, 0, 1], 3), 0)), none) .leaf)) .leaf)
                   955 (2, ([1, 1, 1], 1), (.node (.node .leaf 3076 ((some (0, ([1, 1, 0], 3), 0)), none) .leaf) 3077 ((some (0, ([1, 1, 0], 3), 1)), none) .leaf))
                   (.node .leaf 957 (2, ([1, 1, 1], 3), (.node (.node (.node .leaf 3076 ((some (0, ([1, 1, 0], 3), 0)), none) .leaf) 3077 ((some (0, ([1, 1, 0], 3), 1)), none) .leaf) 4261 ((some (2, ([1, 0, 1], 6), 0)), none) (.node .leaf 4262 ((some (2, ([1, 0, 1], 6), 1)), none) .leaf))) .leaf))
                958 (2, ([1, 1, 1], 4), (.node (.node .leaf 4261 ((some (2, ([1, 0, 1], 6), 0)), none) .leaf) 4262 ((some (2, ([1, 0, 1], 6), 1)), none) .leaf))
                (.node
                   (.node .leaf 960 (2, ([1, 1, 1], 6), (.node .leaf 3076 ((some (0, ([1, 1, 0], 3), 0)), none) .leaf)) .leaf)
                   964 (3, ([1, 1, 1], 1), (.node .leaf 4566 ((some (1, ([0, 1, 1], 4), 0)), none) .leaf))
                   .leaf))
             965 (3, ([1, 1, 1], 2), (.node .leaf 4246 ((some (2, ([1, 0, 1], 3), 0)), none) .leaf))
             (.node
                (.node
                   (.node .leaf 966 (3, ([1, 1, 1], 3), (.node (.node (.node .leaf 4236 ((some (2, ([1, 0, 1], 1), 0)), none) .leaf) 4237 ((some (2, ([1, 0, 1], 1), 1)), none) .leaf) 4566 ((some (1, ([0, 1, 1], 4), 0)), none) (.node .leaf 4567 ((some (1, ([0, 1, 1], 4), 1)), none) .leaf))) .leaf)
                   967 (3, ([1, 1, 1], 4), (.node .leaf 4246 ((some (2, ([1, 0, 1], 3), 0)), none) .leaf))
                   (.node .leaf 968 (3, ([1, 1, 1], 5), .leaf) .leaf))
                969 (3, ([1, 1, 1], 6), (.node (.node .leaf 4236 ((some (2, ([1, 0, 1], 1), 0)), none) .leaf) 4237 ((some (2, ([1, 0, 1], 1), 1)), none) .leaf))
                (.node
                   (.node .leaf 970 (3, ([1, 1, 1], 7), (.node .leaf 4566 ((some (1, ([0, 1, 1], 4), 0)), none) .leaf)) .leaf)
                   971 (3, ([1, 1, 1], 8), (.node (.node (.node (.node (.node (.node .leaf 0 (none, none) .leaf) 4236 ((some (2, ([1, 0, 1], 1), 0)), none) .leaf) 4237 ((some (2, ([1, 0, 1], 1), 1)), none) (.node .leaf 4238 ((some (2, ([1, 0, 1], 1), 2)), none) .leaf)) 4239 ((some (2, ([1, 0, 1], 1), 3)), none) (.node (.node .leaf 4240 ((some (2, ([1, 0, 1], 1), 4)), none) .leaf) 4256 ((some (2, ([1, 0, 1], 5), 0)), none) (.node .leaf 4261 ((some (2, ([1, 0, 1], 6), 0)), none) .leaf))) 4266 ((some (2, ([1, 0, 1], 7), 0)), none) (.node (.node (.node .leaf 4267 ((some (2, ([1, 0, 1], 7), 1)), none) .leaf) 4268 ((some (2, ([1, 0, 1], 7), 2)), none) (.node .leaf 4269 ((some (2, ([1, 0, 1], 7), 3)), none) .leaf)) 4270 ((some (2, ([1, 0, 1], 7), 4)), none) (.node (.node .leaf 4271 ((some (2, ([1, 0, 1], 8), 0)), none) .leaf) 4272 ((some (2, ([1, 0, 1], 8), 1)), none) (.node .leaf 4273 ((some (2, ([1, 0, 1], 8), 2)), none) .leaf)))) 4274 ((some (2, ([1, 0, 1], 8), 3)), none) (.node (.node (.node (.node (.node .leaf 4275 ((some (2, ([1, 0, 1], 8), 4)), none) .leaf) 4556 ((some (1, ([0, 1, 1], 2), 0)), none) .leaf) 4557 ((some (1, ([0, 1, 1], 2), 1)), none) (.node .leaf 4558 ((some (1, ([0, 1, 1], 2), 2)), none) .leaf)) 4559 ((some (1, ([0, 1, 1], 2), 3)), none) (.node (.node .leaf 4560 ((some (1, ([0, 1, 1], 2), 4)), none) .leaf) 4566 ((some (1, ([0, 1, 1], 4), 0)), none) (.node .leaf 4567 ((some (1, ([0, 1, 1], 4), 1)), none) .leaf))) 4568 ((some (1, ([0, 1, 1], 4), 2)), none) (.node (.node (.node .leaf 4569 ((some (1, ([0, 1, 1], 4), 3)), none) .leaf) 4570 ((some (1, ([0, 1, 1], 4), 4)), none) (.node .leaf 4586 ((some (1, ([0, 1, 1], 8), 0)), none) .leaf)) 4587 ((some (1, ([0, 1, 1], 8), 1)), none) (.node (.node .leaf 4588 ((some (1, ([0, 1, 1], 8), 2)), none) .leaf) 4589 ((some (1, ([0, 1, 1], 8), 3)), none) (.node .leaf 4590 ((some (1, ([0, 1, 1], 8), 4)), none) .leaf))))))
                   .leaf)))))
  pot := .node
    (.node
       (.node .leaf 928 (3, ([0, 1, 1], 1), 1) .leaf)
       930 (3, ([0, 1, 1], 3), 1)
       .leaf)
    966 (3, ([1, 1, 1], 3), 1)
    (.node .leaf 969 (3, ([1, 1, 1], 6), 1) .leaf)
  rk := .leaf
  glider := .leaf
  nodes := .node
    (.node
       (.node
          (.node
             (.node
                (.node .leaf 0 (0, ([], 0), 1, 0) .leaf)
                1 (0, ([], 1), 1, 0)
                (.node .leaf 2 (0, ([], 2), 1, 0) .leaf))
             3 (0, ([], 3), 1, 0)
             (.node
                (.node .leaf 4 (0, ([], 4), 1, 0) .leaf)
                5 (0, ([], 5), 1, 0)
                .leaf))
          6 (0, ([], 6), 1, 0)
          (.node
             (.node
                (.node .leaf 7 (0, ([], 7), 1, 0) .leaf)
                8 (0, ([], 8), 1, 0)
                (.node .leaf 9 (1, ([], 0), 3, 0) .leaf))
             10 (1, ([], 1), 3, 0)
             (.node
                (.node .leaf 11 (1, ([], 2), 3, 0) .leaf)
                12 (1, ([], 3), 3, 0)
                .leaf)))
       13 (1, ([], 4), 3, 0)
       (.node
          (.node
             (.node
                (.node .leaf 14 (1, ([], 5), 3, 0) .leaf)
                15 (1, ([], 6), 3, 0)
                (.node .leaf 16 (1, ([], 7), 3, 0) .leaf))
             17 (1, ([], 8), 3, 0)
             (.node
                (.node .leaf 18 (2, ([], 0), 2, 0) .leaf)
                19 (2, ([], 1), 2, 0)
                .leaf))
          20 (2, ([], 2), 2, 0)
          (.node
             (.node
                (.node .leaf 21 (2, ([], 3), 2, 0) .leaf)
                22 (2, ([], 4), 2, 0)
                (.node .leaf 23 (2, ([], 5), 2, 0) .leaf))
             24 (2, ([], 6), 2, 0)
             (.node
                (.node .leaf 25 (2, ([], 7), 2, 0) .leaf)
                26 (2, ([], 8), 2, 0)
                .leaf))))
    72 (0, ([1], 0), 1, 0)
    (.node
       (.node
          (.node
             (.node
                (.node .leaf 73 (0, ([1], 1), 1, 0) .leaf)
                74 (0, ([1], 2), 1, 0)
                (.node .leaf 75 (0, ([1], 3), 1, 0) .leaf))
             76 (0, ([1], 4), 1, 0)
             (.node
                (.node .leaf 77 (0, ([1], 5), 1, 0) .leaf)
                78 (0, ([1], 6), 1, 0)
                .leaf))
          79 (0, ([1], 7), 1, 0)
          (.node
             (.node
                (.node .leaf 80 (0, ([1], 8), 1, 0) .leaf)
                90 (2, ([1], 0), 2, 0)
                (.node .leaf 91 (2, ([1], 1), 2, 0) .leaf))
             92 (2, ([1], 2), 2, 0)
             (.node
                (.node .leaf 93 (2, ([1], 3), 2, 0) .leaf)
                94 (2, ([1], 4), 2, 0)
                .leaf)))
       95 (2, ([1], 5), 2, 0)
       (.node
          (.node
             (.node
                (.node .leaf 96 (2, ([1], 6), 2, 0) .leaf)
                97 (2, ([1], 7), 2, 0)
                (.node .leaf 98 (2, ([1], 8), 2, 0) .leaf))
             288 (0, ([1, 1], 0), 1, 0)
             (.node
                (.node .leaf 289 (0, ([1, 1], 1), 1, 0) .leaf)
                290 (0, ([1, 1], 2), 1, 0)
                .leaf))
          291 (0, ([1, 1], 3), 1, 0)
          (.node
             (.node
                (.node .leaf 292 (0, ([1, 1], 4), 1, 0) .leaf)
                293 (0, ([1, 1], 5), 1, 0)
                .leaf)
             294 (0, ([1, 1], 6), 1, 0)
             (.node
                (.node .leaf 295 (0, ([1, 1], 7), 1, 0) .leaf)
                296 (0, ([1, 1], 8), 1, 0)
                .leaf))))

def m0_empty : Walk.BT (Fin 4 × Extent.AW 2) :=
  .node .leaf 640 (3, ([1, 1, 0], 1)) .leaf

theorem m0_check : ExtentEsc.check m0 m0_cert m0_empty = true := by decide +kernel

theorem m0_decided :
    MachineDecidedBy m0 (ExtentEsc.decide m0 m0_cert m0_empty m0_check) :=
  ExtentEsc.decided m0_check

end Decidability.ExtentEscSamples
