import Generated.M4N2Counters4.Split842265517

/-!
Root of the Lake target `Counters4Batch`: the binary counter T15 `0LB---_1RC0LC_0RD0LA_1LA0RC`
of `(4, 2)` (`decidability/targets/4x2-counters4.md`, counters5 lane), decided by an ordinary
closed set and rank (`Utmost/Rank.lean`) with nothing exempt. The closed set is the hand set
`decidability/docket4x2/counters4/sets/t15.ctr` (the clean counter in both of its dances, the
translated cycler); the side automata are run lengths with a three-cell window on the left and,
on the right, run lengths with a parse of the trail since the last run of two 0s
(`decidability/docket4x2/counters5/psides.py`). Nineteen levels come from `utmost rank --sweep`,
two from an LP over counter features (`counters5/swaplp.py`: on the left, per parity, the
complement of the digits since the last 1 off the grid and the sum of the complements of the
segments beyond it; on the right the 1s since the last run of 0s, by the kind of run), and the
last is the sweep's frontier level. The certificate is `decidability/data/4x2-counters4-certs.txt`
and its theorem is listed in `decidability/data/4x2-counters4-proved.tsv`. The modules under
`Generated/M4N2Counters4/` are not in the repository; write them with

```bash
utmost rank 4 2 --from <(cut -f1 decidability/data/4x2-counters4-certs.txt) \
  --certs decidability/data/4x2-counters4-certs.txt \
  --split-out decidability/data/4x2-counters4-proved.tsv \
  --lean Generated.M4N2Counters4 --lean-root lean
```
-/

namespace Counters4Batch

/-- Standard-format TM (4, 2): `0LB---_1RC0LC_0RD0LA_1LA0RC` (T15) -/
def t15 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | _, _ => .halt

/-- `t15` is the table of code 842,265,517, the hole's code in
    `decidability/data/4x2-holes.tsv` and the code of the certificate's `machine`. -/
theorem t15_code : t15.code = 842265517 := by decide +kernel

/-- T15 halts from a configuration exactly when the certificate's decider says so. -/
theorem t15_decided :
    Utmost.MachineDecidedBy t15 Generated.M4N2Counters4.Split842265517.decider := by
  have h : Utmost.TM.ofCode 4 2 842265517 = t15 := by
    rw [← t15_code, Utmost.TM.ofCode_code]
  rw [← h]
  exact Generated.M4N2Counters4.Split842265517.decided

end Counters4Batch

#print axioms Generated.M4N2Counters4.Split842265517.decided
#print axioms Counters4Batch.t15_decided
