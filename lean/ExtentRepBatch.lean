import Generated.ExtentRep

/-!
Root of the Lake target `ExtentRepBatch`: the sides of
`decidability/data/4x2-rep-pass.tsv`, decided by the extent family with calls
that need only not raise the measure and a stop at a nested repeat
(`Utmost/ExtentRep.lean`, `decidability/targets/4x2-repeat.md`), with
certificates checked in the kernel. The modules under `Generated/ExtentRep/`
are not in the repository; write them with
`python3 decidability/docket4x2/repcert.py --emit decidability/data/4x2-rep-pass.tsv lean`
from the repository root, then `cd lean && lake build ExtentRepBatch`.
-/
