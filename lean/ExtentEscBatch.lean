import Generated.ExtentEsc

/-!
Root of the Lake target `ExtentEscBatch`: the sides of
`decidability/data/4x2-escape-pass.tsv`, decided by the extent family with keys
whose visits never come back (`Utmost/ExtentEsc.lean`), with certificates
checked in the kernel. The modules under `Generated/ExtentEsc/` are not in the
repository; write them with
`python3 decidability/docket4x2/esccert.py --emit decidability/data/4x2-escape-pass.tsv lean`
from the repository root, then `cd lean && lake build ExtentEscBatch`.
-/
