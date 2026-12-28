import Generated.ExtentGrow

/-!
Root of the Lake target `ExtentGrowBatch`: the sides of
`decidability/data/4x2-grow-pass.tsv`, decided by the extent family
(`Utmost/Extent.lean`) with classes learnt from how much visits on tails grow,
with certificates checked in the kernel. The modules under
`Generated/ExtentGrow/` are not in the repository; write them with
`python3 decidability/docket4x2/growcert.py --emit decidability/data/4x2-grow-pass.tsv lean`
from the repository root, then `cd lean && lake build ExtentGrowBatch`.
-/
