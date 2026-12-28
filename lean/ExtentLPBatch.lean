import Generated.ExtentLP

/-!
Root of the Lake target `ExtentLPBatch`: the machines of
`decidability/data/4x2-lp-pass.tsv`, decided by the extent family
(`Utmost/Extent.lean`) with run classes or learnt classes and a ranked walk
whose weights (what a cell weighs on top of each class) a linear program found,
with certificates checked in the kernel. The modules under
`Generated/ExtentLP/` are not in the repository; write them with
`python3 decidability/docket4x2/lpcert.py --emit decidability/data/4x2-lp-pass.tsv lean`
from the repository root, then `cd lean && lake build ExtentLPBatch`.
-/
