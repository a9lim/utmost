import Generated.ExtentRun

/-!
Root of the Lake target `ExtentRunBatch`: the machines of
`decidability/data/4x2-run-pass.tsv`, decided by the extent family
(`Utmost/Extent.lean`) with run classes (a periodic run stripped from the top
of the part past the prefix, then a window) and window weights, with
certificates checked in the kernel. The modules under `Generated/ExtentRun/`
are not in the repository; write them with
`python3 decidability/docket4x2/runcert.py --emit decidability/data/4x2-run-pass.tsv lean`
from the repository root, then `cd lean && lake build ExtentRunBatch`.
-/
