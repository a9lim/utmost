import Generated.Extent

/-!
Root of the Lake target `ExtentBatch`: the machines of
`decidability/data/4x2-extent-pass.tsv`, decided by the extent family
(`Utmost/Extent.lean`) with certificates checked in the kernel. The modules
under `Generated/Extent/` are not in the repository; write them with
`python3 decidability/docket4x2/extcert.py --emit decidability/data/4x2-extent-pass.tsv lean`
from the repository root, then `cd lean && lake build ExtentBatch`.
-/
