import Generated.WalkW

/-!
Root of the Lake target `WalkWBatch`: the machines of
`decidability/data/4x2-walkw-pass.tsv`, decided by the ranked walk family
(`Utmost/WalkW.lean`) with certificates checked in the kernel. The modules
under `Generated/WalkW/` are not in the repository; write them with
`python3 decidability/docket4x2/walkwcert.py --emit decidability/data/4x2-walkw-pass.tsv lean`
from the repository root, then `cd lean && lake build WalkWBatch`.
-/
