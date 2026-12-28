import Generated.ExtentMac

/-!
Root of the Lake target `ExtentMacBatch`: the machines of
`decidability/data/4x2-mac-pass.tsv`, decided by the extent family
(`Utmost/Extent.lean`) with the classes of `decidability/docket4x2/maccert.py`
(runs counted mod 2 to 6 times the exact tails, chains of two runs, longer
windows) and a ranked walk whose weights a linear program found, with
certificates checked in the kernel. The modules under `Generated/ExtentMac/`
are not in the repository; write them with
`python3 decidability/docket4x2/maccert.py --emit decidability/data/4x2-mac-pass.tsv lean`
from the repository root, then `cd lean && lake build ExtentMacBatch`.
-/
