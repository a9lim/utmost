import Generated.ExtentTailC

/-!
Root of the Lake target `ExtentTailCBatch`: the sides of
`decidability/data/4x2-tailc-pass.tsv`, decided by the extent family
(`Utmost/Extent.lean`, or `Utmost/ExtentLex.lean` on the rows marked `lex`) with
the classes of the tail language read off every tail up to a length
(`decidability/targets/4x2-tails.md`), with certificates checked in the kernel.
The modules under `Generated/ExtentTailC/` are not in the repository; write them
with
`python3 decidability/docket4x2/tailccert.py --emit decidability/data/4x2-tailc-pass.tsv lean`
from the repository root, then `cd lean && lake build ExtentTailCBatch`.
-/
