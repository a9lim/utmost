import Generated.ExtentTail

/-!
Root of the Lake target `ExtentTailBatch`: the sides of
`decidability/data/4x2-tail-pass.tsv`, decided by the extent family
(`Utmost/Extent.lean`, or `Utmost/ExtentLex.lean` on the rows marked `lex`) with
the classes of the tail language itself, with certificates checked in the
kernel. The modules under `Generated/ExtentTail/` are not in the repository;
write them with
`python3 decidability/docket4x2/tailcert.py --emit decidability/data/4x2-tail-pass.tsv lean`
from the repository root, then `cd lean && lake build ExtentTailBatch`.
-/
