import Generated.ExtentLex

/-!
Root of the Lake target `ExtentLexBatch`: the sides of
`decidability/data/4x2-lex-pass.tsv`, decided by the extent family with a
second stratification (`Utmost/ExtentLex.lean`), with certificates checked in
the kernel. The modules under `Generated/ExtentLex/` are not in the
repository; write them with
`python3 decidability/docket4x2/lexcert.py --emit decidability/data/4x2-lex-pass.tsv lean`
from the repository root, then `cd lean && lake build ExtentLexBatch`.
-/
