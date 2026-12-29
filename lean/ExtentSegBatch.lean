import Generated.ExtentSeg

/-!
Root of the Lake target `ExtentSegBatch`: the sides of
`decidability/data/4x2-seg-pass.tsv`, decided by the extent family
(`Utmost/Extent.lean`) with run classes of the word as its classes
(`decidability/targets/4x2-twoseg.md`), with certificates checked in the
kernel. The modules under `Generated/ExtentSeg/` are not in the repository;
write them with
`python3 decidability/docket4x2/segcert.py --emit decidability/data/4x2-seg-pass.tsv lean`
from the repository root, then `cd lean && lake build ExtentSegBatch`.
-/
