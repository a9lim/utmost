import Generated.Walk

/-!
Root of the Lake target `WalkBatch`: the machines of
`decidability/data/4x2-walk-pass.tsv`, `4x2-walkref-pass.tsv` and
`4x2-walkK-pass.tsv`, decided by the walk family (`Utmost/Walk.lean`) with certificates checked in the
kernel. The modules under `Generated/Walk/` are not in the repository;
write them with
`python3 decidability/docket4x2/walkcert.py --emit decidability/data/4x2-walk-pass.tsv,decidability/data/4x2-walkref-pass.tsv,decidability/data/4x2-walkK-pass.tsv lean`
from the repository root, then `cd lean && lake build WalkBatch`.
-/
