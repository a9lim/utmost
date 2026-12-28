import Generated.Trail

/-!
Root of the Lake target `TrailBatch`: the machines of
`decidability/data/4x2-trail-pass.tsv`, decided by the trail family
(`Utmost/Trail.lean`) with certificates checked in the kernel, check 2 of the
blank half being Typed's (`typed`) or the one with growth and rank of
`Utmost/Grow.lean` (`grow`). The modules under `Generated/Trail/` are not in
the repository; write them with
`python3 decidability/docket4x2/trailcert.py --emit decidability/data/4x2-trail-pass.tsv lean`
from the repository root, then `cd lean && lake build TrailBatch`.
-/
