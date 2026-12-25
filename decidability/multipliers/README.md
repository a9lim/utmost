# Probes for the multiplier regime of (4, 2)

The scripts behind section 23 of `../targets/4x2-structure.md`, as they were
run on 2026-12-25. They are probes, not tools: they expect to be run from
the repository root with their inputs and each other in a directory
`scratch/` (copy them there), and `orbit.c` and `maxhalt.c` compiled to
`scratch/orbit` and `scratch/maxhalt`. The family tests themselves are in
`examples/multipliers.rs`.

```bash
cargo run --release --example structure -- 4 2 --core scratch/core_4x2.txt
cargo run --release --example multipliers -- scratch/core_4x2.txt --out scratch/core.sweep.txt
cargo run --release --example multipliers -- scratch/core_4x2.txt --dead 14 --out scratch/dead.txt
awk -F'\t' '$2=="NoCut"||$3=="NoCut"' scratch/core.sweep.txt > scratch/nocut.txt
python3 scratch/vcat.py scratch/nocut.txt > scratch/nocut.cat.txt      # ../data/4x2-nocut-visitmaps.tsv
grep -P '\t(RAT|nofit)' scratch/nocut.cat.txt | cut -f1 > scratch/rat.txt
python3 scratch/orbits.py scratch/rat.txt 2000000 > scratch/rat.orbits.txt   # ../data/4x2-rational-orbits.tsv
```

| File | Use |
|---|---|
| `margin.py` | `margin.py LIST [K SEED]`: for each side of each machine (or of a sample of `K`), the margin words up to 120 and how deep the visits to them go |
| `words.py` | the longest margin words of each machine, run-length coded |
| `vmap.py` | `vmap.py LIST v`: the visit map of each deep side, fitted on `n ≤ 36` by residue class |
| `vcat.py` | the same for the `NoCut` sides of a list, with the kind of slope (`S1`, `INT`, `RATk`: `k` classes come back in a rule with a slope that is not an integer) |
| `orbit.c`, `orbits.py` | runs from a block `1^n` in the margin on a blank tape; the margin's length at each entry, and how many entries in a row multiplied it |
| `deadhalt.py` | the test of section 23.4 at depth 2, written apart from the tool |
| `maxhalt.c` | `maxhalt SPAN CAP < specs`: the latest halting step over every start of a span |

In `../data/4x2-nocut-visitmaps.tsv` a rule reads
`LB:[x|u^n|y]m3 0:C[x'|u'|y']4/3n+2 1:h 2:n`: on the left side, state `B`
entering `x u^n y`; by `n mod 3`, back in `C` with `x' u'^(4n/3+2) y'`, a
halt, or no return.
