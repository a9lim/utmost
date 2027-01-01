#!/usr/bin/env python3
"""The batches' theorems for a fold-in, as one proved file for `enum emit`.

    foldin.py HOLES OUT MODS

Reads every `decidability/data/4x2-*-proved.tsv` except the files the run
already folded in (the class run's own, walkw, extent, run, lex, lp), keeps
the rows whose machine is a table of HOLES (the hole list of the last
emission, e.g. `decidability/data/4x2-holes.tsv`), one row per machine (the
batches overlap), and writes them to OUT. MODS gets the modules those rows
name, one a line, for building them before the emission. Cutting to the holes
keeps every table that passes already on its witness, so only the chunks that
hold a hole are written again.
"""
import glob
import os
import sys

FOLDED = {'4x2-proved.tsv', '4x2-walkw-proved.tsv', '4x2-extent-proved.tsv',
          '4x2-run-proved.tsv', '4x2-lex-proved.tsv', '4x2-lp-proved.tsv'}
DATA = os.path.join(os.path.dirname(__file__), '..', '..', 'data')

holes_file, out_file, mods_file = sys.argv[1:4]
holes = {l.split('\t', 1)[0] for l in open(holes_file) if l.strip() and not l.startswith('#')}
rows = {}
other = 0
for f in sorted(glob.glob(os.path.join(DATA, '4x2-*-proved.tsv'))):
    if os.path.basename(f) in FOLDED:
        continue
    for line in open(f):
        if not line.strip() or line.startswith('#'):
            continue
        p = line.rstrip('\n').split('\t')
        if p[0] in holes:
            rows.setdefault(p[0], p)
        else:
            other += 1
with open(out_file, 'w') as out:
    for m in sorted(rows):
        out.write('\t'.join(rows[m]) + '\n')
mods = sorted({p[3] for p in rows.values()})
with open(mods_file, 'w') as out:
    out.write(''.join(m + '\n' for m in mods))
print(f'{len(rows)} holes with a theorem, {len(mods)} modules, {other} rows off the holes',
      file=sys.stderr)
