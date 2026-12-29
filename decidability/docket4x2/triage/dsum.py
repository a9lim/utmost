#!/usr/bin/env python3
"""dsum.py DUMP...: the leftover transitions of UTMOST_RANK_DUMP reports, grouped.

For each report: the count, then the most common left side states (with their
shortest word), right side states, and (state, symbol, direction) among the
leftovers.
"""
import os
import re
import sys
from collections import Counter

PAT = re.compile(r'\s+([RL]) \((\d+),([A-Z]),(\d),(\d+)\) -> \((\d+),([A-Z]),(\d),(\d+)\)\s+e\.g\. ([A-Z]):(\S*)\[(\d)\](\S*)')

for path in sys.argv[1:]:
    rows = [m.groups() for m in map(PAT.match, open(path)) if m]
    status = ''
    for line in open(path):
        if line.startswith(('rank found', 'NO RANK', 'error')):
            status = line.strip()[:90]
            break
    print('== %s: %d leftovers; %s' % (os.path.basename(path), len(rows), status))
    if not rows:
        continue
    lw = {}
    rw = {}
    for r in rows:
        lw[r[1]] = r[10]
        rw[r[4]] = r[12]
    L = Counter(r[1] for r in rows)
    R = Counter(r[4] for r in rows)
    QS = Counter((r[2], r[3], r[0]) for r in rows)
    print('  left: ' + ', '.join('%s(%s)x%d' % (a, lw[a] or '-', c) for a, c in L.most_common(8)))
    print('  right: ' + ', '.join('%s(%s)x%d' % (b, rw[b] or '-', c) for b, c in R.most_common(8)))
    print('  q/s/dir: ' + ', '.join('%s%s%s x%d' % (q, s, d, c) for (q, s, d), c in QS.most_common(8)))
