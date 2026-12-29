#!/usr/bin/env python3
"""survey.py HOLES FEATSETS...: for each machine, the first feature set (from spanlp2) whose LP
is feasible (slack 0), else the least slack. Each feature set 'w1,r3' (same both sides)."""
import sys, io, contextlib, time
import spanlp2
holes = [l.split('\t') for l in open(sys.argv[1]).read().split('\n') if l.strip()]
fsets = [f.split(',') for f in sys.argv[2:]]
for row in holes:
    spec, grp = row[0], row[1]
    best = None; t0 = time.time()
    for fs in fsets:
        with contextlib.redirect_stdout(io.StringIO()):
            res = spanlp2.solve(spec, fs, fs, show=0)
        if best is None or res.fun < best[0]: best = (res.fun, fs)
        if res.fun < 1e-7: break
    print('%s\t%s\t%s\t%.3f\t%.1fs' % (spec, grp, ','.join(best[1]), best[0], time.time() - t0), flush=True)
