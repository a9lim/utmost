#!/usr/bin/env python3
"""Run walkabs.py (walk + prefix abstraction) on a list of machines, both sides.
python3 walksweep.py FILE K [LIMIT] > out.tsv"""
import sys, time
from walkabs import analyze, mirror
path, K = sys.argv[1], int(sys.argv[2])
limit = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
n = 0
for line in open(path):
    spec = line.split()[0]
    if spec == 'machine' or '_' not in spec: continue
    n += 1
    if n > limit: break
    t = time.time()
    rl = analyze(spec, K, out=lambda s: None)
    rr = analyze(mirror(spec), K, out=lambda s: None)
    print('%s\t%s\t%s\t%.2f' % (spec, rl, rr, time.time() - t), flush=True)
