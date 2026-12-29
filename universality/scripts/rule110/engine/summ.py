"""Summarise engine_log.tsv: per (kind, T, K, p3, clock), counts of results and max time."""
import sys, collections, os
LOG = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'engine_log.tsv')
c = collections.defaultdict(collections.Counter); mt = collections.defaultdict(float)
for line in open(LOG):
    f = line.rstrip('\n').split('\t')
    if len(f) < 8: continue
    key = tuple(f[:5]); c[key][f[6]] += 1; mt[key] = max(mt[key], float(f[7][:-1]))
for k in sorted(c, key=lambda k: (k[0], int(k[1][2:]), int(k[2][2:]), k[3], k[4])):
    print('\t'.join(k), dict(c[k]), f'max {mt[k]:.1f}s')
