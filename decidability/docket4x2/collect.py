#!/usr/bin/env python3
"""collect.py OUT DIR_OR_FILE...: one certificate line per machine (the
shortest), from every line of the files given or found in the directories."""
import sys, os
best = {}
for p in sys.argv[2:]:
    files = [os.path.join(p, f) for f in sorted(os.listdir(p))] if os.path.isdir(p) else [p]
    for f in files:
        for l in open(f):
            l = l.rstrip('\n')
            if not l.strip() or l.startswith('#'):
                continue
            m = l.split('\t')[0]
            if m not in best or len(l) < len(best[m]):
                best[m] = l
with open(sys.argv[1], 'w') as f:
    for m in sorted(best):
        f.write(best[m] + '\n')
print(len(best), 'machines')
