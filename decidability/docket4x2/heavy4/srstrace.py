#!/usr/bin/env python3
"""srstrace.py SRS WORD-WITH-MARKER [-all]: run a one-marker SRS leftmost-first, printing the
string after each rule (or only at turns: rules whose marker changes kind) (heavy4)."""
import sys
rules = []
for line in open(sys.argv[1]):
    line = line.split('#')[0].strip()
    if not line: continue
    l, r = line.split('->'); rules.append((l.split(), r.split()))
s = sys.argv[2].split(); allp = '-all' in sys.argv
mk = lambda s: [c for c in s if c not in '01' and c not in ('W', 'E')]
step = 0
print('%4d %s' % (step, ' '.join(s)))
while True:
    for i in range(len(s)):
        hit = None
        for j, (l, r) in enumerate(rules):
            if s[i:i+len(l)] == l: hit = (j, l, r); break
        if hit: break
    else: break
    j, l, r = hit; before = mk(s)
    s = s[:i] + r + s[i+len(l):]; step += 1
    if allp or mk(s) != before:
        print('%4d r%-2d %s' % (step, j, ''.join(s).replace('W', '|').replace('E', '')))
