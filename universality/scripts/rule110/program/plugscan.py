"""Scan: upstream escorts (fixed), then one X at phase j, gap g.  Report
whether, by T, A's still reach the wall (A count right of the last non-A
defect still rising) and where the non-A defects sit in the gun frame.

python3 -I plugscan.py T X upstream(j:gap,...|-) jlist glist
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import plugprobe

T = int(sys.argv[1])
X = sys.argv[2]
up = [] if sys.argv[3] == '-' else [tuple(int(v) for v in s.split(':')) for s in sys.argv[3].split(',')]
js = [int(v) for v in sys.argv[4].split(',')]
gs = [int(v) for v in sys.argv[5].split(',')]
for g in gs:
    for j in js:
        h = plugprobe.run(up + [(j, g, X)], T, T // 4, quiet=True)
        (t1, n1, a1), (t2, n2, a2) = h[-2], h[-1]
        lit = a2 > a1
        far = [p for p in n2 if p[0] > 300 + sum(u[1] for u in up) + 1500]
        tag = 'LIT ' if lit else 'DARK'
        print(tag, 'j=%d g=%d' % (j, g), 'A+%d' % (a2 - a1), n2[:6], flush=True)
