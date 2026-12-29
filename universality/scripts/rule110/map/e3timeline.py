"""Timeline of the E3-gate probe: non-A defects (position relative to the
C2's insertion, width, speed class) at a list of times.
python3 -I e3timeline.py STATE 'C2@200,Ebar@d' T t1,t2,...
"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'left'))
from chain import run, parse
st = int(sys.argv[1]); specs = parse(sys.argv[2]); T = int(sys.argv[3])
times = [int(x) for x in sys.argv[4].split(',')]
res = run(st, specs, T, times, verbose=False)
for t in times:
    out = res[t]
    nonA = [(a, w, n) for a, w, n in out if not (n == 'A' and w in (2, 6))]
    nA = sum(1 for a, w, n in out if n == 'A' and w == 6)
    n5 = sum(1 for a, w, n in out if n == 'A' and w == 2)
    print('t', t, 'non-A:', nonA[:12], '| single A:', nA, 'A5 objs:', n5)
