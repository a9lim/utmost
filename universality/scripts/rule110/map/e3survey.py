"""E3 against a left-mover X in all six classes (X's word phased by k
steps, and its distance d stepped by 14 so it meets E3 at different E3
phases).  Per run, at time T: the gadget left of everything (period, or
not periodic), whether raw A^5 objects (width 2) got past it at some point,
and the non-A objects right of it.

python3 -I e3survey.py STATE X K d0 nd T
"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'left'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gadget import analyse
from chain import run
from phased import phased
from collections import Counter

st, X, K, d0, nd, T = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
st = int(st)
tally = Counter()
for k in range(K):
    w = phased(X, k)
    for j in range(nd):
        d = d0 + 14 * j
        specs = [('C2', 200), (w, d)]
        res = analyse(st, specs, T)
        out = run(st, specs, T, [T], verbose=False)[T]
        raw = sum(1 for a, wd, n in out if n == 'A' and wd == 2 and a > 300)
        other = [(a, wd, n) for a, wd, n in out if not (n == 'A' and wd in (2, 6)) and a > -400]
        per = res.get('period')
        key = ('E3' if per == (213, -18) else (str(per) if per else res['status'])) + \
              (' raw-passed' if raw else '') + (' +debris' if other else '')
        tally[key] += 1
        print(k, d, key, other[:4], flush=True)
print(dict(tally))
