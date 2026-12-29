"""Is a non-fatal hit invisible on the far side of the gun?  For every
placement of a frontal A (and of a B from behind) that leaves the gun at
(0, 0), compare the cells on the other side of the gun with an undisturbed
run at the same time: right of the core [gun + 41, gun + R] for the
frontal A, left of it [gun - L, gun) for the B.

python3 -I invis.py [T] [L] [R]
"""
import os
import sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dlib                                   # noqa: E402
import corehit                                # noqa: E402

if __name__ == '__main__':
    T = int(sys.argv[1]) if len(sys.argv) > 1 else 1540
    L = int(sys.argv[2]) if len(sys.argv) > 2 else 340
    R = int(sys.argv[3]) if len(sys.argv) > 3 else 1000
    row, g0 = corehit.base(T + 200)
    ref = dlib.Run(row, g0)
    ref.advance(T)
    s0, g = ref.gpos()
    right0 = s0[g + dlib.CORE:g + R]
    left0 = s0[g - L:g]
    for side, X, far in (('ahead', 'A', 'right'), ('behind', 'B', 'left')):
        hist = Counter()
        for j in range(77):
            for jx in range(dlib.period_of(X)):
                for d in (0, 14):
                    r0 = dlib.Run(row, g0)
                    r0.advance(j)
                    r, dist = dlib.insert(r0, side, X, jx, d)
                    r.advance(T - j)
                    s, gg = r.gpos()
                    if s[gg:gg + dlib.CORE] != dlib.CORE_STR:
                        hist['dead or moved'] += 1
                        continue
                    if far == 'right':
                        same = s[gg + dlib.CORE:gg + R] == right0
                    else:
                        same = s[gg - L:gg] == left0
                    hist['live, far side ' + ('identical' if same else 'DIFFERENT')] += 1
        print(side, X, dict(hist), flush=True)
