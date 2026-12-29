"""Exact read point over every within-pair separation n, with a long tail
of 0-pairs (n = 5, 7, 9, ...) that leaders don't finish: what pair 1
really emits when the clean model can't say (its DIFF cases).

For each (c1, n): data = A's right of every Ebar at the end (pair 1's data
plus nothing from the tail, whose reads emit none in band 0); junk = slow
objects other than tail Ebars and the read point's current loop object;
tail = how many tail chars are left.  A read is 'good' if no junk is left
and the tail is intact except for the pairs leaders reached.

python3 diffsweep.py g c1 n0 n1 [K]
"""
import sys
import glib  # noqa: F401  (paths)
import slib
import readpt
from st import LIB

TAIL = [25, 5, 25, 7, 25, 9, 25, 5, 25, 7, 25, 9, 25, 5, 25, 7, 25, 9]
LOOP = {'E2', 'E1', 'D1', 'C2', 'C1', 'F'}


def one(g, c1, n, K=34):
    Ls = [273 + 42 * m for m in [n] + TAIL]
    items = readpt.tape_items(g, c1, K, Ls)
    t0 = max(v[0] for nm, v in items)
    span = slib.st.core_at(*items[-1], t0)[1] - slib.st.core_at(*items[0], t0)[0]
    T = int(span / 0.9) + K * 330 + 2000
    f = slib.Field(items, t0, margin=2 * T + 800, minsep=1)
    f.run(T)
    out = f.identify()
    eb = [i for i, (nm, v, ab) in enumerate(out) if nm == 'Ebar']
    last = eb[-1] if eb else -1
    data = sum(1 for nm, v, ab in out[last + 1:] if nm == 'A')
    slow = []
    for nm, v, ab in out[:last + 1]:
        if nm == 'A' or nm not in LIB:
            if nm != 'A':
                slow.append(nm)
            continue
        if slib.vel(nm) < -0.3:
            continue          # left-movers (exhaust) are harmless
        if nm != 'Ebar':
            slow.append(nm)
    nE = len(eb)
    return data, slow, nE, len(Ls) + 1


if __name__ == '__main__':
    g, c1, n0, n1 = map(int, sys.argv[1:5])
    K = int(sys.argv[5]) if len(sys.argv) > 5 else 34
    for n in range(n0, n1 + 1):
        data, slow, nE, nchar = one(g, c1, n, K)
        print('c1=%d n=%3d  data=%2d  chars left %2d/%d  slow: %s' % (
            c1, n, data, nE, nchar, ' '.join(slow) or '-'), flush=True)
