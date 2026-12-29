"""Track the defects of one catalog collision over time: positions of every
defect at a list of times, so velocities of unidentified ones can be read,
and a brute-force period test of each unknown defect (any (p, d), p <= PMAX).

python3 -I track.py CAT.pkl X Y CLASS_T,CLASS_X [T]
"""
import os
import pickle
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'swap'))
sys.path.insert(0, os.path.join(HERE, '..', 'literature'))
import st          # noqa: E402
import lib2        # noqa: E402,F401
import hreg        # noqa: E402,F401
from st import ES, defects  # noqa: E402

d = pickle.load(open(sys.argv[1], 'rb'))
x, y = sys.argv[2], sys.argv[3]
c = tuple(int(z) for z in sys.argv[4].split(','))
T = int(sys.argv[5]) if len(sys.argv) > 5 else 12000
v1, v2, o, ok = d['data'][(x, y)][c]
t0 = max(v1[0], v2[0])
f = st.Field([(x, v1), (y, v2)], t0, margin=T + 600)
marks = [T // 4, T // 2, 3 * T // 4, T]
done = 0
for m in marks:
    f.run(m - done)
    done = m
    out = f.identify()
    print('t=%6d' % f.t, ' '.join('%s@%d' % (n, a) for n, v, (a, b) in out))
# period search for unknowns at the end: take each unknown defect's cells
s = f.string()
ds, _ = defects(s, f.trust + 2, f.W - f.trust - 2)
for a, b, pl, pr, w in ds:
    names = [n for n, v, (aa, bb) in f.identify() if aa == a + f.x_lo]
    if names and not names[0].startswith('?'):
        continue
    lo = max(0, a - 60)
    hi = min(len(s), b + 60)
    word = s[lo:hi]
    # pad with ether of the right phases and test periods
    found = None
    for p in range(1, 400):
        for dd in range(-p, p + 1):
            if st.periodic(word, p, dd):
                found = (p, dd)
                break
        if found:
            break
    print('unknown at %d..%d width %d len %d: period %s' % (a + f.x_lo, b + f.x_lo, w, b - a, found))
