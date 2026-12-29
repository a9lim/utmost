"""What a parked glider does to a long uniform single-A train of class k:
the output's gap classes and spacing, read after the train has fed it a
while.  python3 -I eat.py K k S [glider] [jc] [w_t,w_x]
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from srclib import st, train, wvec, kclass, place_right, Field   # noqa: E402

K, k, S = (int(a) for a in sys.argv[1:4])
g = sys.argv[4] if len(sys.argv) > 4 else 'C2'
jc = int(sys.argv[5]) if len(sys.argv) > 5 else 0
w = tuple(int(a) for a in sys.argv[6].split(',')) if len(sys.argv) > 6 else wvec(k, S)
print('w', w, 'class', kclass(w))
items = train(w, K)
vC = place_right('A', items[-1][1], g, jc, 30)
items = items + [(g, vC)]
T = int(1.5 * K * S * 0.8)
f = Field(items, max(v[0] for gg, v in items), margin=T + 200)
a0, b0 = st.core_at(g, vC, f.t)
f.run(T)
ids = f.identify()
first = next((i for i, (n, v, ab) in enumerate(ids) if n != 'A'), len(ids))
right = ids[max(0, first - 3):]
print('gliders from the plug region rightwards (x - plug):')
print([(n, ab[0] - a0) for n, v, ab in right][:80])
last = max((i for i, (n, v, ab) in enumerate(right) if n != 'A'), default=-1)
outs = right[last + 1:]
ks = [kclass((v2[0] - v1[0], v2[1] - v1[1])) for (_, v1, _), (_, v2, _) in zip(outs, outs[1:])]
sp = [b[2][0] - a[2][0] for a, b in zip(outs, outs[1:])]
print('output A gaps (left to right) classes:', ks[:40])
print('spacings:', sp[:40])
