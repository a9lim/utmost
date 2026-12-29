"""What comes out of a plug fed by a converter's replayed output: the
gliders right of the plug's start after T steps, and the gap classes of
the single A's among them.
python3 -I outof.py STATE JUNK T M REPS PLUG [shift]
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from srclib import st, kclass, Field          # noqa: E402
import conv                                    # noqa: E402
import replay                                  # noqa: E402

state = int(sys.argv[1]); junk = conv.junk_of(sys.argv[2])
T, M, reps = (int(a) for a in sys.argv[3:6]); spec = sys.argv[6]
shift = int(sys.argv[7]) if len(sys.argv) > 7 else 0
period, exact, gaps = replay.output_gaps(state, junk, T, M)
items = replay.build(period, reps, shift)
t0 = max(v[0] for g, v in items)
pl = replay.plug_items(items[-1][1], spec, t0)
allit = items + pl
t0 = max(v[0] for g, v in allit)
a0, b0 = st.core_at(pl[0][0], pl[0][1], t0)
span = b0 - st.core_at('A', items[0][1], t0)[0]
TT = int(1.5 * span * 0.9)
f = Field(allit, t0, margin=2 * TT + 200)
f.run(TT)
ids = f.identify()
first = next((i for i, (n, v, ab) in enumerate(ids) if n != 'A'), len(ids))
right = ids[max(0, first - 2):]
print([(n, ab[0] - a0) for n, v, ab in right][:200])
outs = []
last = max((i for i, (n, v, ab) in enumerate(right) if n != 'A' or ab[0] < a0), default=-1)
for n, v, ab in right:
    pass
A = [(n, v, ab) for n, v, ab in right[2:] if n == "A"]
ks = [kclass((v2[0] - v1[0], v2[1] - v1[1])) for (_, v1, _), (_, v2, _) in zip(A, A[1:])]
print('A right of the plug start, gap classes left to right:', ks)
print('spacings:', [b[2][0] - a[2][0] for a, b in zip(A, A[1:])])
