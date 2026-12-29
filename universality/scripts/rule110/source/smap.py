"""A parked glider as a map on periodic single-A streams.

Input: a period of gaps in arrival order, each k:S (class k, fixed-time
spacing about S), or a converter replay (conv:STATE:JUNK:T:M).  The train
repeats it REPS times; the glider sits right of the first-arriving A.
Output: gliders that passed, the single-A gap classes in arrival order and
the least period.

python3 -I smap.py PERIOD REPS [glider] [jc]
  PERIOD: e.g. 1:160  or 1:520,3:540  or conv:3:seed:20:513:40000:3
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from srclib import st, kclass, wvec, place_right, Field   # noqa: E402
import replay                                              # noqa: E402
import search                                              # noqa: E402


def period_of(spec):
    if spec.startswith('conv:'):
        import conv
        _, state, junk, T, M = spec.split(':', 1)[1].rsplit(':', 3)[0].split(':', 1)[0], None, None, None, None
        parts = spec.split(':')
        state = int(parts[1]); T = int(parts[-2]); M = int(parts[-1])
        junk = conv.junk_of(':'.join(parts[2:-2]))
        period, exact, gaps = replay.output_gaps(state, junk, T, M)
        return period          # left to right
    arr = []
    for item in spec.split(','):
        k, S = item.split(':')
        arr.append(wvec(int(k), int(S)))
    return arr[::-1]           # arrival order -> left to right


def run(period_lr, reps, g='C2', jc=0):
    items = replay.build(period_lr, reps)
    t0 = max(v[0] for gg, v in items)
    vC = place_right('A', items[-1][1], g, jc, 30, t0=t0)
    allit = items + [(g, vC)]
    a0, b0 = st.core_at(g, vC, t0)
    span = b0 - st.core_at('A', items[0][1], t0)[0]
    TT = int(1.5 * span * 0.85)
    f = Field(allit, t0, margin=2 * TT + 300)
    f.run(TT)
    ids = f.identify()
    # passed: everything right of the rightmost non-A object
    last = max((i for i, (n, v, ab) in enumerate(ids) if n != 'A'), default=-1)
    nonA = [(n, ab[0] - a0) for n, v, ab in ids if n != 'A']
    out = ids[last + 1:]
    ks = [kclass((v2[0] - v1[0], v2[1] - v1[1])) for (_, v1, _), (_, v2, _) in zip(out, out[1:])]
    sp = [b[2][0] - a[2][0] for a, b in zip(out, out[1:])]
    arr = ks[::-1]
    newest = ks[:min(len(ks), 30)]
    m = search.least_period(newest)
    return nonA, ks, sp, m


if __name__ == '__main__':
    per = period_of(sys.argv[1])
    reps = int(sys.argv[2])
    g = sys.argv[3] if len(sys.argv) > 3 else 'C2'
    jc = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    nonA, ks, sp, m = run(per, reps, g, jc)
    print('non-A gliders (x - plug):', nonA[:12])
    print('passed A gaps, newest first:', ks[:30])
    print('spacings:', sp[:30])
    if m:
        print('period', m, 'necklace in arrival order:', ks[:m][::-1])
