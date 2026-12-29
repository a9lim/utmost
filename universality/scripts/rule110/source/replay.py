"""Replay a converter's output against a plug.

The output's exact gap vectors are read from a run of conv.py (STATE JUNK,
T steps): the newest NPER periods of its single-A run.  A synthetic train
repeats that period REPS times (exact world lines, so the train is what the
converter would emit forever), and a plug (a list of gliders left to right,
glider:phase:gap) sits to its right.  Probe 100 cells right of the plug's
last glider; 'dark' = nothing passes before the train's last A could reach
the plug's start.

python3 -I replay.py STATE JUNK T M REPS PLUG [shift]
  M: the output's period in A's; PLUG e.g. C2:0:30 or C2:0:30,C1:3:500
  shift: start the train at a later A of the period (alignment), default 0
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from srclib import st, kclass, place_right, Field, probe_run   # noqa: E402
import conv                                                     # noqa: E402
import search                                                   # noqa: E402


def output_gaps(state, junk, T, M, L=20000):
    out, i0 = conv.run(state, junk, T, L)
    run, pre = search.analyse(out[T])
    vs = [v for n, v, ab in run]
    gaps = [(b[0] - a[0], b[1] - a[1]) for a, b in zip(vs, vs[1:])]
    # newest gaps are on the left; arrival order at a plug on the right is
    # right to left.  Take the newest 3M gaps and check exact periodicity.
    g = gaps[:3 * M]
    per = [(a, b) for a, b in zip(g, g[M:])]
    exact = all(st.reduce((b[0] - a[0], b[1] - a[1]), ((3, 2), (0, 0))) == (0, 0)
                or (b[0] - a[0], b[1] - a[1]) in ((0, 0),)
                or ((b[0] - a[0]) % 3 == 0 and (b[1] - a[1]) * 3 == 2 * (b[0] - a[0]))
                for a, b in per)
    period = g[:M]           # left to right = newest first
    return period, exact, gaps


def build(period_lr, reps, shift=0):
    """period_lr: gap vectors (right A minus left A), left to right.  The
    train: reps periods; returns items left to right."""
    gl = (period_lr * (reps + 2))[shift:shift + reps * len(period_lr)]
    vs = [(0, 0)]
    for w in gl:
        t, x = vs[-1]
        vs.append((t + w[0], x + w[1]))
    return [('A', v) for v in vs]


def plug_items(last_v, spec, t0):
    items = []
    prev = ('A', last_v)
    for part in spec.split(','):
        g, j, gap = part.split(':')
        v = place_right(prev[0], prev[1], g, int(j), int(gap), t0=t0)
        items.append((g, v))
        prev = (g, v)
    return items


def test(period_lr, reps, spec, shift=0):
    items = build(period_lr, reps, shift)
    t0 = max(v[0] for g, v in items)
    pl = plug_items(items[-1][1], spec, t0)
    allit = items + pl
    t0 = max(v[0] for g, v in allit)
    _, a_first, _ = st.instance_cells(st.LIB[pl[0][0]], pl[0][1], t0, 0, 0)
    a, b = st.core_at(pl[-1][0], pl[-1][1], t0)
    span = b - st.core_at('A', items[0][1], t0)[0]
    T = int(1.5 * span) + 3000
    f = Field(allit, t0, margin=T + 200)
    devs, last, first = probe_run(f, b + 100, T)
    tcut = 1.5 * (a_first - st.core_at('A', items[0][1], t0)[0])
    return first, tcut, f


if __name__ == '__main__':
    state = int(sys.argv[1])
    junk = conv.junk_of(sys.argv[2])
    T, M, reps = (int(a) for a in sys.argv[3:6])
    spec = sys.argv[6]
    shift = int(sys.argv[7]) if len(sys.argv) > 7 else 0
    period, exact, gaps = output_gaps(state, junk, T, M)
    print('period (left to right):', period, 'classes', [kclass(w) for w in period],
          'exactly periodic' if exact else 'NOT periodic')
    for sh in ([shift] if len(sys.argv) > 7 else range(M)):
        first, tcut, f = test(period, reps, spec, sh)
        print('shift', sh, 'first passage', first, 'cut', int(tcut),
              'DARK' if first is None or first > tcut else 'LEAK')
