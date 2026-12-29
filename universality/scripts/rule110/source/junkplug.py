"""Random junk as a plug for a synthetic periodic single-A train.

The train repeats a period of gap vectors (a uniform class k at spacing S,
or a converter's replayed period); J random cells overwrite the ether
`off` cells right of the train's first-arriving A; a probe 100 cells right
of the junk counts passages.  Per seed: the first passage time against the
time the train's last A reaches the junk's start (cut).  A permanent plug
stays dark to the cut for every train length.

python3 -I junkplug.py uni K k S J N [seed0] [workers]
python3 -I junkplug.py conv STATE JUNK T M REPS J N [seed0] [workers]
"""
import os
import sys
import random
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from srclib import st, wvec, Field, probe_times     # noqa: E402

CTX = {}


def setup(period_lr, reps):
    import replay
    items = replay.build(period_lr, reps)
    t0 = max(v[0] for g, v in items)
    a_last, b_last = st.core_at('A', items[-1][1], t0)
    a_first = st.core_at('A', items[0][1], t0)[0]
    span = b_last - a_first + 200
    T = int(1.5 * span) + 3000
    return items, t0, b_last, a_first, T


def one(args):
    seed, J, off = args
    items, t0, b_last, a_first, T = CTX['setup']
    f = Field(items, t0, margin=T + 400)
    rnd = random.Random(seed)
    p0 = b_last + off - f.x_lo
    for i in range(J):
        bit = 1 << (p0 + i)
        if rnd.random() < 0.5:
            f.x |= bit
        else:
            f.x &= ~bit
    ts = probe_times(f, b_last + off + J + 100, T)
    cut = 1.5 * (b_last + off - a_first)
    before = [t for t in ts if t < cut]
    last = before[-1] if before else None
    # (seed, last passage before the cut, cut, passages before the cut)
    return seed, last, int(cut), len(before)


def init(setup_args):
    CTX['setup'] = setup(*setup_args)


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'uni':
        K, k, S, J, N = (int(a) for a in sys.argv[2:7])
        s0 = int(sys.argv[7]) if len(sys.argv) > 7 else 0
        Wk = int(sys.argv[8]) if len(sys.argv) > 8 else 4
        period = [wvec(k, S)]
        reps = K
    else:
        import conv
        import replay
        state = int(sys.argv[2]); junk = conv.junk_of(sys.argv[3])
        T, M, reps, J, N = (int(a) for a in sys.argv[4:9])
        s0 = int(sys.argv[9]) if len(sys.argv) > 9 else 0
        Wk = int(sys.argv[10]) if len(sys.argv) > 10 else 4
        period, exact, gaps = replay.output_gaps(state, junk, T, M)
    seeds = list(range(s0, s0 + N))
    if os.environ.get('SEEDS'):
        seeds = [int(a) for a in os.environ['SEEDS'].split(',')]
    jobs = [(s, J, 60) for s in seeds]
    with Pool(Wk, initializer=init, initargs=((period, reps),)) as p:
        res = list(p.imap_unordered(one, jobs, chunksize=4))
    res.sort(key=lambda r: (r[1] if r[1] is not None else -1))
    dark = [r for r in res if r[1] is None or r[1] < r[2] / 3]
    print('dark from a third of the cut on:', len(dark), 'of', len(res))
    for r in res[:12]:
        print(r)
    print('DARK', ','.join(str(r[0]) for r in dark))
