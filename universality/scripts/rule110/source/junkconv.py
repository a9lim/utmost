"""Random junk as a second-stage converter on a synthetic periodic single-A
train: what single-A necklace comes out?

Train: a period of gaps (srclib/smap PERIOD syntax: k:S,... in arrival
order, or conv:STATE:JUNK:T:M) repeated REPS times; J random cells 60
cells right of the first-arriving A.  After 0.85 of the train has arrived,
read the passed A's (right of the rightmost non-A object), their gap
classes newest first, least period m, necklace (arrival order), and whether
the C2 loop absorbs it at every alignment.

python3 -I junkconv.py PERIOD REPS J N [seed0] [workers]
"""
import os
import sys
import random
from collections import Counter
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from srclib import st, kclass, Field, good_cyclic     # noqa: E402
import replay                                          # noqa: E402
import search                                          # noqa: E402
import smap                                            # noqa: E402

CTX = {}


def init(period_lr, reps):
    items = replay.build(period_lr, reps)
    t0 = max(v[0] for g, v in items)
    a_last, b_last = st.core_at('A', items[-1][1], t0)
    a_first = st.core_at('A', items[0][1], t0)[0]
    TT = int(1.5 * (b_last - a_first) * 0.85)
    CTX['s'] = (items, t0, b_last, TT)


def one(args):
    seed, J = args
    items, t0, b_last, TT = CTX['s']
    f = Field(items, t0, margin=2 * TT + 300)
    rnd = random.Random(seed)
    p0 = b_last + 60 - f.x_lo
    for i in range(J):
        bit = 1 << (p0 + i)
        if rnd.random() < 0.5:
            f.x |= bit
        else:
            f.x &= ~bit
    f.run(TT)
    ids = f.identify()
    last = max((i for i, (n, v, ab) in enumerate(ids) if n != 'A'), default=-1)
    nonA = [n for n, v, ab in ids if n != 'A']
    out = ids[last + 1:]
    ks = [kclass((v2[0] - v1[0], v2[1] - v1[1])) for (_, v1, _), (_, v2, _) in zip(out, out[1:])]
    newest = ks[:30]
    m = search.least_period(newest) if len(newest) >= 3 else None
    neck = tuple(ks[:m][::-1]) if m else None
    good = good_cyclic(list(neck)) if neck else None
    # where is the plug region: x of the rightmost non-A object
    xr = ids[last][2][0] - b_last if last >= 0 else None
    return seed, len(out), neck, good, xr, ','.join(nonA[-4:])


if __name__ == '__main__':
    per = smap.period_of(sys.argv[1])
    reps, J, N = (int(a) for a in sys.argv[2:5])
    s0 = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    Wk = int(sys.argv[6]) if len(sys.argv) > 6 else 4
    with Pool(Wk, initializer=init, initargs=(per, reps)) as p:
        res = list(p.imap_unordered(one, [(s, J) for s in range(s0, s0 + N)], chunksize=4))
    c = Counter((r[2], r[3]) for r in res)
    for (neck, good), n in c.most_common():
        print(n, neck, good)
    for r in sorted(res):
        if r[3]:
            print('GOOD', r)
