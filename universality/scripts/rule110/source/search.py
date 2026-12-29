"""Random converters in the front's stream: junk of J cells (eventD lane's
plug.make placement), T steps; read the newest run of single A's right of
the last stream object (width-2 A-family objects) and its gap classes.

Per seed: the run length, the class sequence (newest first, i.e. in the
order they will arrive at a plug downstream: reversed), its least period m
(over the newest 4m gaps at least), and whether every cyclic pair is in the
C2 loop's table G (srclib.G_PAIRS).

python3 -I search.py STATE J SEED0 N T [L] [WORKERS]  > out.tsv
"""
import os
import sys
import random
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def analyse(ids):
    # rightmost stream object
    last = -1
    for i, (n, v, ab) in enumerate(ids):
        if n.startswith('A~w2#'):
            last = i
    rest = ids[last + 1:]
    # first run of consecutive single A's
    i = 0
    while i < len(rest) and rest[i][0] != 'A':
        i += 1
    j = i
    while j < len(rest) and rest[j][0] == 'A':
        j += 1
    run = rest[i:j]
    pre = [n for n, v, ab in rest[:i]]
    return run, pre


def least_period(seq, maxm=12):
    for m in range(1, maxm + 1):
        if len(seq) >= 3 * m and all(seq[t] == seq[t + m] for t in range(len(seq) - m)):
            return m
    return None


def one(args):
    state, J, s, T, L = args
    import conv
    from srclib import kclass, good_cyclic
    rnd = random.Random(s)
    junk = ''.join(rnd.choice('01') for _ in range(J))
    try:
        out, i0 = conv.run(state, junk, T, L)
    except Exception as e:      # noqa: BLE001
        return (state, J, s, 'err', str(e)[:60])
    ids = out[T]
    run, pre = analyse(ids)
    if len(run) < 4:
        return (state, J, s, len(run), '', None, None, ','.join(pre[:6]))
    ks = []
    for (n1, v1, _), (n2, v2, _) in zip(run, run[1:]):
        ks.append(kclass((v2[0] - v1[0], v2[1] - v1[1])))
    seq = ks[::-1]            # arrival order at a plug on the right is
    seq = ks                  # newest-first reading; periodicity is the same
    # use the newest gaps (left end) for the steady state
    m = least_period(ks[:min(len(ks), 40)])
    good = None
    pat = ''
    if m:
        p = ks[:m][::-1]       # one period in arrival order
        good = good_cyclic(p)
        pat = ''.join(map(str, p))
    sp = [run[t + 1][2][0] - run[t][2][0] for t in range(min(len(run) - 1, 2 * (m or 3)))]
    return (state, J, s, len(run), pat, m, good, ','.join(pre[:6]), sp)


if __name__ == '__main__':
    state, J, s0, N, T = (int(a) for a in sys.argv[1:6])
    L = int(sys.argv[6]) if len(sys.argv) > 6 else 15000
    Wk = int(sys.argv[7]) if len(sys.argv) > 7 else 4
    jobs = [(state, J, s, T, L) for s in range(s0, s0 + N)]
    with Pool(Wk) as p:
        for r in p.imap_unordered(one, jobs, chunksize=4):
            print('\t'.join(map(str, r)), flush=True)
