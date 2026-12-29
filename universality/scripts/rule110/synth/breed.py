"""Breeders: does any converter in the front's stream keep depositing
objects that are not A-family (a stationary C, a slow mover) on its right?
Such a converter would be a fed engine whose output is not only A's, the
one kind of engine the map's conjecture E'(b) rules out and that no lane
looked for as such (T3 drops C1s during its transient).

Converters receding at about 0.1 cells per step leave old debris behind, so
at time T anything non-A between 150 and SPAN cells right of the converter
was made in the last few SPAN / 0.1 steps.  Per seed: the converter's kind
(zoo.py's word) and the non-A objects found there at T1 and at T2.

python3 -I breed.py STATE MODE SEED0 N T1 T2 [SPAN] [workers]
"""
import os
import sys
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'conv'))
import convlib as C          # noqa: E402
import zoo                   # noqa: E402


def near_debris(xv, n, t, lo_guess, span):
    ids = C.snap(xv, n, t, lo_guess)
    k = 0
    while k < len(ids) and C.is_stream(ids[k][0]):
        k += 1
    if k >= len(ids):
        return None, []
    x0 = ids[k][2][0]
    out = []
    for nm, v, ab in ids[k + 1:]:
        d = ab[0] - x0
        if d > span:
            break
        if d < 150 or nm == 'A' or (nm.startswith('A~w') and not C.is_stream(nm)):
            continue
        out.append((zoo.short(nm), d))
    return x0, out


def one(args):
    state, mode, seed, T1, T2, span = args
    jk = zoo.junk(mode, seed)
    row, i = C.make(state, jk, L=T2 // 2 + 6000)
    snaps, n = C.evolve(row, [T1, T2])
    r = []
    for T in (T1, T2):
        x0, deb = near_debris(snaps[T], n, T, i - T // 2 - 400, span)
        r.append((None if x0 is None else x0 - i, deb))
    return state, seed, r


if __name__ == '__main__':
    state = int(sys.argv[1]); mode = sys.argv[2]
    s0, N, T1, T2 = (int(a) for a in sys.argv[3:7])
    span = int(sys.argv[7]) if len(sys.argv) > 7 else 2500
    wk = int(sys.argv[8]) if len(sys.argv) > 8 else 8
    jobs = [(state, mode, s, T1, T2, span) for s in range(s0, s0 + N)]
    flagged = 0
    with Pool(wk) as pool:
        for st_, sd, r in pool.imap_unordered(one, jobs, chunksize=4):
            (x1, d1), (x2, d2) = r
            if d2:
                flagged += 1
                print(st_, sd, 'T1', x1, d1[:6], 'T2', x2, d2[:6], flush=True)
    print('flagged', flagged, 'of', N)
