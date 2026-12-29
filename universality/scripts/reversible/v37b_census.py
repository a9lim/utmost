"""Writers and readers among safe V37b packets, over the coset hits of a scan
(reversible.md section 6).

For each hit (program, coset E): safe packets up to GMAX groups with entries
up to AMAX (v37b_coset.check, exact model, alignment), each with a group count
that is 0 mod step so that a row of them stays in the coset.  A *writer pair*
is two safe packets with the same group count whose emitted t counts differ
by a nonzero element of H = step Z_P, at every shift of E alike.  A *reader*
is a safe packet whose emitted word differs between two shifts of E.

    python3 v37b_census.py P SIGMA QMAX LMAX DEPTH GMAX AMAX JOBS
"""
import itertools
import os
import sys
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import v37b_coset as V  # noqa: E402
from v37b_packets import word  # noqa: E402

GMAX = AMAX = 0


def census(hit):
    qs, E = list(hit[0]), hit[1]
    P = len(qs)
    step = P // len(E)
    safe = {}
    for g in range(step, GMAX + 1, step):
        for groups in itertools.product(range(AMAX + 1), repeat=g):
            X = word(groups)
            if V.check(qs, E, X, 7, step):
                ems = [V.emission(X, qs, e) for e in E]
                safe[groups] = ([sum(x) % P for x in ems], len(set(ems)) > 1)
    writers = 0
    for (g0, (d0, _)), (g1, (d1, _)) in itertools.combinations(safe.items(), 2):
        if len(g0) != len(g1):
            continue
        diff = {(b - a) % P for a, b in zip(d0, d1)}
        if len(diff) == 1 and diff != {0} and next(iter(diff)) % step == 0:
            writers += 1
    readers = sum(1 for _, r in safe.values() if r)
    return tuple(qs), E, len(safe), writers, readers


def init(g, a):
    global GMAX, AMAX
    GMAX, AMAX = g, a


if __name__ == '__main__':
    P, sigma, qmax, lmax, depth, gmax, amax, jobs = map(int, sys.argv[1:9])
    progs = V.programs(P, sigma, qmax)
    with Pool(jobs) as pool:
        res = pool.map(V.work, [(q, lmax, depth) for q in progs], chunksize=32)
    hits = sorted({(x[0], x[1]) for r in res for x in r})
    print('V37b P', P, 'sigma', sigma, 'hits (program, coset)', len(hits))
    with Pool(jobs, initializer=init, initargs=(gmax, amax)) as pool:
        out = pool.map(census, hits)
    for row in out:
        print('  ', row[0], row[1], 'safe', row[2], 'writer pairs', row[3], 'readers', row[4])
