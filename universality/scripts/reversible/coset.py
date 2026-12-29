"""Garbage transparent to a coset of a proper subgroup of Z_P (reversible.md
section 3).

A packet does not know the carry it is emitted at, so if it adds delta != 0
to the carry, the downstream garbage must tolerate E and E + delta: the set of
carries met by garbage is a union of cosets of the subgroup the deltas
generate.  It must be proper (a dead run rules out all of Z_P), so P is
composite and the carry lives in a coset a + H, H = (P/h) Z_P of order h.

For every program (a dead run, no smaller period, mean above the threshold),
every proper subgroup H != 0 and every coset E = a + H, look for a seed up to
length LMAX whose words under every E-sequence of DEPTH passes survive and
grow (shortest final word >= max(4|G|, 24)), and whose emission lengths at
the shifts of E agree mod H (so the carry leaves the garbage in the same
coset structure).

    python3 coset.py NAME P KMAX LMAX DEPTH [JOBS]
"""
import itertools
import os
import sys
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from eternal import emission  # noqa: E402
from garbage import canonical, THRESH  # noqa: E402

NAME = None


ALIGN = True   # also ask that the count mod step never change (section 6)


def check(ks, E, G, depth, step, cap=3000):
    P = len(ks)
    frontier = {tuple(G)}
    r0 = (len(tuple(G))) % step
    for _ in range(depth):
        nxt = set()
        for w in frontier:
            if len(w) > cap:
                nxt.add(w)
                continue
            ls = set()
            for e in E:
                x = emission(NAME, w, ks, e)
                if x is None or not x:
                    return False
                ls.add(len(x) % step)
                if ALIGN and len(x) % step != r0:
                    return False
                nxt.add(x)
            if len(ls) > 1:
                return False
        frontier = nxt
    return min(len(w) for w in frontier) >= max(4 * len(G), 24)


def subgroups(P):
    """(step, order) for subgroups H = step Z_P of order >= 2, Z_P itself
    included (step 1: garbage that survives at every phase)."""
    if os.environ.get('COSET_WHOLE_ONLY'):
        return [(1, P)]
    return [(P // h, h) for h in range(2, P + 1) if P % h == 0]


def work(args):
    ks, lmax, depth = args
    P = len(ks)
    out = []
    for step, h in subgroups(P):
        for a in range(step):
            E = tuple(sorted((a + i * step) % P for i in range(h)))
            for L in range(1, lmax + 1):
                hit = None
                for G in itertools.product((0, 1), repeat=L):
                    if check(ks, E, G, depth, step):
                        hit = G
                        break
                if hit:
                    out.append((tuple(ks), E, ''.join(map(str, hit))))
                    break
    return out


def programs(name, P, kmax):
    c, d = THRESH[name]
    seen = set()
    for ks in itertools.product(range(kmax + 1), repeat=P):
        ks = list(ks)
        if 0 not in ks or c * sum(ks) <= d * P:
            continue
        cks = canonical(ks)
        if cks in seen:
            continue
        seen.add(cks)
        if any(P % q == 0 and ks == ks[q:] + ks[:q] for q in range(1, P)):
            continue
        yield ks


def _init(name):
    global NAME
    NAME = name


if __name__ == '__main__':
    NAME = sys.argv[1]
    P, kmax, lmax, depth = map(int, sys.argv[2:6])
    jobs = int(sys.argv[6]) if len(sys.argv) > 6 else 1
    progs = list(programs(NAME, P, kmax))
    args = [(ks, lmax, depth) for ks in progs]
    if jobs > 1:
        with Pool(jobs, initializer=_init, initargs=(NAME,)) as pool:
            res = pool.map(work, args, chunksize=64)
    else:
        res = list(map(work, args))
    hits = [x for r in res for x in r]
    print(NAME, 'P', P, 'kmax', kmax, 'programs', len(progs), 'coset hits', len(hits), flush=True)
    for x in hits:
        p2 = (len(x[0]) + sum(x[0])) & (len(x[0]) + sum(x[0]) - 1) == 0
        print('  ', x, 'sigma', sum(x[0]), 'P+sigma=2^e' if p2 else '')
