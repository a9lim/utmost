"""Section 3's coset scan for V37b (reversible.md section 5).

Words over s = 0, t = 1, cut into groups s^a t; a region is a word that ends
in t.  Read at shift e, group j meets q = qs[(e + j) % P], halts if a > q,
and emits t^(q - a) s.  The trailing s of a region's emission spill into the
first group of the next region; with CYCLIC (the default) they go round to
the region's own front, which is exact for a periodic vacuum and assumes the
packet on the left spills what the region does; without it they are dropped
and nothing spills in.  The carry of a group is its count of t before it, so
a region passes the carry on in the same coset structure when its count of
emitted t agrees mod P/h at the shifts of E.

Programs: P, a target sum sigma, entries 0 .. QMAX, at least one entry below
the largest (else nothing halts).

    python3 v37b_coset.py P SIGMA QMAX LMAX DEPTH [JOBS]
"""
import itertools
import os
import sys
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from garbage import canonical  # noqa: E402


CYCLIC = True


def emission(word, qs, e):
    P = len(qs)
    out = []
    a = 0
    j = 0
    for x in word:
        if x == 0:
            a += 1
            continue
        q = qs[(e + j) % P]
        if a > q:
            return None
        out.extend([1] * (q - a))
        out.append(0)
        a = 0
        j += 1
    if a:
        return None  # a region ends in t
    r = 0
    while out and out[-1] == 0:
        out.pop()
        r += 1
    if CYCLIC:
        return tuple([0] * r + out)  # the spill goes round to the front, exact for a periodic vacuum
    return tuple(out)


def check(qs, E, G, depth, step, cap=3000):
    frontier = {tuple(G)}
    for _ in range(depth):
        nxt = set()
        for w in frontier:
            if len(w) > cap:
                nxt.add(w)
                continue
            ls = set()
            for e in E:
                x = emission(w, qs, e)
                if x is None or not x:
                    return False
                ls.add(sum(x) % step)
                nxt.add(x)
            if len(ls) > 1:
                return False
        frontier = nxt
    return min(sum(w) for w in frontier) >= max(4 * sum(G), 24)


def work(args):
    qs, lmax, depth = args
    P = len(qs)
    out = []
    for h in range(2, P):
        if P % h:
            continue
        step = P // h
        for a in range(step):
            E = tuple(sorted((a + i * step) % P for i in range(h)))
            hit = None
            for L in range(1, lmax + 1):
                for G in itertools.product((0, 1), repeat=L - 1):
                    G = G + (1,)
                    if check(qs, E, G, depth, step):
                        hit = G
                        break
                if hit:
                    break
            if hit:
                out.append((tuple(qs), E, ''.join('st'[x] for x in hit)))
    return out


def programs(P, sigma, qmax):
    seen = set()
    for qs in itertools.product(range(qmax + 1), repeat=P):
        if sum(qs) != sigma:
            continue
        qs = list(qs)
        c = canonical(qs)
        if c in seen:
            continue
        seen.add(c)
        if any(P % d == 0 and qs == qs[d:] + qs[:d] for d in range(1, P)):
            continue
        yield qs


if __name__ == '__main__':
    P, sigma, qmax, lmax, depth = map(int, sys.argv[1:6])
    jobs = int(sys.argv[6]) if len(sys.argv) > 6 else 1
    args = [(qs, lmax, depth) for qs in programs(P, sigma, qmax)]
    if jobs > 1:
        with Pool(jobs) as pool:
            res = pool.map(work, args, chunksize=32)
    else:
        res = list(map(work, args))
    hits = [x for r in res for x in r]
    print('V37b P', P, 'sigma', sigma, 'programs', len(args), 'coset hits', len(hits), flush=True)
    for x in hits[:60]:
        print('  ', x)
