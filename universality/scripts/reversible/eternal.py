"""Garbage that survives every sequence of read shifts (reversible.md section 2).

A garbage region between two packets is one contiguous word, read at one
shift e (bit j at run ks[(e + j) % P]); its emission is the next region,
read at the carry of the pass, which a packet to its left can set to any
shift of E.  `survives(G, depth)` asks that G and every emission of it,
under every sequence of shifts in E, not halt for `depth` passes.

    python3 eternal.py scan NAME PMAX KMAX LMAX DEPTH
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from garbage import em, canonical, THRESH  # noqa: E402


def emission(name, word, ks, e):
    P = len(ks)
    out = []
    for j, b in enumerate(word):
        x = em(name, b, ks[(e + j) % P])
        if x is None:
            return None
        out.extend(x)
    return tuple(out)


def survives(name, ks, E, G, depth, cap=3000):
    """True if G survives `depth` passes under every shift sequence (or grows past cap)."""
    frontier = [tuple(G)]
    for _ in range(depth):
        nxt = set()
        for w in frontier:
            if len(w) > cap:
                continue
            for e in E:
                x = emission(name, w, ks, e)
                if x is None or not x:
                    return False
                nxt.add(x)
        frontier = list(nxt)
        if not frontier:
            return True
    return True


def scan(name, pmax, kmax, lmax, depth):
    c, d = THRESH[name]
    hits = []
    for P in range(2, pmax + 1):
        seen = set()
        for ks in itertools.product(range(kmax + 1), repeat=P):
            ks = list(ks)
            if 0 not in ks or c * sum(ks) <= d * P:
                continue
            cks = canonical(ks)
            if cks in seen:
                continue
            seen.add(cks)
            for dd in range(1, P):
                for L in range(1, lmax + 1):
                    for G in itertools.product((0, 1), repeat=L):
                        if survives(name, ks, (0, dd), G, depth):
                            hits.append((tuple(ks), dd, ''.join(map(str, G))))
                            break
                    else:
                        continue
                    break
        print(name, 'P', P, 'programs', len(seen), 'hits so far', len(hits), flush=True)
    return hits


if __name__ == '__main__':
    if sys.argv[1] == 'scan':
        name = sys.argv[2]
        pmax, kmax, lmax, depth = map(int, sys.argv[3:7])
        for h in scan(name, pmax, kmax, lmax, depth)[:30]:
            print(h)


GROW = (2, 0)   # (factor, floor): the shortest final word must be >= max(factor*|G|, floor)


def survives_growing(name, ks, E, G, depth, cap=4000):
    """Every branch survives `depth` passes and the shortest final word is at least
    max(GROW[0] * |G|, GROW[1])."""
    frontier = {tuple(G)}
    for _ in range(depth):
        nxt = set()
        for w in frontier:
            if len(w) > cap:
                nxt.add(w)
                continue
            for e in E:
                x = emission(name, w, ks, e)
                if x is None or not x:
                    return False
                nxt.add(x)
        frontier = nxt
    return min(len(w) for w in frontier) >= max(GROW[0] * len(G), GROW[1])


def scan_growing(name, pmax, kmax, lmax, depth, pmin=2):
    c, d = THRESH[name]
    hits = []
    for P in range(pmin, pmax + 1):
        seen = set()
        for ks in itertools.product(range(kmax + 1), repeat=P):
            ks = list(ks)
            if 0 not in ks or c * sum(ks) <= d * P:
                continue
            cks = canonical(ks)
            if cks in seen:
                continue
            seen.add(cks)
            # skip programs with a smaller period
            if any(P % q == 0 and ks == ks[q:] + ks[:q] for q in range(1, P)):
                continue
            for dd in range(1, P):
                done = False
                for L in range(1, lmax + 1):
                    for G in itertools.product((0, 1), repeat=L):
                        if survives_growing(name, ks, (0, dd), G, depth):
                            hits.append((tuple(ks), dd, ''.join(map(str, G))))
                            done = True
                            break
                    if done:
                        break
        print(name, 'P', P, 'programs', len(seen), 'growing hits so far', len(hits), flush=True)
    return hits


def chain(name, ks, e, G, n, cap=4000):
    """G, Em(G, e), Em(Em(G, e), e), ... for n passes at the constant shift e; None if it halts."""
    out = [tuple(G)]
    for _ in range(n):
        w = out[-1]
        if len(w) > cap:
            out.append(w)
            continue
        x = emission(name, w, ks, e)
        if x is None or not x:
            return None
        out.append(x)
    return out


def one_switch(name, ks, d, G, n):
    """G survives n passes at shift 0 and grows, and every word of that chain
    survives n passes at shift d (one change of carry), and the same with 0 and d swapped."""
    for a, b in ((0, d), (d, 0)):
        ch = chain(name, ks, a, G, n)
        if ch is None or len(ch[-1]) < 2 * len(G):
            return False
        for w in ch[1:]:
            if chain(name, ks, b, w, n) is None:
                return False
    return True


def strict_ok(name, ks, E, G, depth, cap=4000):
    """Every word met under every E-sequence has an emission length mod P that does not
    depend on the shift (the carry passes through up to a constant)."""
    P = len(ks)
    frontier = {tuple(G)}
    for _ in range(depth):
        nxt = set()
        for w in frontier:
            if len(w) > cap:
                continue
            ls = set()
            for e in E:
                x = emission(name, w, ks, e)
                if x is None or not x:
                    return False
                ls.add(len(x) % P)
                nxt.add(x)
            if len(ls) > 1:
                return False
        frontier = nxt
    return True


def scan_pairs(name, pmin, pmax, kmax, lmax, depth, strict=False):
    c, d = THRESH[name]
    hits = []
    for P in range(pmin, pmax + 1):
        seen = set()
        nprog = 0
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
            nprog += 1
            for a, b in itertools.combinations(range(P), 2):
                done = False
                for L in range(1, lmax + 1):
                    for G in itertools.product((0, 1), repeat=L):
                        if survives_growing(name, ks, (a, b), G, depth) and (
                                not strict or strict_ok(name, ks, (a, b), G, depth)):
                            hits.append((tuple(ks), (a, b), ''.join(map(str, G))))
                            done = True
                            break
                    if done:
                        break
        print(name, 'P', P, 'programs', nprog, 'hits so far', len(hits), flush=True)
    return hits
