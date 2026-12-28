"""Balanced segment layouts of N1 (7x3-variants.md section 10).

Cut the stream into segments of one period P, every segment read at the
phases 0 .. P-1, with m markers.  If every letter emits r*P cells, the
emission of segment i is cut into r windows of length P at offset delta:
window 0 is (last delta cells of the emission of letter i-1, first P-delta
of letter i's own), windows 1 .. r-1 lie inside letter i's emission.  With
letters split as (A = first delta cells, B = the rest), r = 1 makes one
pass a two-part one-way reversible partitioned automaton: B stays, A moves
one segment right.

`search` finds, for every program with a dead entry, every rotation, cut and
marker split, the largest product set A x B closed under a pass (from one
seed pair).  `affine` tests each closed r = 1 layout for a labelling of A
and B by bit vectors that makes the local map affine over GF(2).  `grow`
looks for a block G of g segments with e(G) = h G t (h in B, t in A), which
would make a line of letters gain one letter a pass.

    python3 segments.py check                  # bench assertions, P <= 9
    python3 segments.py search P kmax [r]      # r = 1 at P = 12: ~4 minutes
    python3 segments.py affine P kmax
    python3 segments.py show ks delta mA mB    # ks like 1,0,1,2,0,1,1,0,0,1,1,0
    python3 segments.py grow ks delta mA mB gmax
"""
import itertools
import sys

from systems import HALT, emit as sys_emit


def emit(b, k):
    if k == 0:
        return None if b == 0 else ()
    return ((0,) if b else ()) + (1,) + (0, 1) * (k - 1)


def emission(word, ks, start=0):
    out = ()
    for i, b in enumerate(word):
        e = emit(b, ks[(start + i) % len(ks)])
        if e is None:
            return None
        out += e
    return out


def valid_part(part, ks_part):
    return all(not (k == 0 and b == 0) for b, k in zip(part, ks_part))


def closure(ks, delta, r, a0, b0, mA, mB, cap=20000):
    P = len(ks)
    A, B = {a0}, {b0}
    done, table = set(), {}
    while True:
        new = False
        for a in list(A):
            for b in list(B):
                if (a, b) in done:
                    continue
                done.add((a, b))
                e = emission(a + b, ks)
                if e is None or len(e) != r * P:
                    return None
                head, tail = e[:P - delta], e[r * P - delta:]
                inner = [e[s * P - delta:(s + 1) * P - delta] for s in range(1, r)]
                pieces_B = [head] + [w[delta:] for w in inner]
                pieces_A = [tail] + [w[:delta] for w in inner]
                for pb in pieces_B:
                    if not valid_part(pb, ks[delta:]) or sum(pb) != mB:
                        return None
                for pa in pieces_A:
                    if not valid_part(pa, ks[:delta]) or sum(pa) != mA:
                        return None
                table[(a, b)] = (head, inner, tail)
                for pb in pieces_B:
                    if pb not in B:
                        B.add(pb)
                        new = True
                for pa in pieces_A:
                    if pa not in A:
                        A.add(pa)
                        new = True
                if len(A) * len(B) > cap:
                    return None
        if not new:
            return A, B, table


def layouts(P, kmax, r=1, every_seed=False):
    """Yield (ks, rot, delta, mA, mB, A, B, table) for closed layouts of size > 1:
    the largest per (rotation, delta, mA), or every seed's if every_seed."""
    for ks in itertools.product(range(kmax + 1), repeat=P):
        rots = [ks[i:] + ks[:i] for i in range(P)]
        if ks != min(rots):
            continue
        sigma, dead = sum(ks), ks.count(0)
        m = (r + 1) * P - 2 * sigma
        if dead == 0 or not (dead <= m <= P):
            continue
        for rot in set(rots):
            for delta in range(1, P):
                kA, kB = rot[:delta], rot[delta:]
                for mA in range(0, delta + 1):
                    mB = m - mA
                    if not (0 <= mB <= P - delta):
                        continue
                    VA = [a for a in itertools.product((0, 1), repeat=delta)
                          if sum(a) == mA and valid_part(a, kA)]
                    VB = [b for b in itertools.product((0, 1), repeat=P - delta)
                          if sum(b) == mB and valid_part(b, kB)]
                    best = None
                    for a0 in VA:
                        for b0 in VB:
                            c = closure(rot, delta, r, a0, b0, mA, mB)
                            if c is None or len(c[0]) * len(c[1]) < 2:
                                continue
                            if every_seed:
                                yield (ks, rot, delta, mA, mB) + c
                            elif best is None or len(c[0]) * len(c[1]) > len(best[0]) * len(best[1]):
                                best = c
                    if best and not every_seed:
                        yield (ks, rot, delta, mA, mB) + best


def is_affine(f, n):
    c = f[0]
    return all(f[x] ^ f[y] ^ f[x ^ y] ^ c == 0 for x in range(1 << n) for y in range(1 << n))


def affine_labelling(A, B, table):
    """True if some labelling makes (a, b) -> (new a, new b) affine; None if
    |A| or |B| is not a power of two."""
    A, B = sorted(A), sorted(B)
    na, nb = len(A).bit_length() - 1, len(B).bit_length() - 1
    if (1 << na) != len(A) or (1 << nb) != len(B):
        return None
    for la in itertools.permutations(range(len(A))):
        for lb in itertools.permutations(range(len(B))):
            ia = dict(zip(A, la))
            ib = dict(zip(B, lb))
            f = {}
            for a in A:
                for b in B:
                    h, _, t = table[(a, b)]
                    f[(ia[a] << nb) | ib[b]] = (ia[t] << nb) | ib[h]
            if is_affine(f, na + nb):
                return True
    return False


def find_growth_block(ks, delta, A, B, g):
    """Blocks G of g segments with e(G) = h G t, h in B, t in A."""
    P, n, off = len(ks), g * len(ks), len(ks) - delta
    sols, G = [], []

    def rec(e):
        i = len(G)
        if i == n:
            if len(e) == n + P and tuple(e[:off]) in B and tuple(e[off + n:]) in A \
                    and e[off:off + n] == G:
                sols.append(tuple(G))
            return
        for b in (0, 1):
            x = emit(b, ks[i % P])
            if x is None:
                continue
            e2 = e + list(x)
            if len(e2) > n + P:
                continue
            if off + i < len(e) and e[off + i] != b:
                continue
            ok = True
            for j in range(max(len(e), off), len(e2)):
                q = j - off
                if q < i and e2[j] != G[q] or q == i and e2[j] != b:
                    ok = False
                    break
            if ok:
                G.append(b)
                rec(e2)
                G.pop()

    rec([])
    return sols


def check(Pmax=9):
    """Bench: emit is systems.emit('N1'); every closed layout up to Pmax has
    sigma = r m and m = (r + 1) P - 2 sigma, so the program mean is
    r (r + 1) / (2 r + 1) (2/3 at r = 1, 6/5 at r = 2); every r = 1 layout is
    affine; the r = 1 layouts have no growth block of up to 4 segments."""
    for k in range(6):
        for b in (0, 1):
            e, s = emit(b, k), sys_emit('N1', b, k)
            assert (e is None) == (s == HALT) and (e is None or list(e) == s)
    counts = {}
    for r, kmax, Ps in ((1, 2, range(2, Pmax + 1)), (1, 3, range(2, 7)), (2, 2, range(2, 7))):
        for P in Ps:
            for ks, rot, delta, mA, mB, A, B, t in layouts(P, kmax, r):
                sigma, m = sum(ks), mA + mB
                assert sigma == r * m and m == (r + 1) * P - 2 * sigma, (ks, delta)
                if r == 1:
                    assert affine_labelling(A, B, t) is True, (rot, delta)
                    if len(A) * len(B) >= 4:
                        for g in range(1, 5):
                            assert not find_growth_block(rot, delta, A, B, g)
                counts[(r, kmax, P)] = counts.get((r, kmax, P), 0) + 1
    return counts


def show(ks, delta, mA, mB, r=1):
    best = None
    for c in layouts_for(ks, delta, mA, mB, r):
        if best is None or len(c[0]) * len(c[1]) > len(best[0]) * len(best[1]):
            best = c
    A, B, t = best
    A, B = sorted(A), sorted(B)
    ia, ib = {a: i for i, a in enumerate(A)}, {b: i for i, b in enumerate(B)}
    print('program', ks, 'delta', delta)
    print('A:', [''.join(map(str, a)) for a in A])
    print('B:', [''.join(map(str, b)) for b in B])
    for a in A:
        for b in B:
            h, _, tl = t[(a, b)]
            print(f'  (a{ia[a]}, b{ib[b]}) -> stays b{ib[h]}, moves right a{ia[tl]}')
    return A, B, t


def layouts_for(ks, delta, mA, mB, r=1):
    P = len(ks)
    VA = [a for a in itertools.product((0, 1), repeat=delta) if sum(a) == mA and valid_part(a, ks[:delta])]
    VB = [b for b in itertools.product((0, 1), repeat=P - delta) if sum(b) == mB and valid_part(b, ks[delta:])]
    for a0 in VA:
        for b0 in VB:
            c = closure(ks, delta, r, a0, b0, mA, mB)
            if c:
                yield c


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'check':
        print('closed layouts by (r, kmax, P):', check())
    elif cmd in ('search', 'affine'):
        P, kmax = int(sys.argv[2]), int(sys.argv[3])
        r = int(sys.argv[4]) if len(sys.argv) > 4 else 1
        sizes, mus, nonaff, n = {}, set(), 0, 0
        for ks, rot, delta, mA, mB, A, B, t in layouts(P, kmax, r, every_seed=(cmd == 'affine')):
            n += 1
            sizes[(len(A), len(B))] = sizes.get((len(A), len(B)), 0) + 1
            mus.add((sum(ks), mA + mB))
            if cmd == 'affine' and affine_labelling(A, B, t) is not True:
                nonaff += 1
                print('not affine:', rot, delta, sorted(A), sorted(B))
        print('P', P, 'kmax', kmax, 'r', r, 'closed layouts', n, 'sizes |A|,|B|', sizes,
              '(sigma, m)', mus, *(('non-affine', nonaff) if cmd == 'affine' else ()))
    elif cmd in ('show', 'grow'):
        ks = tuple(int(c) for c in sys.argv[2].split(','))
        delta, mA, mB = map(int, sys.argv[3:6])
        A, B, t = show(ks, delta, mA, mB)
        if cmd == 'grow':
            for g in range(1, int(sys.argv[6]) + 1):
                print('growth blocks of', g, 'segments:', len(find_growth_block(ks, delta, set(A), set(B), g)))
