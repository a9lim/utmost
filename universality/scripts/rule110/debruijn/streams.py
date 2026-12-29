"""Periodic glider streams of a stationary gun, as rings for dbg/dbc seeds.

A stationary gun of period (P, 0) leaves a stream on each side that is
itself (P, 0)-periodic and spatially periodic.  An A stream is also
(3, 2)-periodic (every A moves along (3, 2), and so does ether), a B stream
(4, -2)-periodic.  So the A streams of period S cells are exactly the rings
of S cells invariant under both F^3 = shift 2 and F^P = id: closed walks of
length S in the (3, 2) de Bruijn diagram (6-cell nodes) that are also
(P, 0)-periodic.  Same for B with (4, -2).

Ring sizes: an A stream with one A per period has A's (P, 0) apart, so its
spatial period is 2P / gcd(P, 3); a B stream's is 2P / gcd(P, 4).  Ether
consistency forces the time increments between consecutive A's (or B's),
written as (t, 0) mod the glider's period, to be = 2 (mod 7); the densest
A packing (Martinez et al.'s staircase 111110^n) is t = 9, the densest B
packing t = 16.

python3 -I streams.py P [S]       rings of the A and B streams at period P
"""
import sys
from math import gcd

ES = '00010011011111'


def step_ring(x):
    n = len(x)
    return [((x[(i) % n] | x[(i + 1) % n]) & (1 - (x[(i - 1) % n] & x[i] & x[(i + 1) % n])))
            for i in range(n)]


def evolve(x, t):
    for _ in range(t):
        x = step_ring(x)
    return x


def shifted(x, d):
    """y[i] = x[i - d]"""
    n = len(x)
    return [x[(i - d) % n] for i in range(n)]


def periodic_ring(x, p, d):
    return evolve(x, p) == shifted(x, d)


def rings(S, gp, gd, P):
    """All rings of S cells invariant under (gp, gd) and (P, 0), up to
    rotation, by DFS over the (gp, gd) window diagram."""
    n = 2 * gp
    L = n + 1

    def fp(w):
        x = w
        for _ in range(gp):
            b, c = x >> 1, x >> 2
            x = (b | c) & ~(x & b & c)
        return x & 1

    ok = [fp(w) == (w >> (gp - gd)) & 1 for w in range(1 << L)]
    out = set()
    # DFS: sequences of S cells; ring windows checked at the end
    # start: every node (n cells)
    sys.setrecursionlimit(10000)
    found = []

    def canon(cells):
        s = ''.join(map(str, cells))
        return min(s[i:] + s[:i] for i in range(len(s)))

    if S <= n + 2:   # small rings: brute force
        for r in range(1 << S):
            cells = [(r >> j) & 1 for j in range(S)]
            if periodic_ring(cells, gp, gd) and periodic_ring(cells, P, 0):
                c = canon(cells)
                if c not in out:
                    out.add(c)
                    found.append(c)
        return found
    for start in range(1 << n):
        cells = [(start >> j) & 1 for j in range(n)]
        stack = [(cells, start)]
        while stack:
            cells, node = stack.pop()
            if len(cells) == S:
                # close the ring: windows starting at S - n .. S - 1
                good = True
                for s0 in range(S - n, S):
                    w = 0
                    for j in range(L):
                        w |= cells[(s0 + j) % S] << j
                    if not ok[w]:
                        good = False
                        break
                if good and periodic_ring(cells, P, 0):
                    c = canon(cells)
                    if c not in out:
                        out.add(c)
                        found.append(c)
                continue
            for b in (0, 1):
                w = node | (b << n)
                if ok[w]:
                    stack.append((cells + [b], w >> 1))
    return found


def ether_count(ring):
    s = ring * 4
    return sum(1 for i in range(len(ring)) if s[i:i + 14] in (ES * 2))


def describe(ring):
    """A rough reading: ether windows per period, and the cells."""
    s = ring * 3
    eth = sum(1 for i in range(len(ring)) if any(s[i:i + 14] == (ES * 2)[r:r + 14] for r in range(14)))
    return 'S=%d, ether windows %d/%d: %s' % (len(ring), eth, len(ring), ring)


if __name__ == '__main__':
    P = int(sys.argv[1])
    SA = 2 * P // gcd(P, 3)
    SB = 2 * P // gcd(P, 4)
    if len(sys.argv) > 2:
        SA = SB = int(sys.argv[2])
    print('P = %d: A rings of %d cells, B rings of %d cells' % (P, SA, SB))
    for name, S, g in (('A', SA, (3, 2)), ('B', SB, (4, -2))):
        rs = rings(S, g[0], g[1], P)
        print(' %s streams (%d):' % (name, len(rs)))
        for r in rs:
            print('   ', describe(r))


# ------------------------------------------------------------------ build
def build_stream(gname, incs, nrep=12, t0=None):
    """Row (string) at time t0 of the stream of glider gname whose
    consecutive instances differ by the time increments incs (cyclically),
    each instance the reference translated by (sum of increments, 0); a
    stationary gun at x ~ 0 would be left of an A stream, right of a B
    stream.  Cores may be closer than st.Field allows; cells between two
    cores are the (common) ether between them.  Returns (row, x_lo, vs)."""
    import os
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'swap'))
    import st
    g = st.LIB[gname]
    vs = []
    T = 0
    for j in range(nrep * len(incs)):
        vs.append((T, 0))
        T += incs[j % len(incs)]
    if t0 is None:
        t0 = T + 10
    cores = []
    for v in vs:
        _, a, b = st.instance_cells(g, v, t0, 0, 0)
        cores.append((a, b, v))
    cores.sort()
    for (a1, b1, v1), (a2, b2, v2) in zip(cores, cores[1:]):
        if a2 < b1:
            raise ValueError('cores overlap')
        if (st.left_phase(g, v1) + g.width) % 14 != st.left_phase(g, v2) % 14:
            raise ValueError('ether mismatch: increments not = 2 mod 7?')
    margin = 60
    x_lo = cores[0][0] - margin
    x_hi = cores[-1][1] + margin
    cuts = [(b1 + a2) // 2 for (a1, b1, _), (a2, b2, _) in zip(cores, cores[1:])]
    bounds = [x_lo] + cuts + [x_hi]
    row = ''.join(st.instance_cells(g, cores[i][2], t0, bounds[i], bounds[i + 1])[0]
                  for i in range(len(cores)))
    return row, x_lo, t0


def stream_ring(gname, incs, P):
    """The ring (one spatial period) of the stream, checked: the middle of
    the built row is (P, 0)- and glider-periodic; returns the canonical
    ring or raises."""
    import os
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'swap'))
    import st
    g = st.LIB[gname]
    gp, gd = g.p, g.d
    S = None
    # spatial period: smallest S > 0 with (0, S) in <(gp, gd), (P, 0)>
    for a in range(1, 4 * P + 1):
        # (0, S) = a (gp, gd) + b (P, 0): a gp + b P = 0
        if (a * gp) % P == 0:
            S = abs(a * gd)
            break
    row, x_lo, t0 = build_stream(gname, incs, nrep=(16 * S + 16 * P) * 2 // sum(incs) + 12)
    x = [int(c) for c in row]
    W = len(x)

    def stepl(y):
        return [0] + [((y[i] | y[i + 1]) & (1 - (y[i - 1] & y[i] & y[i + 1]))) for i in range(1, len(y) - 1)] + [0]

    rows = [x]
    for t in range(max(P, gp)):
        rows.append(stepl(rows[-1]))
    mid = W // 2
    lo, hi = mid - 3 * S - 2 * P, mid + 3 * S + 2 * P
    assert lo > P + 5 and hi < W - P - 5, 'row too short'
    r0 = rows[0]
    # (P, 0)
    if rows[P][lo:hi] != r0[lo:hi]:
        raise ValueError('not (P, 0)-periodic: the instances interact')
    # glider period (gp, gd): row gp cell i == row 0 cell i - gd
    if rows[gp][lo:hi] != r0[lo - gd:hi - gd]:
        raise ValueError('not glider-periodic')
    # spatial period S
    if r0[lo:hi - S] != r0[lo + S:hi]:
        raise ValueError('not spatially periodic with S = %d' % S)
    ring = ''.join(map(str, r0[mid:mid + S]))
    return min(ring[i:] + ring[:i] for i in range(S)), S
