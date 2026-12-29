"""Exhaustive search for localized structures of exact period (p, d) in
Rule 110 ether, any width, by the de Bruijn diagram of F^p = shift^d.

A configuration x satisfies x^{t+p}_i = x^t_{i-d} everywhere iff every
window of 2p + 1 cells w = x[i-p .. i+p] has f^p(w) = w[p - d].  Nodes are
windows of 2p cells, an edge appends one cell, and bi-infinite paths are the
(p, d)-periodic configurations.  The ether (period (7, 0) and (1, -4) in
(t, x), x growing right) is a 14-cycle when (p, d) is in its lattice
(d + 4p = 0 mod 14).  A localized structure with ether on both sides (any
phase) is a path that leaves the ether cycle and comes back to it; such a
path exists iff some non-ether node is both reachable from the cycle and
co-reachable to it.  This is complete for the given (p, d): any width, any
number of objects, extended families included.  Martinez, McIntosh and
Seck-Tuoh-Mora ("Gliders in Rule 110", IJUC 2006, Fig. 8) ran de Bruijn
diagrams to 10 generations.

python3 -I debruijn.py p d [p d ...]      (2^(2p+1) windows; p <= 12)
Prints, per (p, d), the number of non-ether nodes on ether-to-ether paths
and, if any, one shortest such configuration.
"""
import sys
import time

import numpy as np

ES = '00010011011111'


def fp_table(p):
    """f^p of every window of 2p + 1 cells (bit j = cell j, left to right)."""
    L = 2 * p + 1
    w = np.arange(1 << L, dtype=np.uint32)
    x = w.copy()
    for _ in range(p):
        a = x
        b = x >> 1
        c = x >> 2
        x = (b | c) & ~(a & b & c)
        L -= 2
        x &= np.uint32((1 << L) - 1)
    return w, x & np.uint32(1)


def search(p, d):
    if (d + 4 * p) % 14:
        return 'not an ether period', None
    n = 2 * p
    w, img = fp_table(p)
    valid = img == ((w >> np.uint32(p - d)) & np.uint32(1))
    # edge (u -> v) for window w: u = w & (2^n - 1), v = w >> 1
    N = 1 << n
    u_of = (w & np.uint32(N - 1)).astype(np.int64)
    v_of = (w >> np.uint32(1)).astype(np.int64)
    eu, ev = u_of[valid], v_of[valid]
    # ether nodes: cells x .. x + n - 1 at t = 0
    eth = set()
    for x0 in range(14):
        s = ''.join(ES[(x0 + j) % 14] for j in range(n))
        eth.add(int(s[::-1], 2))
    is_eth = np.zeros(N, bool)
    is_eth[list(eth)] = True
    # ether cycle sanity: every ether window valid
    ok = all(valid[(e | (int(ES[(x0 + n) % 14]) << n))] for x0, e in
             [(x0, int(''.join(ES[(x0 + j) % 14] for j in range(n))[::-1], 2))
              for x0 in range(14)])
    if not ok:
        return 'ether not invariant (bug)', None

    def closure(src, dst, start):
        seen = start.copy()
        front = start.copy()
        parent = np.full(N, -1, np.int64)
        while front.any():
            m = front[src]
            nxt = np.zeros(N, bool)
            tgt = dst[m]
            new = tgt[~seen[tgt]]
            nxt[new] = True
            parent[new] = src[m][~seen[tgt]]
            seen |= nxt
            front = nxt
        return seen, parent

    # forward from ether, but leaving it: start at non-ether successors
    start = np.zeros(N, bool)
    m = is_eth[eu] & ~is_eth[ev]
    start[ev[m]] = True
    fwd, par_f = closure(eu, ev, start)
    start = np.zeros(N, bool)
    m = is_eth[ev] & ~is_eth[eu]
    start[eu[m]] = True
    bwd, par_b = closure(ev, eu, start)
    print("   reachable from ether %d, co-reachable %d" % (int(fwd.sum()), int(bwd.sum())), flush=True)
    both = fwd & bwd & ~is_eth
    k = int(both.sum())
    if not k:
        return 0, None
    # one witness: walk BFS parents back to the cycle and on to it
    node = int(np.flatnonzero(both)[0])
    path = [node]
    while par_f[path[0]] >= 0:
        path.insert(0, int(par_f[path[0]]))
    while par_b[path[-1]] >= 0:
        path.append(int(par_b[path[-1]]))
    s = format(path[0], '0%db' % n)[::-1]
    for z in path[1:]:
        s += str(z >> (n - 1))
    # pad with 70 ether cells each side, continuing the ether nodes that
    # precede path[0] and follow path[-1]
    rot = {}
    for x0 in range(14):
        rot[int(''.join(ES[(x0 + j) % 14] for j in range(n))[::-1], 2)] = x0
    pre = [rot[int(e)] for e in eu[(ev == path[0]) & is_eth[eu]]][0]
    suc = [rot[int(e)] for e in ev[(eu == path[-1]) & is_eth[ev]]][0]
    left = ''.join(ES[(pre - 70 + j) % 14] for j in range(70)) + ES[pre % 14]
    right = ''.join(ES[(suc + n - 1 + j) % 14] for j in range(70))
    return k, left + s + right


if __name__ == '__main__':
    a = sys.argv[1:]
    for i in range(0, len(a), 2):
        p, d = int(a[i]), int(a[i + 1])
        t = time.time()
        k, s = search(p, d)
        print('(p, d) = (%d, %d): %s non-ether nodes on ether-to-ether paths'
              ' (%.1f s)' % (p, d, k, time.time() - t), flush=True)
        if s:
            print('   witness cells:', s, flush=True)


def verify(s, p, d):
    """Independent check with the swap lane's simulator: s padded with
    ether is exactly (p, d)-periodic, and the defects it holds."""
    import os
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'swap'))
    import st
    w = st.ES * 6
    pl = st.phase_at(s, 0)
    pr = st.phase_at(s, len(s) - 14)
    if pl is None or pr is None:
        return 'ends not ether'
    left = ''.join(st.ES[(x - pl) % 14] for x in range(-84, 0))
    right = ''.join(st.ES[(x - pr) % 14] for x in range(len(s), len(s) + 84))
    full = left + s + right
    ds, _ = st.defects(full, 0, len(full))
    return 'periodic %s, defect widths %s' % (st.periodic(full, p, d), [x[4] for x in ds])


if __name__ == '__main__' and '--verify' in sys.argv:
    pass
