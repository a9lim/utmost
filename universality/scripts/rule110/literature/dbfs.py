"""The de Bruijn search of debruijn.py by frontier BFS: windows are tested
on the fly, so only nodes reachable from the ether cycle are ever built
(p <= 31, windows of 2p + 1 <= 63 bits).  Same answer as debruijn.search:
the non-ether nodes that lie on an ether-to-ether path of the diagram of
F^p = shift^d, i.e. whether Rule 110 ether holds any localized structure
of exact period (p, d), at any width.

python3 -I dbfs.py p d [p d ...] [--cap N]   (stop if the forward set
                                               passes N nodes)
The slow window (lab speed strictly between -20/77 and 0) holds exactly
the periods r (4, -2) + s (3, 2) with s < r < 107 s / 37; `window(P)`
lists them up to p = P.
"""
import sys
import time

import numpy as np

ES = '00010011011111'


def window(P):
    out = []
    for s in range(1, P):
        for r in range(s + 1, P):
            p, d = 4 * r + 3 * s, 2 * s - 2 * r
            if p > P:
                break
            if 37 * r < 107 * s:
                out.append((p, d))
    return sorted(out)


def fp(w, p):
    x = w.copy()
    L = 2 * p + 1
    for _ in range(p):
        a = x
        b = x >> np.uint64(1)
        c = x >> np.uint64(2)
        x = (b | c) & ~(a & b & c)
        L -= 2
        x &= np.uint64((1 << L) - 1)
    return x & np.uint64(1)


def succ(nodes, p, d):
    """Valid edges out of `nodes`: (src, dst) arrays."""
    n = 2 * p
    w = np.concatenate([nodes, nodes | np.uint64(1 << n)])
    src = np.concatenate([nodes, nodes])
    ok = fp(w, p) == ((w >> np.uint64(p - d)) & np.uint64(1))
    return src[ok], w[ok] >> np.uint64(1)


def member(sorted_arr, q):
    i = np.searchsorted(sorted_arr, q)
    i[i == len(sorted_arr)] = 0
    return sorted_arr[i] == q


def search(p, d, cap=50_000_000):
    if (d + 4 * p) % 14:
        return 'not an ether period', 0
    n = 2 * p
    eth = np.array(sorted(int(''.join(ES[(x0 + j) % 14] for j in range(n))[::-1], 2)
                          for x0 in range(14)), dtype=np.uint64)
    s0, d0 = succ(eth, p, d)
    assert np.isin(eth, d0).all(), 'ether not invariant'
    front = np.unique(d0[~np.isin(d0, eth)])
    seen = front.copy()
    srcs, dsts = [], []
    while len(front):
        s, t = succ(front, p, d)
        srcs.append(s)
        dsts.append(t)
        t = np.unique(t)
        t = t[~np.isin(t, eth)]
        new = t[~member(seen, t)]
        seen = np.sort(np.concatenate([seen, new]))
        front = new
        if len(seen) > cap:
            return 'forward set passed cap %d' % cap, len(seen)
    if not srcs:
        return 0, 0
    src = np.concatenate(srcs)
    dst = np.concatenate(dsts)
    # backward: good = reaches an ether node
    good = np.isin(seen, src[np.isin(dst, eth)])
    idx_src = np.searchsorted(seen, src)
    inF = np.isin(dst, seen)
    idx_dst = np.searchsorted(seen, dst[inF])
    idx_src_in = idx_src[inF]
    while True:
        g2 = good.copy()
        g2[idx_src_in[good[idx_dst]]] = True
        if (g2 == good).all():
            break
        good = g2
    return int(good.sum()), len(seen)


if __name__ == '__main__':
    a = sys.argv[1:]
    cap = 50_000_000
    if '--cap' in a:
        i = a.index('--cap')
        cap = int(a[i + 1])
        a = a[:i] + a[i + 2:]
    if a and a[0] == 'window':
        P = int(a[1])
        a = [str(z) for pd in window(P) for z in pd]
        print('slow window periods to p = %d:' % P, window(P), flush=True)
    for i in range(0, len(a), 2):
        p, d = int(a[i]), int(a[i + 1])
        t = time.time()
        k, F = search(p, d, cap)
        print('(p, d) = (%d, %d): %s non-ether nodes on ether-to-ether paths;'
              ' forward set %d (%.1f s)' % (p, d, k, F, time.time() - t), flush=True)
