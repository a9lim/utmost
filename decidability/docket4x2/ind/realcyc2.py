import sys, time, collections
from realcyc import *
def cycles(E):
    """(non-positive cycle?, negative cycle?) for weights 1-g"""
    nodes = sorted({k for e in E for k in e}, key=str); idx = {k: i for i, k in enumerate(nodes)}
    BIG = len(nodes) + 1; V = len(nodes)
    res = []
    for off in (-1, 1):
        dist = [0] * V; neg = False
        for it in range(V + 1):
            ch = False
            for (a, b), (g, L, q) in E.items():
                w = (1 - g) * BIG + off
                if dist[idx[a]] + w < dist[idx[b]]: dist[idx[b]] = dist[idx[a]] + w; ch = True
            if not ch: break
        else: neg = True
        res.append(neg)
    return res
if __name__ == "__main__":
    spec, side, budget = sys.argv[1], sys.argv[2], float(sys.argv[3])
    t0 = time.time(); N = 8; out = []
    while time.time() - t0 < budget and N <= 30:
        r = []
        for K in (3, 5, 7):
            E = graph(spec, side, N, K, K)
            np_, ng = cycles(E)
            r.append('x' if ng else ('0' if np_ else '.'))
        gmax = max(v[0] for v in E.values())
        out.append('%d:%s/g%d' % (N, ''.join(r), gmax)); N += 2
    print(spec, side, ' '.join(out), flush=True)
    