"""M1: are one-parameter families pre u^n v eventually periodic in their suffix class?
Class of a word T = the D-visit outcomes of x T over contexts x to LC cells."""
import sys, itertools, random
import m1
LC = int(sys.argv[1]); N = int(sys.argv[2]); K = int(sys.argv[3])
def o(w):
    try: r = m1.D(m1.num(w))
    except m1.Inf: return 'I'
    return 'H' if r is None else r & 1
def main():
    random.seed(1)
    C = [''.join(c) for l in range(0, LC+1) for c in itertools.product('01', repeat=l)]
    worst = 0; nonper = []
    for _ in range(K):
        u = ''.join(random.choice('01') for _ in range(random.randint(1, 4)))
        v = ''.join(random.choice('01') for _ in range(random.randint(0, 4))) + '1'
        ids = {}; seq = []
        for n in range(N):
            s = tuple(o(x + u * n + v) for x in C)
            seq.append(ids.setdefault(s, len(ids)))
        # find smallest transient t and period p with seq[i] = seq[i+p] for i >= t
        best = None
        for p in range(1, 9):
            for t in range(0, N - 2 * p):
                if all(seq[i] == seq[i + p] for i in range(t, N - p)): 
                    if best is None or t < best[0]: best = (t, p)
                    break
        if best is None: nonper.append((u, v, len(ids)))
        else: worst = max(worst, best[0])
    print('families', K, 'longest transient', worst, 'not periodic within N:', nonper[:10], len(nonper))
m1.run(main)
