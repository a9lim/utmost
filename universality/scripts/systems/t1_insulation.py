"""First tied class (every marker is also a separator), suffix form, as an abstract system:

    address n < K :  append  z + 1 + u[n],  u[n+1], ..., u[K-1];   z := u[K]
    address K     :  z := z + 1 + u[K]                             (the only pulse)
    address > K   :  terminal

Test of the insulation claim.  Let i1 be the largest position 1 <= i < K with u[i] < i
(a constant that lies below its own position, so that its production contains it again).
Claim: what one symbol of the start queue does can reach the descendants of later symbols
only across symbols that are not below i1; a symbol below i1 is the last one reached, except
that the first such symbol can pass on a bounded amount (the phase of its chain) once.

The script changes one symbol of a random start queue, runs both queues round by round, and
for every start symbol compares what its descendants emit.  It reports how many symbols
below i1 lie strictly between the changed symbol and the farthest start symbol whose
descendants changed."""
import random, sys

def run(u, K, queue, z, rounds, cap=6000):
    """queue: list of (number, root).  Returns per-round dict root -> tuple of emitted numbers."""
    trace = []
    for _ in range(rounds):
        out = []; per = {}
        for n, root in queue:
            if n > K:
                return trace                      # terminal: drop the unfinished round
            if n == K:
                z += 1 + u[K]
                continue
            em = [z + 1 + u[n]] + u[n + 1:K]
            z = u[K]
            per.setdefault(root, []).extend(em)
            out.extend((m, root) for m in em)
        # the open tail stays open; it is carried into the next round as pending weight
        trace.append({r: tuple(v) for r, v in per.items()})
        queue = out
        if len(queue) > cap or not queue:
            break
    return trace

def trial(rng):
    K = rng.randint(4, 9)
    u = [rng.randint(0, K) for _ in range(K + 1)]
    u[K] = rng.choice([0, 0, 1])
    low = [i for i in range(1, K) if u[i] < i]
    if not low:
        return None
    i1 = max(low)
    L = rng.randint(6, 12)
    q = [rng.randint(0, K) for _ in range(L)]
    k = rng.randrange(L)
    q2 = list(q); q2[k] = rng.choice([x for x in range(0, K + 1) if x != q[k]])
    ta = run(u, K, [(n, i) for i, n in enumerate(q)], u[K], 10)
    tb = run(u, K, [(n, i) for i, n in enumerate(q2)], u[K], 10)
    R = min(len(ta), len(tb))
    if R < 4:
        return None
    changed = set()
    for r in range(R):
        for root in range(L):
            if ta[r].get(root) != tb[r].get(root):
                changed.add(root)
    changed.discard(k)
    if not changed:
        return (0, R, 0)
    # farthest changed root, going right cyclically from k
    far = max((root - k) % L for root in changed)
    between = [(k + d) % L for d in range(1, far)]
    lows = sum(1 for j in between if q[j] < i1 and q2[j] < i1)
    return (far, R, lows)

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    hist = {}; n = 0; reach = {}
    while n < 4000:
        t = trial(rng)
        if t is None: continue
        n += 1
        far, R, lows = t
        hist[lows] = hist.get(lows, 0) + 1
        reach[far] = reach.get(far, 0) + 1
    print('trials', n)
    print('symbols below i1 strictly between the change and the farthest changed lineage:', dict(sorted(hist.items())))
    print('distance to the farthest changed lineage:', dict(sorted(reach.items())))
