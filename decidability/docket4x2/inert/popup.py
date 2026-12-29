"""Between consecutive far-end hits of an M4 visit, how high up the stack does control go?
Reports, over all words of n cells, the distribution of (depth at hit) - (min depth before next hit)
and the absolute distance from the far end of the frames involved."""
import sys, itertools, collections
sys.setrecursionlimit(100000)
class Stop(Exception): pass
def visit(w, ev):
    T = [int(c) for c in w] + [0] * 200
    cap = len(w) + 120
    stack = []
    def far():
        i = len(T) - 1
        while i >= 0 and T[i] == 0: i -= 1
        return i
    def call(s):
        q = s
        f0 = far()
        while T[q] == 0:
            q += 1
            if q > f0: raise Stop()
        fr = [s, q]; stack.append(fr)
        while True:
            fr[1] = q
            if q > cap: raise Stop()
            f = far()
            if T[q + 1] == 0:
                if q == f: ev.append(('hit', len(stack), q))
                T[q] = 0; T[q + 1] = 1; break
            T[q + 1] = 0
            r = call(q + 2)
            ev.append(('cont', len(stack), q))
            if r == 'B': T[q] = 0; T[q + 1] = 1; break
            if r == 'C': T[q] = 0; T[q + 1] = 1; q += 1; continue
            T[q] = 0; T[q + 1] = 0; q += 3
        stack.pop()
        for i in range(s, q - 1): T[i] = 1
        if q > s: T[q - 1] = 0
        d = q - s
        return 'D' if d == 0 else ('B' if d % 2 else 'C')
    try: call(0)
    except Stop: pass
N0 = int(sys.argv[1]); N1 = int(sys.argv[2])
dist = collections.Counter(); far_dist = collections.Counter(); ex = {}
for n in range(N0, N1 + 1):
    for p in itertools.product('01', repeat=n - 1):
        w = ''.join(p) + '1'
        ev = []
        visit(w, ev)
        hits = [i for i, e in enumerate(ev) if e[0] == 'hit']
        for a, b in zip(hits, hits[1:]):
            d0 = ev[a][1]
            mind = min(e[1] for e in ev[a:b + 1])
            h = d0 - mind
            # distance from far end (at the hit) of the highest frame that continued
            top = [e for e in ev[a:b + 1] if e[0] == 'cont' and e[1] == mind]
            fd = ev[a][2] - (top[0][2] if top else ev[a][2])
            dist[h] += 1; far_dist[fd] += 1
            if h not in ex: ex[h] = w
print('pop-up height between hits:', sorted(dist.items()))
print('far distance of highest continuing frame:', sorted(far_dist.items()))
print('examples:', ex)
