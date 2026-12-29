"""Crossing behaviours of words, exact, depth c (Hennie / Shepherdson).

beta(u): entry sequence (q1..qk), k <= c, each a visit from above on what the visit before left ->
the k-th response: a state (came back up), 'H' (halted below), 'I' (never comes back, never halts),
'O' (needs more than c crossings of a boundary below).  beta(x :: v) = F_x(beta(v)); the blank's is
the limit of F_0^k(all I), reached when it repeats.  Closure over the tail DFA: (class, beta) pairs."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from walkabs import table, mirror
def setup(spec, side):
    T, m = table(mirror(spec) if side == 'R' else spec)
    down = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    return T, m, down
def F(T, down, c, x, beta):
    out = {}
    def go(cur, s, pre):
        for q0 in down:
            q, cu, ss, r = q0, cur, s, None
            while r is None:
                a = T[(q, cu)]
                if a is None: r = 'H'; break
                cu = a[0]
                if a[1] == 'L':
                    ss = ss + (a[2],)
                    if len(ss) > c: r = 'O'; break
                    b = beta[ss]
                    if isinstance(b, int): q = b
                    else: r = b
                else: r = a[2]
            out[pre + (q0,)] = r
            if isinstance(r, int) and len(pre) + 1 < c: go(cu, ss, pre + (q0,))
    go(x, (), ())
    return out
def freeze(beta): return tuple(sorted(beta.items()))
def allI(down, c):
    import itertools
    return {e: 'I' for k in range(1, c + 1) for e in itertools.product(down, repeat=k)}
def blank(T, down, c):
    base = allI(down, c)
    b = dict(base); seen = []
    for k in range(10000):
        nb = dict(base); nb.update(F(T, down, c, 0, b))
        if nb == b: return b, k
        b = nb
    raise RuntimeError('blank did not settle')
def closure(spec, side, D, R, c, lim=200000):
    T, m, down = setup(spec, side)
    base = allI(down, c)
    B, k = blank(T, down, c)
    n = len(D)
    # live classes: some extension reaches R
    live = set(R); ch = True
    while ch:
        ch = False
        for l in range(n):
            if l not in live and any(D[l][x] in live for x in range(len(D[0]))): live.add(l); ch = True
    start = (0, freeze(B)); seen = {start: B}; todo = [start]; bad = []
    while todo:
        l, fb = todo.pop(); b = seen[(l, fb)]
        for x in range(len(D[0])):
            l2 = D[l][x]
            if l2 not in live or (l == 0 and x == 0): continue
            nb = dict(base); nb.update(F(T, down, c, x, b))
            key = (l2, freeze(nb))
            if key not in seen:
                seen[key] = nb; todo.append(key)
                if l2 in R and any(nb[(q,)] == 'O' for q in down): bad.append(key)
                if len(seen) > lim: return 'too many', seen, bad, k
    return ('closed' if not bad else 'overflow'), seen, bad, k
if __name__ == '__main__':
    spec, side, D, R = sys.argv[1], sys.argv[2], eval(sys.argv[3]), set(eval(sys.argv[4]))
    for c in [int(x) for x in sys.argv[5].split(',')]:
        v, seen, bad, k = closure(spec, side, D, R, c)
        nb = len({fb for (l, fb) in seen})
        print('c=%d blank settles at %d; %s; %d (class, behaviour) pairs, %d behaviours, %d overflowing tails' % (c, k, v, len(seen), nb, len(bad)), flush=True)
