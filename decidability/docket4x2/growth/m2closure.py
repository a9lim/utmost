# Is the set S of real tails (tape from f0-W on, at call starts) closed under arrivals from an
# arbitrary left context?  For each t in S and each left context c (|c| <= CL) and each call
# start j in c (cell before is 0 or j = 0), run F on (c t)[j:], record nests past f0 and the
# new tail.  S is collected from real runs (m2glang's census on all words to N, random to M).
import sys, itertools, random
from collections import Counter
from m2ev import F as Fev, Esc, strip
from m2tape import Tape, Esc as Esc2
import m2glang
sys.setrecursionlimit(100000)
def collect(N, seed, M, K, W):
    seen = Counter(); starts = Counter()
    for n in range(1, N+1):
        for x in itertools.product((0,1), repeat=n):
            if not x[-1]: continue
            T = Tape(x); f0 = T.far()
            try: m2glang.F(T, 0, 'top', f0, -W, seen, starts)
            except Esc2: pass
    random.seed(seed)
    for _ in range(K):
        n = random.randint(5, M); p = random.choice([0.2, 0.35, 0.5, 0.65])
        x = tuple(1 if random.random() < p else 0 for _ in range(n)) + (1,)
        if random.random() < 0.4: x = (0,) * random.randint(1, 40) + x
        T = Tape(x); f0 = T.far()
        try: m2glang.F(T, 0, 'top', f0, -W, seen, starts)
        except Esc2: pass
    return set(seen)
def tl(s): return tuple(1 if c == '1' else 0 for c in s)
if __name__ == '__main__':
    N, seed, M, K, CL, W = map(int, sys.argv[1:7])
    S = collect(N, seed, M, K, W)
    print('S size', len(S), sorted(S, key=lambda s: (len(s), s)))
    new = Counter(); bad = Counter()
    for t in S:
        tt = tl(t)
        for cl in range(0, CL + 1):
            for c in itertools.product((0,1), repeat=cl):
                w = c + tt          # f0 sits at index cl + W of w
                f0 = cl + W
                for j in range(0, cl + 1):
                    if j >= 1 and w[j-1] == 1: continue
                    log = []
                    try:
                        Ty, v = Fev(w[j:], j, log); esc = False
                    except Esc:
                        esc = True
                    for e, q in log:
                        if e == 'nest' and q + 2 > f0: bad[(t, ''.join(map(str, c)), j, q + 2 - f0)] += 1
                    if esc: continue
                    out = strip((w[:j-2] if j >= 2 else ()) + (v if j >= 2 else v[2-j:]))
                    # new tail from f0-W = index cl
                    nt = ''.join('1' if b else '.' for b in out[cl:]) if len(out) > cl else ''
                    if nt not in S: new[(nt, t)] += 1
    print('new tails (not in S):', len(set(k[0] for k in new)))
    for k, v in sorted(new.items())[:30]: print('  ', k, v)
    print('nests past f0:', len(bad))
    for k, v in sorted(bad.items())[:20]: print('  ', k, v)
