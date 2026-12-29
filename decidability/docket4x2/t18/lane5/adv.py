# Adversarial run-list model of T17's rounds.  State (pre, Y): Y = determined suffix of runs
# (single-0 separators, zero-length runs allowed); pre = 'N' (canonical point at Y[0]) or 'A'
# (an adversarial prefix of runs before Y).  G = max future growth events.
import sys, functools
sys.setrecursionlimit(100000)
K = int(sys.argv[1]) if len(sys.argv)>1 else 3
FMAX = int(sys.argv[2]) if len(sys.argv)>2 else 4
VMAX = int(sys.argv[3]) if len(sys.argv)>3 else 12

def psi(ts, R):
    # ts: tokens in order written (first nearest R); R: list of cells
    for t in ts:
        R = ([1] if not t else [1,1,0]) + R
    return R
def cells(Y):
    out=[]
    for i,a in enumerate(Y):
        out += [1]*a
        if i < len(Y)-1: out.append(0)
    return out
def runs(c):
    # c starts at a run (first cell may be 0 => zero-length first run); trailing zeros => zero runs
    out=[0]
    for x in c:
        if x==1: out[-1]+=1
        else: out.append(0)
    # drop trailing empty runs (trailing zeros of the tape are blank)
    while len(out)>1 and out[-1]==0: out.pop()
    return out

def cpass(Y, e0):
    """C pass over Y with effective first run e0. Returns ('esc'|'cyc') or
    ('stop', i, m, ks, x, R) where blocks ks[0..i-1] (k per passed run), stop block m at run i,
    x the first cell of Y[i+1] (or None for growth), R the cells after x."""
    ks=[]; e=e0
    for i in range(len(Y)):
        if e % 2 == 1:
            if i == len(Y)-1: return ('esc',)
            ks.append((e-1)//2); e = Y[i+1] + 1; continue
        m = e//2
        if i == len(Y)-1:
            if e == 2: return ('stop', i, m, ks, None, [])  # growth
            return ('cyc',)
        rest = cells(Y[i+1:])
        return ('stop', i, m, ks, rest[0], rest[1:])
    raise Exception

def apass_blocks(m, ks, x):
    """Tokens over x, stop block m, then the passed blocks ks (from the right).  Returns
    ('turn', ts) or ('left', ts, phase) where phase is 'O' or 'Z' entering what is left of Y."""
    ts=[]
    if x == 1: ts.append(True); ph='O'
    else: ts += [False, False, False]; ph='Zs'  # x=0: false for x, then Z on block = false + Z'
    # stop block entered: O -> token already; Zs -> tokens already. Next phase from m:
    if m >= 2: return ('turn', ts)
    ph = 'O'  # m == 1
    for k in reversed(ks):
        ts.append(ph == 'O')
        if k >= 2: return ('turn', ts)
        ph = 'O' if k == 1 else 'Z'
    return ('left', ts, ph)

def norm(pre, Y):
    Y = tuple(Y)
    if len(Y) > K:
        Y = Y[-K:]; pre = 'A'
    Y = tuple(min(v, VMAX) if True else v for v in Y)  # cap (over-approx check later)
    return (pre, Y)

def succ(pre, Y):
    """Yield (growth, state) successors and 'halt' possibilities."""
    out = []
    starts = []
    if pre == 'N':
        starts.append(('c', Y[0]))
    else:
        starts.append(('c', Y[0] + 1))
        for mm in (1, 2):
            starts.append(('m2', mm))
    for kind, v in starts:
        if kind == 'c':
            r = cpass(list(Y), v)
            if r[0] in ('esc', 'cyc'): continue
            _, i, m, ks, x, R = r
            g = 1 if x is None else 0
            if x is None: x = 0
            res = apass_blocks(m, ks, x)
            restcells = R
            if res[0] == 'turn':
                X = [1] + psi(res[1], restcells)
                out.append((g, norm('N', runs(X))))
            else:
                ts, ph = res[1], res[2]
                ts = ts + [ph == 'O']
                Xc = psi(ts, restcells)
                X = runs(Xc)
                out.append(('halt',))
                for f in range(0, FMAX+1):
                    X2 = [X[0] + f] + X[1:]
                    out.append((g, norm('A', X2)))
                    X3 = [X[0] + 1 + f] + X[1:]
                    out.append((g, norm('N', X3)))
        else:
            mm = v
            c = cells(list(Y)); x = c[0]; R = c[1:]
            if x == 1:
                if mm >= 2:
                    X = [1] + psi([True], R); out.append((0, norm('N', runs(X))))
                else:
                    X = runs(psi([True, True], R))  # true for x, true before it
                    out.append((0, norm('A', X)))
            else:
                if mm >= 2:
                    X = [1] + psi([False]*3, R); out.append((0, norm('N', runs(X))))
                else:
                    X = runs(psi([False]*3 + [True], R)); out.append((0, norm('A', X)))
    return out

INF = 10**9
memo = {}; onstack = set()
def G(st):
    if st in memo: return memo[st]
    if st in onstack: return None  # cycle marker
    onstack.add(st)
    best = -INF; cyc = False
    for s in succ(*st):
        if s[0] == 'halt': best = max(best, 0); continue
        g, st2 = s
        v = G(st2)
        if v is None:
            if g > 0: cyc = True
            continue
        if v == INF: best = INF; continue
        if v > -INF: best = max(best, g + v)
    onstack.discard(st)
    if cyc: best = INF
    memo[st] = best
    return best
if __name__ == '__main__':
    for Y in [(2,), (3,1), (2,3), (4,2,3), (2,2,3), (1,1), (3,3)]:
        print(Y, 'N', G(norm('N', Y)), 'A', G(norm('A', Y)))
