"""S3 ---1LB_1RC1LC_0LA1RD_1RB0RB. F(L): A on cell v, L = cells <= v nearest first (blank beyond).
Returns ('B'|'D', L') on first move v -> v+1 (state entering v+1), L' = cells <= v, or 'halt'."""
import itertools, sys
sys.setrecursionlimit(100000)
SPEC = '---1LB_1RC1LC_0LA1RD_1RB0RB'
def parse(spec):
    T = {}
    for q, part in enumerate(spec.split('_')):
        for s in range(2):
            a = part[3*s:3*s+3]
            T[(q, s)] = None if a == '---' else (int(a[0]), 1 if a[1] == 'R' else -1, ord(a[2]) - 65)
    return T
T = parse(SPEC)

def hd(L): return L[0] if L else 0
def tl(L): return L[1:]

def F(L):
    if hd(L) == 0: return 'halt'
    L1 = tl(L)
    if hd(L1) == 0: return ('D', [1, 1] + tl(L1))
    L2 = tl(L1)
    if hd(L2) == 0:  # T1
        r = F(tl(L2))
        if r == 'halt': return r
        s, M = r
        if s == 'B': return ('B', [0, 1, 1] + M)
        r2 = F([1] + M)
        if r2 == 'halt': return r2
        return t2(*r2)
    r = F([1] + tl(L2))  # T2
    if r == 'halt': return r
    return t2(*r)

def t2(s, M):
    return ('B', [0, 1] + M) if s == 'D' else ('D', [1, 1] + M)

def strip(w):
    w = list(w)
    while w and w[-1] == 0: w.pop()
    return w

def machine_F(L, cap=10**6):
    tape = {-i: x for i, x in enumerate(L)}
    pos, q = 0, 0
    for t in range(cap):
        s = tape.get(pos, 0)
        a = T[(q, s)]
        if a is None: return 'halt'
        tape[pos] = a[0]; pos += a[1]; q = a[2]
        if pos == 1:
            lo = min([p for p, v in tape.items() if v] + [0])
            return ('BCDA'[q - 1] if False else 'ABCD'[q], strip([tape.get(-i, 0) for i in range(0 - lo + 1)]))
    return 'fuel'

if __name__ == '__main__':
    N = int(sys.argv[1]); bad = 0; tot = 0
    from collections import Counter
    c = Counter()
    for n in range(N + 1):
        for L in itertools.product([0, 1], repeat=n):
            L = list(L)
            a = F(L); b = machine_F(L)
            if a != 'halt': a = (a[0], strip(a[1]))
            tot += 1
            c[a if a == 'halt' else a[0]] += 1
            if a != b:
                bad += 1
                if bad < 5: print(L, a, b)
    print(tot, bad, c)
