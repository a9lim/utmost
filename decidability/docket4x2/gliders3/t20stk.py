"""T20's macro run on two stacks of gaps (`4x2-gliders2.md` section 8).

`L`: the gaps left of the turn's 1, nearest first; `R`: the gaps right of it, nearest first; a
list ends where the tape goes blank.  `step` is one turn, `run` follows turns to a fate, `start`
builds the exempt starts.  `python3 t20stk.py N` checks fates and turn counts against the cell
model `t20cells.py` from N random starts.
"""
import random
import sys

def step(L, R):
    m = 0
    while m < len(L) and L[m] == 1:
        m += 1
    if m == len(L):
        return ('left',)
    k = L[m]
    if k == 0:
        return ('halt',)
    rest = L[m + 1:]
    if k % 2 == 1:
        b = (k - 3) // 2
        nl = [1] * (b + 1) + ([1 + rest[0]] + rest[1:] if rest else [])
        return ('T', nl, [2 * m] + R, 'O', m, k)
    a = (k - 2) // 2
    if a >= 1:
        B = [2 * m + 2] + [1] * (a - 1) + ([1 + rest[0]] + rest[1:] if rest else [])
    else:
        B = ([2 * m + 2 + rest[0]] + rest[1:]) if rest else []
    C = []
    R = list(R)
    while True:
        if not R:
            return ('T', [1] + C + B, [], 'E', m, k)
        if R[0] >= 1:
            return ('T', [1] + C + B, [R[0] - 1] + R[1:], 'E', m, k)
        if len(R) == 1:
            return ('glider',)
        C = [R[1] + 1] + C
        R = R[2:]

def run(L, R, limit=100000):
    tr = []
    for n in range(limit):
        tr.append((L, R))
        if R == [] and L[:2] == [1, 4]:
            return 'cyc', tr
        r = step(L, R)
        if r[0] != 'T':
            return r[0], tr
        L, R = r[1], r[2]
    return 'limit', tr

def gaps_nearest(l):
    """l nearest-first bits -> gaps (zeros before each 1)."""
    out = []
    z = 0
    for c in l:
        if c:
            out.append(z); z = 0
        else:
            z += 1
    return out

def start(w, s):
    """w rightward input bits left of the head, s head bit; tape w [B s] 1."""
    l = list(reversed(w))
    if s == 0:
        return gaps_nearest(l), [0]
    return [1] + gaps_nearest(l), []


if __name__ == '__main__':
    from t20cells import run as crun
    rnd = random.Random(5)
    bad = 0
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    for it in range(N):
        n = rnd.randint(1, 40)
        w = [rnd.randint(0, 1) for _ in range(n)]
        if rnd.random() < 0.5:
            for i in range(1, n):
                if w[i] and w[i - 1]: w[i] = 0
        s = rnd.randint(0, 1)
        S = {i - n for i in range(n) if w[i]}
        if s == 0: S.add(1); x = 0
        else: S.add(0); x = 2
        k1, t1 = crun(S, x)
        k2, t2 = run(*start(w, s))
        if k1 != k2 or len(t1) != len(t2):
            bad += 1
            if bad < 5: print(k1, k2, len(t1), len(t2), w, s)
    print(N, 'starts,', bad, 'disagreements')
