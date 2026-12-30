"""Gap-model runs from random B-starts: C-crossings outside A by kind (F wall start,
K climber continuation, O other), and the run's end (halt / walk / A-cross / limit).
A C-crossing is in A iff after its clears the highest 1 below the old top x is a wall top q
with x-q = 2 mod 3, or is x-2 with a wall top q below it, (x-2)-q = 1 mod 3."""
import sys, random
import gaps
SHOW = ''
def gapstr(S, s):
    L = sorted(S); out = []
    for i, p in enumerate(L):
        if i: out.append(str(p - L[i-1]))
        out.append('|' if p == s else '.')
    return ''.join(out)

def crossing_in_A(S2, x):
    below = sorted(p for p in S2 if p < x)
    if not below: return False
    h = below[-1]
    if h - 1 in S2 and (x - h) % 3 == 2: return True
    if h == x - 2 and len(below) >= 2:
        q = below[-2]
        if q - 1 in S2 and (h - q) % 3 == 1: return True
    return False

def run(S, s, limit=300000):
    S = set(S); n = 0; ev = ''
    while n < limit:
        top = max(S)
        r = gaps.parse(S, s)
        if r[0] == 'halt': return 'halt', ev, n
        _, S2, ins, nxt, cross, ph, kept, cleared = r
        if cross and ph == 0: return 'enter', ev, n
        if cross and ph == 1:
            x = top
            if crossing_in_A(S2 - {ins}, x): return 'enter', ev, n
            kind = 'F' if (s - 1) in S else ('K' if (s + 2) in S and (s + 1) not in S else 'O')
            if n == 0: kind = 'I'
            ev += kind
            if SHOW and kind in SHOW: print('  ', kind, gapstr(S, s), '->', gapstr(S2, None))
        S = S2; n += 1
        if nxt is None: return 'walk', ev, n
        s = nxt
    return 'limit', ev, n

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); n = int(sys.argv[2]); smax = int(sys.argv[3])
    dens = float(sys.argv[4]) if len(sys.argv) > 4 else 0.5
    SHOW = sys.argv[5] if len(sys.argv) > 5 else ''
    cnt = {}; ex = {}
    for k in range(n):
        span = rng.randint(3, smax)
        S = {i for i in range(span) if rng.random() < dens}
        if len(S) < 1: continue
        s = rng.choice(sorted(S))
        res, ev, steps = run(S, s)
        key = (res, ev)
        cnt[key] = cnt.get(key, 0) + 1
        if key not in ex or len(S) < len(ex[key][0]): ex[key] = (sorted(S), s)
    for k, v in sorted(cnt.items(), key=lambda kv: -kv[1]): print(v, k, ex[k])
