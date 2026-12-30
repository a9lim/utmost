import sys; sys.path.insert(0,'.')
import gaps, vtype, random
from freshgaps import fresh
def desc(S, w):
    v = vtype.vtypes(S, w)
    # drop the clock: leading D's that sit at virtual digit positions with only D's below
    i = 0
    while i < len(v) and v[i][1] == 'D': i += 1
    clock_top = v[i-1][0] if i > 0 else None
    s = []
    prev = None
    for x, t in v[i:]:
        s.append(t + ('' if prev is None else '+%d' % (x - prev)))
        prev = x
    return ' '.join(s)
def run(S, s, limit=100000):
    S = set(S); n = 0; out = []
    while n < limit:
        r = gaps.parse(S, s)
        if r[0] == 'halt': return 'halt', out
        _, S2, ins, nxt, cross, ph, kept, cleared = r
        if (s - 1) in S:
            d = desc(S, s)
            if not out or out[-1] != d: out.append(d)
        if cross: return 'cross%d' % ph, out
        S = S2; n += 1
        if nxt is None: return 'walk', out
        s = nxt
    return 'limit', out
if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]))
    for k in range(int(sys.argv[2])):
        m = rng.randint(1, int(sys.argv[3]))
        a = [rng.randint(2, 4)] + [rng.randint(1, 4) for _ in range(m - 1)] + [rng.randint(0, 4)]
        r, out = run(fresh(a), 1)
        print(a, r, ' | '.join(out))
