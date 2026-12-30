"""Structure words (gap word above the clock) at wall moments of fresh evolutions."""
import sys, random
import gaps
from freshgaps import fresh

def split_clock(S, wtop):
    """S sorted, wtop = floor wall top.  Clock digits: 1s at wtop+2+3k, consecutive from below
    with no other 1 between.  Returns (number of clock units incl. zero digits, digits list, rest gaps)."""
    rest = [x for x in S if x > wtop]
    digits = []; i = 0; pos = wtop + 2
    while i < len(rest):
        # skip virtual zero digits
        if rest[i] == pos: digits.append(1); i += 1; pos += 3
        elif rest[i] > pos + 1 and (rest[i] - pos) % 3 == 0: digits.append(0); pos += 3
        else: break
    struct = rest[i:]
    base = pos - 2  # cell before the next unit's sep... position reference
    g = [struct[0] - (pos - 2)] + [b - a for a, b in zip(struct, struct[1:])] if struct else []
    return digits, g

def run(S, s, limit=100000):
    S = set(S); n = 0; out = []
    while n < limit:
        r = gaps.parse(S, s)
        if r[0] == 'halt': return 'halt', out
        _, S2, ins, nxt, cross, ph, kept, cleared = r
        if (s - 1) in S:
            Ss = sorted(S); d, g = split_clock(Ss, s)
            out.append(tuple(g))
        if cross: return 'cross', out
        S = S2; n += 1
        if nxt is None: return 'walk', out
        s = nxt
    return 'limit', out

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); n = int(sys.argv[2]); amax = int(sys.argv[3]); mmax = int(sys.argv[4])
    seen = {}; res = {}
    for k in range(n):
        m = rng.randint(1, mmax)
        a = [rng.randint(2, amax)] + [rng.randint(1, amax) for _ in range(m - 1)] + [rng.randint(0, amax)]
        S = fresh(a)
        r, out = run(S, 1)
        res[r] = res.get(r, 0) + 1
        for g in out: seen[g] = seen.get(g, 0) + 1
    print(res)
    # abstract: gaps as residues with small exact values
    def ab(x): return str(x) if x <= 5 else '%d+3k' % (x % 3 + (3 if x % 3 < 3 else 0)) if False else (str(x) if x <= 6 else 'r%d' % (x % 3))
    abst = {}
    for g, c in seen.items():
        key = ' '.join(ab(x) for x in g)
        abst[key] = abst.get(key, 0) + c
    for k, v in sorted(abst.items(), key=lambda kv: -kv[1])[:60]: print('%7d  %s' % (v, k))
    print(len(abst), 'abstract structure words')
