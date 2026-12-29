"""T21 macro analysis. At a B0 moment (B reading 0, about to turn right) the head is 'home'.
Right of home: pairs; counter region = maximal prefix of aligned 00/11 pairs; G = the rest.
fast(): set counter region to all 11 and run the real machine to the next B0 moment.
An 'event' is a B0->B0 segment that changes home (increments keep home fixed)."""
import sys, random
sys.path.insert(0, '.')
from tm import parse
SPEC = '1LB---_0RC0LD_0RD1RC_1LA0LB'
T = parse(SPEC)

def run_to_B0(tape, q, pos, limit=10**6):
    """Run until state B reads 0 (B0 moment) after at least one step. Returns (pos, steps) or None on halt."""
    n = 0
    while n < limit:
        s = tape.get(pos, 0)
        a = T[q, s]
        if a is None:
            return None
        w, d, q2 = a
        tape[pos] = w; pos += d; q = q2; n += 1
        if q == 1 and tape.get(pos, 0) == 0:
            return pos, n
    raise RuntimeError('limit')

def top(tape):
    ks = [k for k, v in tape.items() if v]
    return max(ks) if ks else None

def region(tape, h):
    """number r of aligned counter pairs right of h, and whether G is empty (all blank after)."""
    t = top(tape)
    r = 0
    while True:
        a, b = tape.get(h + 1 + 2 * r, 0), tape.get(h + 2 + 2 * r, 0)
        if t is None or h + 1 + 2 * r > t:
            return r, True
        if a != b:
            return r, False
        r += 1

def in_A(tape, h):
    r, clean = region(tape, h)
    return clean

def show(tape, h, lo=None, hi=None):
    ks = [k for k, v in tape.items() if v] + [h]
    lo = min(ks) if lo is None else lo
    hi = max(ks) if hi is None else hi
    return ''.join(('[%d]' % tape.get(i, 0)) if i == h else str(tape.get(i, 0)) for i in range(lo, hi + 1))

def events(tape, h, maxev=10000, trace=False):
    """Abstract event sequence from a B0 moment at h. Returns (outcome, list of events)."""
    evs = []
    for _ in range(maxev):
        r, clean = region(tape, h)
        if clean:
            return 'A', evs
        for i in range(2 * r):
            tape[h + 1 + i] = 1
        res = run_to_B0(tape, 1, h)
        if res is None:
            return 'halt', evs
        h2, n = res
        evs.append(h2 - h)
        if trace:
            print('  ev %+d  %s' % (h2 - h, show(tape, h2)))
        h = h2
    return 'many', evs

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    from collections import Counter
    out = Counter(); lens = Counter()
    for k in range(int(sys.argv[2]) if len(sys.argv) > 2 else 2000):
        sp = rng.randint(4, 40)
        cells = [rng.randint(0, 1) for _ in range(sp)]
        h = rng.randrange(sp)
        cells[h] = 0
        tape = dict(enumerate(cells))
        o, ev = events(tape, h)
        out[o] += 1
        lens[min(len(ev), 50)] += 1
    print(out); print(sorted(lens.items()))
