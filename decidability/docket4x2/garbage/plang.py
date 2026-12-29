"""Read the processed language off traces: at each frontier visit, the half-tape between the head
and the farthest cell the run has visited, with long repetitions folded to (block)*.

    plang.py SPEC SIDE N L STEPS [seed]
SIDE L: frontier at the left end (garbage on the right); R: the mirror."""
import os, sys, random, re
from collections import Counter
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import tm

def fold(w):
    out = w
    for p in (4, 3, 2, 1):
        i = 0; res = ''
        while i < len(out):
            b = out[i:i + p]
            if len(b) == p and '*' not in b and '(' not in b and ')' not in b:
                j = i
                while out[j:j + p] == b: j += p
                if (j - i) // p >= 3 and (p == 1 or len(set(b)) > 1) and not any(b == b[:q] * (p // q) for q in range(1, p) if p % q == 0):
                    res += '(' + b + ')*'; i = j; continue
            res += out[i]; i += 1
        out = res
    return out

spec, side, n, L, S = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
seed = int(sys.argv[6]) if len(sys.argv) > 6 else 1
T = tm.parse(spec); m = len(spec.split('_')); random.seed(seed)
shapes = Counter(); ex = {}
for it in range(n):
    cells = [random.randint(0, 1) for _ in range(L)]
    h = random.randrange(L); q = random.randrange(m)
    cfg = (q, {j - h: c for j, c in enumerate(cells) if c}, 0)
    lo = hi = 0; nv = 0
    for t, qq, tape, pos, d in tm.steps(T, cfg, S):
        if qq is None: break
        lo = min(lo, pos); hi = max(hi, pos)
        if tape.get(pos, 0) != 0: continue
        a = T[(qq, 0)]
        if a is None or a[1] != (1 if side == 'L' else -1): continue
        if side == 'L' and pos > lo: continue
        if side == 'R' and pos < hi: continue
        nz = [k for k, v in tape.items() if v]
        if side == 'L' and (not nz or pos < min(nz)):
            p = ''.join(str(tape.get(k, 0)) for k in range(pos + 1, hi + 1))
        elif side == 'R' and (not nz or pos > max(nz)):
            p = ''.join(str(tape.get(k, 0)) for k in range(hi - 1, lo - 1, -1)) if False else ''.join(str(tape.get(k, 0)) for k in range(pos - 1, lo - 1, -1))
        else: continue
        nv += 1
        if nv > 60: break
        if nv < 3: continue
        p = p[:40]
        f = fold(p); shapes[(qq, f)] += 1; ex.setdefault((qq, f), tm.fmt(qq, tape, pos))
tot = sum(shapes.values())
print(spec, side, 'frontier visits', tot, 'shapes', len(shapes))
for (qq, f), c in shapes.most_common(14):
    print('  %5d %s:[0]%s   e.g. %s' % (c, 'ABCDEFGH'[qq], f, ex[(qq, f)][:70]))
