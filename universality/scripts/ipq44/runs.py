"""Longest runs of equal reads, and missing factors, in determined windows
versus random words of the same lengths."""
import sys, random
from sim import parse
from window import realize, turn
prog = parse(sys.argv[1]); n0 = int(sys.argv[2]); chains = int(sys.argv[3])
N = len(prog); rng = random.Random(9)
det = []
for c in range(chains):
    phi = rng.randrange(N); n = n0
    p = sum(1 for k in range(n) if prog[(phi + k) % N] == 0)
    q = realize(prog, phi, n, [rng.randint(0, 1) for _ in range(p)])
    for i in range(6):
        phi2, q, n2, w = turn(prog, phi, q, n)
        if i >= 1 and len(w) > 50: det.append(w)
        phi, n = phi2, n2
        if n < 60: break
def longest(w, b):
    best = cur = 0
    for x in w:
        cur = cur + 1 if x == b else 0; best = max(best, cur)
    return best
rnd = [[rng.randint(0, 1) for _ in w] for w in det]
for name, ws in (('determined', det), ('random', rnd)):
    s = ''.join(''.join(map(str, w)) + '|' for w in ws)
    k = 12
    fac = {s[i:i + k] for i in range(len(s) - k) if '|' not in s[i:i + k]}
    print('%-10s windows %d reads %d  mean longest 0-run %.2f 1-run %.2f  max %d %d  missing 12-factors %d of 4096' % (
        name, len(ws), sum(map(len, ws)), sum(longest(w, 0) for w in ws) / len(ws), sum(longest(w, 1) for w in ws) / len(ws),
        max(longest(w, 0) for w in ws), max(longest(w, 1) for w in ws), 4096 - len(fac)))
