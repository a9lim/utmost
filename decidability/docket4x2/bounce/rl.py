import sys, random
from sim import *
# run-length view of t = c xor parity within the hull of support; blank outside shown as '~'
spec = sys.argv[1]; T = parse(spec)
def rlview(q, tape, pos):
    nz = [k for k in tape if tape[k]]
    lo, hi = min(nz + [pos]), max(nz + [pos])
    t = [(tape.get(i, 0) ^ (i & 1)) for i in range(lo, hi + 1)]
    runs = []; i = 0
    while i < len(t):
        j = i
        while j + 1 < len(t) and t[j + 1] == t[i]: j += 1
        runs.append((lo + i, lo + j)); i = j + 1
    out = []
    for a, b in runs:
        L = b - a + 1
        s = str(L)
        if a <= pos <= b: s = '<%d|%d>' % (pos - a, b - pos)
        out.append(s)
    return ' '.join(out)
def run(cfg, n, every=False):
    q, tape, pos = parse_cfg(cfg); lastd = None
    for t in range(n):
        a = T[(q, tape.get(pos, 0))]
        if a is None: print(t, 'HALT', rlview(q, tape, pos)); return
        d = a[1]
        if d != lastd or every:
            print('%5d %s%d %s %s' % (t, chr(65 + q), tape.get(pos, 0), 'R' if d > 0 else 'L', rlview(q, tape, pos)))
        lastd = d
        q, pos = step(T, q, tape, pos)
if __name__ == '__main__':
    run(sys.argv[2], int(sys.argv[3]), len(sys.argv) > 4)
