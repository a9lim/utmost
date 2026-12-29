import sys, itertools
from sim import *
from evalcert import *
c = Cert(open(sys.argv[1]).readline()); T = parse(c.spec)
target = tuple(int(x) for x in sys.argv[2].split(','))
cyc = [tuple(int(x) for x in s.split(',')) for s in sys.argv[3].split(';')]
K = int(sys.argv[4])
def walls(tape, pos):
    nz = [k for k in tape if tape[k]]; lo, hi = min(nz + [pos]), max(nz + [pos])
    return sum(1 for i in range(lo, hi) if tape.get(i, 0) == tape.get(i + 1, 0))
best = 0
for L in range(K + 1):
    for lw in itertools.product((0, 1), repeat=L):
        lw = list(lw)
        if classL(c, lw) != target[0]: continue
        for R in range(0, 4):
            for rw in itertools.product((0, 1), repeat=R):
                rw = list(rw)
                if classR(c, rw) != target[3]: continue
                tape = {}
                for i, x in enumerate(lw):
                    if x: tape[-1 - i] = 1
                if target[2]: tape[0] = 1
                for i, x in enumerate(rw):
                    if x: tape[1 + i] = 1
                q, pos = target[1], 0
                seq = []; w0 = walls(tape, pos); start = fmt(q, tape, pos)
                ok = 0
                for t in range(len(cyc) * 3):
                    left, s, right = config_lists(tape, pos)
                    cl = (classL(c, left), q, s, classR(c, right))
                    if cl != cyc[t % len(cyc)]: break
                    ok = t + 1
                    if T[(q, s)] is None: break
                    q, pos = step(T, q, tape, pos)
                if ok > best:
                    best = ok; print(ok, start, '->', fmt(q, tape, pos), 'walls', w0, '->', walls(tape, pos))
