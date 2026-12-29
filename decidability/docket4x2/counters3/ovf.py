"""ovf.py SPEC SET N SEED [SIDE]: random starts; count right- (or left-, SIDE=L) frontier visits
in a right-moving (left-moving) state outside the closed set before the run enters or halts."""
import random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit
from collections import Counter
spec, setf, N, seed = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
side = sys.argv[5] if len(sys.argv) > 5 else 'R'
T = audit.parse(spec); pats = audit.load(setf)
SHOW = os.environ.get('SHOW')
rng = random.Random(seed)
res = Counter()
for k in range(N):
    span = rng.randint(4, 40)
    cells = [rng.randint(0, 1) for _ in range(span)]
    pad = 3000
    tape = [0] * pad + cells + [0] * pad
    pos = pad + rng.randrange(span); q = rng.randrange(4)
    lo, hi = pad, pad + span - 1
    o = 0; out = 'open'; ex = []
    for i in range(200000):
        if i % 8 == 0 and audit.member(pats, q, tape, pos):
            out = 'enter'; break
        a = T[q, tape[pos]]
        if a is None:
            out = 'halt'; break
        w, d, q2 = a
        if pos > hi:
            hi = pos
            if side == 'R' and not audit.member(pats, q, tape, pos):
                o += 1; ex.append(audit.show(q, tape, pos))
        if pos < lo:
            lo = pos
            if side == 'L' and not audit.member(pats, q, tape, pos):
                o += 1; ex.append(audit.show(q, tape, pos))
        tape[pos] = w; pos += d; q = q2
        if pos < 10 or pos > len(tape) - 10:
            break
    res[(out, min(o, 9))] += 1
    if SHOW and o >= int(SHOW):
        print(out, i, o, ex[:3])
print(sorted(res.items()))
