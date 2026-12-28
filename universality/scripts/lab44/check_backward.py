"""Cross-check the backward closure against forward runs: a start (0, q)
halts iff it is in the closure (when the closure is finite)."""
import sys, random
from backward import closure
from sys_ipq import push

def halts(prog, q, periods=400, cap=5000):
    q = list(q)
    for _ in range(periods):
        for c in prog:
            if c == 0:
                q, _ = push(q)
            else:
                if not q:
                    return True
                q = q[1:]
        if len(q) > cap:
            return False
    return None

prog = [0 if ch == 'P' else 1 for ch in sys.argv[1]]
seen, size, ml = closure(prog)
assert seen is not None
rng = random.Random(4)
bad = agree = 0
for _ in range(3000):
    n = rng.randint(0, 12)
    q = tuple(rng.randint(0, 1) for _ in range(n))
    h = halts(prog, q)
    inside = (0, q) in seen
    if h is None:
        continue
    if h != inside:
        bad += 1
    else:
        agree += 1
print(sys.argv[1], 'closure', size, 'agree', agree, 'disagree', bad)
