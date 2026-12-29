import sys, random
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a2a4a1d3b37ede77e/decidability/docket4x2')
from tm import parse
spec = sys.argv[1]; L = int(sys.argv[2]); N = int(sys.argv[3])
T = parse(spec)
random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 7)
best = {}
def cnt(tape, pos):
    pass
for i in range(N):
    p1 = random.random()
    tape = {j: 1 for j in range(L) if random.random() < p1}
    q = random.randint(0, 3); pos = random.randint(0, L - 1)
    nlo = sum(1 for k in tape if k < pos); nro = sum(1 for k in tape if k > pos)
    nl = nr = 0
    for t in range(10**6):
        s = tape.get(pos, 0)
        if s == 0 and nlo == 0: nl += 1
        if s == 0 and nro == 0: nr += 1
        a = T[(q, s)]
        if a is None: break
        if a[0]: tape[pos] = 1
        else: tape.pop(pos, None)
        if a[1] > 0:
            nlo += a[0]
            if tape.get(pos + 1, 0): nro -= 1
        else:
            nro += a[0]
            if tape.get(pos - 1, 0): nlo -= 1
        pos += a[1]; q = a[2]
    for k, v in (('L', nl), ('R', nr)):
        if v > best.get(k, (-1,))[0]: best[k] = (v, i)
print(L, best)
