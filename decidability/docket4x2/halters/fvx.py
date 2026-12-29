import sys, random, re
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a2a4a1d3b37ede77e/decidability/docket4x2')
from tm import parse
spec = sys.argv[1]; L = int(sys.argv[2]); N = int(sys.argv[3]); pats = sys.argv[4:]
T = parse(spec)
random.seed(11)
# pattern: STATES:[s]PREFIX meaning left half blank, head symbol s, right half starts with PREFIX (any after)
# or STATES:PREFIX[s] mirror (right half blank, left half ends with PREFIX nearest head written in tape order)
def compile_pat(p):
    st, rest = p.split(':')
    if rest.startswith('['):
        s = int(rest[1]); pre = rest[3:].replace('.*', '')
        return ('L', set('ABCD'.index(c) for c in st), s, [int(c) for c in pre])
    i = rest.index('[')
    pre = rest[:i].replace('.*', ''); s = int(rest[i+1])
    return ('R', set('ABCD'.index(c) for c in st), s, [int(c) for c in pre][::-1])
cp = [compile_pat(p) for p in pats]
best = [0] * len(cp); bi = [None] * len(cp)
for i in range(N):
    p1 = random.random()
    tape = {j: 1 for j in range(L) if random.random() < p1}
    q = random.randint(0, 3); pos = random.randint(0, L - 1)
    start = (q, dict(tape), pos)
    cnt = [0] * len(cp)
    for t in range(10**6):
        s = tape.get(pos, 0)
        for k, (side, sts, hs, pre) in enumerate(cp):
            if q in sts and s == hs:
                if side == 'L':
                    if not any(v for kk, v in tape.items() if kk < pos) and all(tape.get(pos + 1 + j, 0) == pre[j] for j in range(len(pre))):
                        cnt[k] += 1
                else:
                    if not any(v for kk, v in tape.items() if kk > pos) and all(tape.get(pos - 1 - j, 0) == pre[j] for j in range(len(pre))):
                        cnt[k] += 1
        a = T[(q, s)]
        if a is None: break
        if a[0]: tape[pos] = 1
        else: tape.pop(pos, None)
        pos += a[1]; q = a[2]
    for k in range(len(cp)):
        if cnt[k] > best[k]: best[k] = cnt[k]; bi[k] = start
print(L, list(zip(pats, best)))
