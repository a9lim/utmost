import sys, random
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a2a4a1d3b37ede77e/decidability/docket4x2')
from tm import parse, parse_cfg
spec, side = sys.argv[1], sys.argv[2]
T = parse(spec)
def run(q, tape, pos, cap=10**6, out=True):
    tape = dict(tape); ev = []
    for t in range(cap):
        nz = [k for k, v in tape.items() if v]
        if nz and ((side == 'L' and pos < min(nz)) or (side == 'R' and pos > max(nz))):
            lo, hi = min(nz + [pos]), max(nz + [pos])
            s = ''.join(('ABCD'[q] if tape.get(i,0)==0 else 'abcd'[q]) if i == pos else ('1' if tape.get(i,0) else '0') for i in range(lo, hi+1))
            ev.append((t, s))
        a = T[(q, tape.get(pos, 0))]
        if a is None: return t + 1, ev
        if a[0]: tape[pos] = 1
        else: tape.pop(pos, None)
        pos += a[1]; q = a[2]
    return None, ev
if len(sys.argv) > 3:
    q, tape, pos = parse_cfg(sys.argv[3])
    t, ev = run(q, tape, pos)
    print('halt', t)
    for e in ev: print('%6d %s' % e)
else:
    random.seed(1)
    for i in range(int(sys.argv[4]) if len(sys.argv) > 4 else 5):
        L = 12
        tape = {j: random.randint(0, 1) for j in range(L)}
        q = random.randint(0, 3); pos = random.randint(0, L - 1)
        t, ev = run(q, tape, pos)
        print('halt', t, len(ev))
        for e in ev: print('%6d %s' % e)
