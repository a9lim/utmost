"""Words u (top first, from the exhaustive tails) on which a visit from q never ends, and whether a
nested repeat (q, W) inside (q, W) shows it."""
import sys, pickle, collections
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4d713cca74ce0bad/decidability/docket4x2')
import extcert as E
from walkabs import table, mirror, left_forever
spec, side, L = sys.argv[1], sys.argv[2], int(sys.argv[3])
from cex import exact_c
S = exact_c(spec, side, L)
T, _ = table(mirror(spec) if side == 'R' else spec)
def show(t): return ''.join(map(str, reversed(E.norm(t))))
def visit(w, q0, steps=4000):
    tape = list(w) + [0] * 8; pos = 0; q = q0; opened = {}
    for i in range(steps):
        if pos + 2 >= len(tape): tape += [0] * 64
        a = T[(q, tape[pos])]
        if a is None: return 'H', None
        tape[pos] = a[0]; q = a[2]
        if a[1] == 'L':
            pos += 1
            key = (q, tuple(E.norm(tuple(tape[pos:]))))
            if key in opened: return 'REP', (opened[key], pos, show(key[1]), 'ABCD'[q])
            opened[key] = pos
        else:
            pos -= 1
            if pos < 0: return 'C', None
            # visits deeper than pos are closed now
            opened = {k: d for k, d in opened.items() if d <= pos}
    return '?', None
cnt = collections.Counter(); ex = collections.defaultdict(list)
for w in S:
    for q in range(4):
        r, info = visit(w, q)
        if r in ('REP', '?'):
            cnt[(q, r)] += 1
            if len(ex[(q, r)]) < 12: ex[(q, r)].append((show(w), info))
print(cnt)
for k, v in ex.items():
    print('ABCD'[k[0]], k[1])
    for x in v: print('   ', x)
