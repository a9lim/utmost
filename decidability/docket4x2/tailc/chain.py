"""For a visit from q0 on W, list the sub-visits (depth, state, word below) that start in state q0
on a word starting with prefix P, with the cells below them (up to 30)."""
import sys, pickle, random
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4d713cca74ce0bad/decidability/docket4x2')
import extcert as E
from walkabs import table, mirror, left_forever
spec, side, q0, P = sys.argv[1], sys.argv[2], 'ABCD'.index(sys.argv[3]), tuple(int(c) for c in reversed(sys.argv[4]))
S = pickle.load(open(sys.argv[5], 'rb'))
T, _ = table(mirror(spec) if side == 'R' else spec)
def show(t): return ''.join(map(str, reversed(E.norm(t))))
ws = [t for t in S if len(t) >= len(P) + 3 and t[:len(P)] == P]
random.Random(0).shuffle(ws)
for w in ws[:int(sys.argv[6])]:
    tape = list(w) + [0] * 64; pos = 0; q = q0; ev = []; res = '?'
    for i in range(20000):
        if pos + 2 >= len(tape): tape += [0] * 64
        if all(x == 0 for x in tape[pos:]) and left_forever(T, q): res = 'E'; break
        a = T[(q, tape[pos])]
        if a is None: res = 'H'; break
        tape[pos] = a[0]; q = a[2]
        if a[1] == 'L':
            pos += 1
            if q == q0 and tuple(tape[pos:pos + len(P)]) == P and len(ev) < 6: ev.append('%d:%s' % (pos, show(tape[pos:])))
        else:
            pos -= 1
            if pos < 0: res = 'C' + 'ABCD'[q]; break
    print('%-28s %-3s %s' % (show(w), res, ' '.join(ev)))
