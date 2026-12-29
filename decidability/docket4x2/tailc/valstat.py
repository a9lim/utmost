import sys, collections, pickle, os
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4d713cca74ce0bad/decidability/docket4x2')
import extcert as E
from walkabs import table, mirror, left_forever
from tc import tails
def val(t):
    return sum(x << i for i, x in enumerate(t))
def vstats(T, u, q0, steps=200000):
    """for every later sub-visit: val(word below now) vs val(the parent's word at frame start); also first sub-visits"""
    tape = list(u) + [0] * 8; pos = 0; q = q0
    fv = {0: val(tape)}; nsub = {0: 0}; D = []
    for i in range(steps):
        if pos + 2 >= len(tape): tape += [0] * 32
        if all(x == 0 for x in tape[pos:]) and left_forever(T, q): return 'E', D
        a = T[(q, tape[pos])]
        if a is None: return 'H', D
        tape[pos] = a[0]; q = a[2]
        if a[1] == 'L':
            v = val(tape[pos + 1:])
            if nsub[pos] > 0: D.append(v < fv[pos])
            nsub[pos] += 1; pos += 1; fv[pos] = v; nsub[pos] = 0
        else:
            del fv[pos]; del nsub[pos]; pos -= 1
            if pos < 0: return 'C', D
    return '?', D
for line in open(sys.argv[1]):
    spec, side = line.split()
    T, lent, ts = tails(spec, side, int(sys.argv[2]), 40)
    c = collections.Counter(); oc = collections.Counter()
    for t in ts:
        for q in lent:
            r, D = vstats(T, t, q)
            oc[r] += 1
            if r != '?': c.update(D)
    print('%-30s %s %-30s val-falls %d of %d' % (spec, side, dict(oc), c[True], c[True] + c[False]), flush=True)
