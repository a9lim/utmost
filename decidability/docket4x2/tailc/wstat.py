import sys, itertools, collections, re
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4d713cca74ce0bad/decidability/docket4x2')
import extcert as E
from walkabs import table, mirror, left_forever
from growth import ext
def wsub_stats(T, u, q0, wf, steps=200000):
    """for every sub-visit, weight of the word below at its start minus weight of the parent's word (the frame's word at frame start)"""
    tape = list(u) + [0] * 8; pos = 0; q = q0
    fw = {0: wf(tape[0:])}; nsub = {0: 0}; D = []
    for i in range(steps):
        if pos + 2 >= len(tape): tape += [0] * 32
        if all(x == 0 for x in tape[pos:]) and left_forever(T, q): return 'E', D
        a = T[(q, tape[pos])]
        if a is None: return 'H', D
        tape[pos] = a[0]; q = a[2]
        if a[1] == 'L':
            w = wf(tape[pos + 1:])
            D.append((nsub[pos] > 0, w - fw[pos]))
            nsub[pos] += 1; pos += 1; fw[pos] = w; nsub[pos] = 0
        else:
            del fw[pos]; del nsub[pos]; pos -= 1
            if pos < 0: return 'C', D
    return '?', D
spec, side, Lw, rx = sys.argv[1], sys.argv[2], int(sys.argv[3]), re.compile(sys.argv[4])
T, m = table(mirror(spec) if side == 'R' else spec)
lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
for name, wf in [('ones', lambda t: sum(t)), ('zeros', lambda t: ext(t) - sum(t)), ('ext', ext), ('2ones-zeros', lambda t: 2*sum(t) - (ext(t)-sum(t)))]:
    c1 = collections.Counter(); c2 = collections.Counter()
    for k in range(Lw + 1):
        for w in itertools.product((0, 1), repeat=k):
            if k and w[-1] == 0: continue
            if not rx.fullmatch(''.join(map(str, reversed(w)))): continue
            for q in lent:
                r, D = wsub_stats(T, w, q, wf)
                for later, d in D: (c2 if later else c1)[d] += 1
    print(name, 'first', sorted(c1.items()), 'later', sorted(c2.items()))
