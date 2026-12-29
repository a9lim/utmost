"""classify.py SPEC PATTERNS N SEED STEPS: random starts (as audit.py); for each run that neither
halts nor enters, print the final config in squeezed form plus head displacement and extent."""
import sys, random
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-ab16f4cd3e7a881bc/decidability/docket4x2/counters3')
import audit as A
spec, path, N, seed, steps = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
T = A.parse(spec); pats = A.load(path); rng = random.Random(seed)
pad = 1 << 16
for _ in range(N):
    span = rng.randint(6, 50); cells = [rng.randint(0, 1) for _ in range(span)]
    q = rng.randrange(4); pos = rng.randrange(span)
    start = A.show(q, bytearray(cells), pos)
    tape = bytearray(pad) + bytearray(cells) + bytearray(pad); p = pos + pad; mn = mx = p
    fate = 'open'
    for t in range(steps):
        if t % 64 == 0 and A.member(pats, q, tape, p): fate = 'enter'; break
        if p <= 0 or p >= len(tape) - 1: fate = "escape"; break
        a = T[q, tape[p]]
        if a is None: fate = 'halt'; break
        w, d, q = a; tape[p] = w; p += d; mn = min(mn, p); mx = max(mx, p)
    if fate == 'escape': print('ESCAPE', start, t, 'right' if p > pad else 'left'); continue
    if fate == 'open':
        ones = [i for i in range(len(tape)) if tape[i]]
        print('%s | head %+d extent %d..%d ones %d..%d | %s' % (start, p - pad - pos, mn - pad, mx - pad, ones[0] - pad, ones[-1] - pad, A.show(q, tape, p)[:200]))
