"""For runs with C-crossings outside the closed set: the crossing parse's start (absolute cell),
the floor (lower cell of the topmost 11 below the start), per crossing."""
import sys, random
from fresh import T, PATS, audit, tstr

def floor_below(tape, i):
    for k in range(i, 0, -1):
        if tape[k] == 1 and tape[k + 1] == 1: return k
    return None

def runone(q, cells, pos, N=300000, off=60):
    L = len(cells) + off + 3000
    tape = [0] * L
    for i, c in enumerate(cells): tape[off + i] = c
    pos += off
    hi = max([i for i in range(L) if tape[i]] + [pos])
    ev = []; sw = None
    for t in range(N):
        if t % 4 == 0 and audit.member(PATS, q, tape, pos): return 'enter', t, ev
        if pos <= 2 or pos >= L - 3: return 'edge', t, ev
        a = T[q, tape[pos]]
        if a is None: return 'halt', t, ev
        if q == 0 and tape[pos] == 1: sw = pos - 1
        if q == 3 and tape[pos] == 0 and pos > hi and tape[pos - 1] == 0 and tape[pos - 2] == 0 \
                and not audit.member(PATS, q, tape, pos):
            fl = floor_below(tape, sw) if sw is not None else None
            ev.append((t, None if sw is None else sw - off, None if fl is None else fl - off))
        w, d, q2 = a; tape[pos] = w; pos += d; q = q2
        if w == 1 and pos - d > hi: hi = pos - d
    return 'fuel', N, ev

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); n = int(sys.argv[2]); smax = int(sys.argv[3])
    bad = 0; tot = 0
    for k in range(n):
        span = rng.randint(3, smax); cells = [rng.randint(0, 1) for _ in range(span)]
        q = rng.randint(0, 3); p = rng.randrange(span)
        res, t, ev = runone(q, cells, p)
        if len(ev) >= 2:
            tot += 1
            ok = all(ev[k + 1][1] is not None and (ev[k][1] is None or ev[k + 1][1] < ev[k][1] or ev[k+1][1]==ev[k+1][2]) for k in range(len(ev) - 1))
            if not ok: bad += 1
            print('OK ' if ok else 'BAD', res, tstr(cells, p, q, 0, span - 1), ev)
    print('two-crossing runs', tot, 'violations', bad)
