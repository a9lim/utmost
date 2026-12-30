"""Count C-crossings outside the closed set whose crossing parse started at a B-start that a
walk-back reached after a completed macro step (C0 having set a cell).  'proper' crossings."""
import sys, random
from fresh import T, PATS, audit, tstr

def runone(q, cells, pos, N=400000, off=60):
    L = len(cells) + off + 3000
    tape = [0] * L
    for i, c in enumerate(cells): tape[off + i] = c
    pos += off
    hi = max([i for i in range(L) if tape[i]] + [pos])
    ev = []; setseen = False; proper_start = False
    for t in range(N):
        if t % 4 == 0 and audit.member(PATS, q, tape, pos): return 'enter', t, ev
        if pos <= 2 or pos >= L - 3: return 'edge', t, ev
        a = T[q, tape[pos]]
        if a is None: return 'halt', t, ev
        if q == 2 and tape[pos] == 0: setseen = True          # C0: a macro step completes
        if q == 0 and tape[pos] == 1: proper_start = setseen   # A1: a B-start
        if q == 3 and tape[pos] == 0 and pos > hi and tape[pos - 1] == 0 and tape[pos - 2] == 0 \
                and not audit.member(PATS, q, tape, pos):
            ev.append((t, proper_start))
        w, d, q2 = a; tape[pos] = w; pos += d; q = q2
        if w == 1 and pos - d > hi: hi = pos - d
    return 'fuel', N, ev

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); n = int(sys.argv[2]); smax = int(sys.argv[3])
    cnt = {}
    for k in range(n):
        span = rng.randint(3, smax); cells = [rng.randint(0, 1) for _ in range(span)]
        q = rng.randint(0, 3); p = rng.randrange(span)
        res, t, ev = runone(q, cells, p)
        np_ = sum(1 for e in ev if e[1])
        cnt[(res, len(ev), np_)] = cnt.get((res, len(ev), np_), 0) + 1
        if np_ >= 2: print(res, tstr(cells, p, q, 0, span - 1), ev)
    print(sorted(cnt.items()))
