"""At K-crossings (climber continuation reaching the top outside A): the tape from the floor
(topmost 11 below s, or the lowest 1) up to the top, with s marked.  Also the run's result."""
import sys, random
from fresh import T, PATS, audit, tstr

def runone(q, cells, pos, N=400000, off=60):
    L = len(cells) + off + 3000
    tape = [0] * L
    for i, c in enumerate(cells): tape[off + i] = c
    pos += off
    hi = max([i for i in range(L) if tape[i]] + [pos])
    ev = []; sw = None; nsets = 0
    for t in range(N):
        if t % 4 == 0 and audit.member(PATS, q, tape, pos): return 'enter', ev
        if pos <= 2 or pos >= L - 3: return 'edge', ev
        a = T[q, tape[pos]]
        if a is None: return 'halt', ev
        if q == 2 and tape[pos] == 0: nsets += 1
        if q == 0 and tape[pos] == 1:
            sw = pos; snap = tape[:]; snaphi = hi
        if q == 3 and tape[pos] == 0 and pos > hi and tape[pos - 1] == 0 and tape[pos - 2] == 0 \
                and not audit.member(PATS, q, tape, pos):
            s = sw
            if s is None: continue
            if snap[s - 1] == 0 and snap[s + 1] == 0 and snap[s + 2] == 1:
                fl = None
                for k in range(s - 1, 0, -1):
                    if snap[k] == 1 and snap[k - 1] == 1: fl = k; break
                lo = fl if fl is not None else min(i for i in range(L) if snap[i])
                st = ''.join(('|' if i == s else '') + str(snap[i]) for i in range(lo - (1 if fl else 0), snaphi + 1))
                ev.append((t, nsets, fl is not None, st))
        w, d, q2 = a; tape[pos] = w; pos += d; q = q2
        if w == 1 and pos - d > hi: hi = pos - d
    return 'fuel', ev

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); n = int(sys.argv[2]); smax = int(sys.argv[3])
    pats = {}
    for k in range(n):
        span = rng.randint(3, smax); cells = [rng.randint(0, 1) for _ in range(span)]
        q = rng.randint(0, 3); p = rng.randrange(span)
        res, ev = runone(q, cells, p)
        for e in ev:
            if e[1] >= 3: print(res, e)
