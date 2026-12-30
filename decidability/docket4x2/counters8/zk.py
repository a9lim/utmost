"""Z_k = number of 1s strictly between the floor (topmost 11 below the crossing parse start, or
the lowest 1) and the new top, right after each C-crossing.  Also whether the crossing is in A."""
import sys, random
from fresh import T, PATS, audit, tstr

def runone(q, cells, pos, N=400000, off=60, maxcross=12):
    L = len(cells) + off + 3000
    tape = [0] * L
    for i, c in enumerate(cells): tape[off + i] = c
    pos += off
    hi = max([i for i in range(L) if tape[i]] + [pos])
    ev = []; sw = None; pending = None
    for t in range(N):
        if pos <= 2 or pos >= L - 3: return 'edge', t, ev
        a = T[q, tape[pos]]
        if a is None: return 'halt', t, ev
        if q == 0 and tape[pos] == 1: sw = pos - 1
        if q == 3 and tape[pos] == 0 and pos > hi and tape[pos - 1] == 0 and tape[pos - 2] == 0:
            pending = (t, audit.member(PATS, q, tape, pos), sw)
        w, d, q2 = a; tape[pos] = w; pos += d; q = q2
        if w == 1 and pos - d > hi:
            hi = pos - d
            if pending is not None:
                t0, inA, s = pending; pending = None
                # floor: topmost 11 at or below s
                fl = None
                if s is not None:
                    for k in range(s + 1, 0, -1):
                        if tape[k] == 1 and tape[k - 1] == 1: fl = k; break
                lo = fl if fl is not None else min(i for i in range(L) if tape[i])
                Z = sum(tape[lo + 1:hi])
                ev.append((t0, inA, Z))
                if len(ev) >= maxcross: return 'many', t, ev
    return 'fuel', N, ev

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); n = int(sys.argv[2]); smax = int(sys.argv[3])
    viol = 0; tot = 0
    for k in range(n):
        span = rng.randint(3, smax); cells = [rng.randint(0, 1) for _ in range(span)]
        q = rng.randint(0, 3); p = rng.randrange(span)
        res, t, ev = runone(q, cells, p)
        out = [e for e in ev]
        for a, b in zip(out, out[1:]):
            tot += 1
            if not (b[2] <= a[2] and (a[1] or b[2] < a[2])):
                viol += 1
                if viol < 15: print(res, tstr(cells, p, q, 0, span - 1), ev)
                break
    print('pairs', tot, 'violations', viol)
