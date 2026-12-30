"""Crossing types, finer: I = the crossing comes before any C0 (initial parse) or from the first
B-start after the initial configuration's first walk; F = wall start; K = climber continuation
(phase-1 start s with s+2 a 1); O = other non-wall start."""
import sys, random
from fresh import T, PATS, audit, tstr

def runone(q, cells, pos, N=400000, off=60):
    L = len(cells) + off + 3000
    tape = [0] * L
    for i, c in enumerate(cells): tape[off + i] = c
    pos += off
    hi = max([i for i in range(L) if tape[i]] + [pos])
    ev = ''; sw = None; nsets = 0; sw_sets = None; sw_kind = None
    for t in range(N):
        if t % 4 == 0 and audit.member(PATS, q, tape, pos): return 'enter', ev
        if pos <= 2 or pos >= L - 3: return 'edge', ev
        a = T[q, tape[pos]]
        if a is None: return 'halt', ev
        if q == 2 and tape[pos] == 0: nsets += 1
        if q == 0 and tape[pos] == 1:
            sw = pos - 1; sw_sets = nsets
            if tape[sw] == 1: sw_kind = 'F'
            elif tape[pos + 1] == 0 and tape[pos + 2] == 1: sw_kind = 'K'
            else: sw_kind = 'O'
        if q == 3 and tape[pos] == 0 and pos > hi and tape[pos - 1] == 0 and tape[pos - 2] == 0 \
                and not audit.member(PATS, q, tape, pos):
            ev += 'I' if (sw is None or sw_sets == 0) else sw_kind
        w, d, q2 = a; tape[pos] = w; pos += d; q = q2
        if w == 1 and pos - d > hi: hi = pos - d
    return 'fuel', ev

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); n = int(sys.argv[2]); smax = int(sys.argv[3])
    cnt = {}; ex = {}
    for k in range(n):
        span = rng.randint(3, smax); cells = [rng.randint(0, 1) for _ in range(span)]
        q = rng.randint(0, 3); p = rng.randrange(span)
        res, ev = runone(q, cells, p)
        cnt[(res, ev)] = cnt.get((res, ev), 0) + 1
        ex.setdefault(ev, tstr(cells, p, q, 0, span - 1))
    for k, v in sorted(cnt.items(), key=lambda kv: -kv[1]): print(v, k, ex[k[1]])
