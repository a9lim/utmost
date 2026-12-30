"""At each C-crossing outside the closed set: the tape from its lowest 1, with the crossing
parse's start marked '|' and the topmost wall below it marked 'W'.  Random starts."""
import sys, random
from fresh import T, PATS, audit, tstr

def floor_of(tape, pos):
    for i in range(pos - 1, 0, -1):
        if tape[i] == 1 and tape[i - 1] == 1: return i - 1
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
            lo = min([i for i in range(L) if tape[i] or i == sw] + [pos])
            fl = floor_of(tape, sw + 1) if sw is not None else None
            fs = sw is not None and tape[sw] == 1 and tape[sw + 1] == 1
            s = ''
            for i in range(lo, pos + 1):
                if i == sw: s += '|'
                if fl is not None and i == fl: s += 'W'
                s += str(tape[i])
            ev.append((t, s, fs))
        w, d, q2 = a; tape[pos] = w; pos += d; q = q2
        if w == 1 and pos - d > hi: hi = pos - d
    return 'fuel', N, ev

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); n = int(sys.argv[2]); smax = int(sys.argv[3])
    show = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    cnt = {}; kinds = {}
    for k in range(n):
        span = rng.randint(3, smax); cells = [rng.randint(0, 1) for _ in range(span)]
        q = rng.randint(0, 3); p = rng.randrange(span)
        res, t, ev = runone(q, cells, p)
        cnt[(res, len(ev))] = cnt.get((res, len(ev)), 0) + 1
        for idx, e in enumerate(ev):
            kinds[(idx, e[2])] = kinds.get((idx, e[2]), 0) + 1
        if len(ev) >= show:
            print(res, t, tstr(cells, p, q, 0, span - 1))
            for e in ev: print('   t=%-6d floorstart=%s %s' % (e[0], e[2], e[1]))
    print(sorted(cnt.items()))
    print('crossing index, floor-started:', sorted(kinds.items()))
