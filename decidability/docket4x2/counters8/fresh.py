"""Crossings from fresh configurations: floor 11, units (z_j,0,0), top unit (0,1,0), A at the
top unit's separator.  Count C-crossings outside the closed set (evctr2 patterns)."""
import sys, random, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'counters3'))
import audit
SPEC = '0LA1LB_0RC1RB_1LA0RD_0RB---'
T = audit.parse(SPEC)
PATS = audit.load(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'triage', 'sets', SPEC + '.evctr2'))

def tstr(tape, pos, q, lo, hi):
    return 'ABCD'[q] + ':' + ''.join(('[' + str(tape[i]) + ']') if i == pos else str(tape[i]) for i in range(lo, hi + 1))

def runone(q, cells, pos, N=2000000, off=50, L=None):
    L = L or len(cells) + off + 4000
    tape = [0] * L
    for i, c in enumerate(cells): tape[off + i] = c
    pos += off
    hi = max([i for i in range(L) if tape[i]] + [pos])
    ev = []
    for t in range(N):
        if t % 4 == 0 and audit.member(PATS, q, tape, pos): return 'enter', t, ev
        if pos <= 2 or pos >= L - 3: return 'edge', t, ev
        a = T[q, tape[pos]]
        if a is None: return 'halt', t, ev
        # exempt event: B or D on blank beyond the top with 0 0 behind (C-crossing)
        if q in (1, 3) and tape[pos] == 0 and pos > hi and tape[pos - 1] == 0 and tape[pos - 2] == 0 \
                and not audit.member(PATS, q, tape, pos):
            if q == 3: ev.append(t)
        w, d, q2 = a; tape[pos] = w; pos += d; q = q2
        if w == 1 and pos - d > hi: hi = pos - d
    return 'fuel', N, ev

def fresh(zones, K):
    # floor 11 then units: zone (1 cell) if j in zones, then 0 0 0; top unit 0 1 0
    cells = [1, 1]
    for j in range(1, K + 1):
        if j in zones: cells.append(1)
        cells += [0, 0, 0]
    sep = len(cells)
    cells += [0, 1, 0]
    return cells, sep

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); n = int(sys.argv[2]); Kmax = int(sys.argv[3])
    cnt = {}
    for k in range(n):
        K = rng.randint(1, Kmax)
        zones = {j for j in range(2, K + 1) if rng.random() < float(sys.argv[4])}
        cells, sep = fresh(zones, K)
        res, t, ev = runone(0, cells, sep)
        key = (res, len(ev))
        cnt[key] = cnt.get(key, 0) + 1
        if len(ev) >= 2 or res in ('fuel', 'edge'):
            print(res, t, len(ev), ''.join(map(str, cells)), 'zones', sorted(zones), 'ev', ev[:5])
    print(sorted(cnt.items()))
