"""Halting detectors on Rule 110 sweeps: exhaustive lazy search.

A machine (m states, n symbols) contains R110F's pass: in states A, B, C
(0, 1, 2) on the CA symbols 1, 2 (CA 0, 1) the move is R and the next state
is R110F's; the written symbol is any symbol carrying the right new CA
value (val[]).  Every other entry is free: the turn (A/B/C on blank), the
states >= 3, and A/B/C on extra symbols.  Free entries are branched lazily
(tree-normal order for new states) while the machine runs a battery of
*quiet* rows: rows whose wall is the ether wall W (last 16 columns
7-periodic from t = 3) for the whole test, with ether, gliders and junk to
the left.  On quiet rows the machine must simulate Rule 110 exactly
(checked whenever it re-enters A moving right at the left end: the tape,
decoded through val[], equals the next row or the current one) and never
halt.  Each machine that survives is then run on *hit* rows (an A, D1 or
D2, or an A group, reaching the wall).  If a hit run reaches an entry the
quiet battery never used, that entry is a detector: set it to halt and the
machine halts on that hit and on no quiet row.

Usage: detsearch.py m n vals [nquiet]   (vals e.g. 001 or 0010 or 00101)
"""
import sys, os, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'wall'))
from lib import compose

def step(x): return (x ^ (x << 1)) | (x & ~(x >> 1))

def rows_of(row, R):
    x = int(row, 2); out = []
    for _ in range(R + 1):
        out.append(bin(x)[2:]); x = step(x)
    return out

def wall_states(row, R, k=16):
    x = int(row, 2); out = []
    for _ in range(R + 1):
        out.append(x & ((1 << k) - 1)); x = step(x)
    return out

def quiet_ok(row, R):
    ws = wall_states(row, R)
    return all(ws[t] == ws[t - 7] for t in range(10, R + 1))

def deviation(row, R):
    ws = wall_states(row, R)
    for t in range(10, R + 1):
        if ws[t] != ws[t - 7]:
            return t
    return None

ETH_PH_ONE = [3, 6, 7, 9, 10, 11, 12, 13]
MOVERS_LEFT = ['B', 'Bbar', 'C1', 'C2', 'C3', 'E1', 'E2', 'E3', 'Ebar', 'F', 'G1']
MOVERS_RIGHT = ['A', 'D1', 'D2']
from lib import SPEC

def make_quiet(nq, R, seed=1):
    rng = random.Random(seed)
    out = []
    # plain ether walls at every cut phase, several lengths
    for q in ETH_PH_ONE:
        for N in (98, 140):
            row = compose([('ether', rng.randrange(14), N), ('wall', q, 0)]).lstrip('0')
            if quiet_ok(row, R): out.append(row)
    tries = 0
    while len(out) < nq and tries < 20000:
        tries += 1
        items = [('ether', rng.randrange(14), rng.choice((28, 56)))]
        for _ in range(rng.randrange(1, 5)):
            nm = rng.choice(MOVERS_LEFT + MOVERS_RIGHT)
            items.append(('g', nm, rng.randrange(SPEC[nm][0]), rng.randrange(0, 20)))
        items.append(('wall', rng.choice(ETH_PH_ONE), rng.randrange(20, 60)))
        try:
            row = compose(items)
        except Exception:
            continue
        if rng.random() < 0.5:
            row = ''.join(rng.choice('01') for _ in range(rng.randrange(4, 20))) + row
        row = row.lstrip('0')
        if quiet_ok(row, R):
            out.append(row)
    return out

def make_hits(R0=20):
    out = []
    for nm in MOVERS_RIGHT:
        for j in range(SPEC[nm][0]):
            for gap in range(0, 14, 1):
                row = compose([('ether', 0, 84), ('g', nm, j, 0), ('wall', 3, 30 + gap)]).lstrip('0')
                t = deviation(row, 200)
                if t is not None and t > R0:
                    out.append((nm, j, gap, row, t))
    for k in (2, 3, 4):
        for j in range(3):
            for g in (0, 1, 2, 3):
                items = [('ether', 0, 84)] + [('g', 'A', j, g)] * k + [('wall', 3, 40)]
                row = compose(items).lstrip('0')
                t = deviation(row, 200)
                if t is not None and t > R0:
                    out.append(('A%d' % k, j, g, row, t))
    return out

class Search:
    def __init__(self, m, n, val, quiet, R):
        self.m, self.n, self.val = m, n, val
        self.quiet = [(w, R, rows_of(w, R)) for w in quiet]
        self.R = R
        nv = {0: [s for s in range(1, n) if val[s] == 0], 1: [s for s in range(1, n) if val[s] == 1]}
        self.nv = nv
        # R110F pass: (state, ca value) -> (new value, next state)
        self.passdef = {(0, 0): (0, 0), (0, 1): (1, 1), (1, 0): (1, 0), (1, 1): (1, 2),
                        (2, 0): (1, 0), (2, 1): (0, 2)}
        self.leaves = []
        self.nodes = 0

    def is_pass(self, q, s):
        return q < 3 and s in (1, 2)

    def options(self, e, maxq):
        q, s = divmod(e, self.n)
        if self.is_pass(q, s):
            newv, q2 = self.passdef[(q, self.val[s])]
            return [((w, 1, q2), maxq) for w in self.nv[newv]]
        opts = []
        for q2 in range(min(self.m, maxq + 2)):
            for w in range(self.n):
                for d in (-1, 1):
                    opts.append(((w, d, q2), max(maxq, q2)))
        return opts

    def run(self, table, word, R, rows, cfg, allow_halt):
        """Run until a round count R, an undefined entry, a halt or a fault.
        Faults (pruned): a free entry that lands a pass state on a CA cell
        anywhere but A at the left end; a free entry moving left, or in a
        state >= 3, that changes the CA value of a non-blank cell; the head
        six blanks away from the word; more than 3w + 60 steps in a round;
        a tape at the left end that is not the next or current row."""
        n, val = self.n, self.val
        if cfg is None:
            tape = [0] * 8 + [1 if c == '0' else 2 for c in word] + [0] * 8
            h, q, r, steps = 8, 0, 0, 0
        else:
            tape, h, q, r, steps = cfg
            tape = tape[:]
        limit = 3 * (len(word) + R) + 60
        while True:
            s = tape[h]
            e = q * n + s
            a = table[e]
            if a is None:
                return 'undef', e, (tape, h, q, r, steps)
            if a == 'H':
                return 'halt', r, None
            w, d, q2 = a
            ispass = q < 3 and (s == 1 or s == 2)
            if not ispass:
                if s and (d < 0 or q >= 3) and val[w] != val[s]:
                    return 'fail', r, None
                if s == 0 and h >= 6 and h + 6 < len(tape) and not any(tape[h - 6:h]) and not any(tape[h + 1:h + 7]):
                    return 'fail', r, None
            tape[h] = w
            h += d
            if h < 6:
                tape[:0] = [0] * 64; h += 64
            elif h + 7 >= len(tape):
                tape.extend([0] * 64)
            steps += 1
            if not ispass and q2 < 3:
                s2 = tape[h]
                if s2 == 1 or s2 == 2:
                    if q2 != 0 or any(tape[h - 1::-1][:1]) :
                        return 'fail', r, None
                    lm = 0
                    while tape[lm] == 0: lm += 1
                    if h != lm:
                        return 'fail', r, None
                    dec = ''.join('1' if val[c] else '0' for c in tape).strip('0')
                    if r + 1 < len(rows) and dec == rows[r + 1]:
                        r += 1; steps = 0
                        if r == R:
                            return 'done', r, None
                    elif dec != rows[r]:
                        return 'fail', r, None
            q = q2
            if steps > limit:
                return 'fail', r, None

    def dfs(self, table, maxq, ti, cfg):
        self.nodes += 1
        while ti < len(self.quiet):
            w, R, rows = self.quiet[ti]
            res, x, c2 = self.run(table, w, R, rows, cfg, False)
            if res == 'done':
                ti += 1; cfg = None; continue
            if res in ('fail', 'halt'):
                return
            for a, mq in self.options(x, maxq):
                t2 = table[:]; t2[x] = a
                self.dfs(t2, mq, ti, c2)
            return
        self.leaves.append((table, maxq))

def fmt(table, m, n):
    L = 'ABCDEFGH'
    out = []
    for q in range(m):
        part = ''
        for s in range(n):
            a = table[q * n + s]
            if a is None: part += '...'
            elif a == 'H': part += '---'
            else: part += '%d%s%s' % (a[0], 'R' if a[1] == 1 else 'L', L[a[2]])
        out.append(part)
    return '_'.join(out)

def battery(nq, seed=1):
    small = [w for w in make_quiet(12, 30, seed) if len(w) < 160][:4]
    big = make_quiet(nq, 60, seed + 1)
    return [(w, 30) for w in small] + [(w, 60) for w in big]

def hits_small():
    out = []
    for nm in MOVERS_RIGHT:
        for j in range(SPEC[nm][0]):
            for gap in (0, 3, 6, 9, 12):
                row = compose([('ether', 0, 70), ('g', nm, j, 0), ('wall', 3, 10 + gap)]).lstrip('0')
                t = deviation6(row, 400)
                if t is not None and t > 25:
                    out.append((nm, j, gap, row, t))
    for k in (2, 3, 4):
        for j in range(3):
            for g in (0, 2):
                items = [('ether', 0, 70)] + [('g', 'A', j, g)] * k + [('wall', 3, 20)]
                row = compose(items).lstrip('0')
                t = deviation6(row, 400)
                if t is not None and t > 25:
                    out.append(('A%d' % k, j, g, row, t))
    return out

def deviation6(row, R):
    """First time the wall's 6-suffix breaks W's period 7."""
    ws = wall_states(row, R, k=6)
    for t in range(10, R + 1):
        if ws[t] != ws[t - 7]:
            return t
    return None

if __name__ == '__main__':
    import time
    m, n = int(sys.argv[1]), int(sys.argv[2])
    val = [int(c) for c in sys.argv[3]]
    nq = int(sys.argv[4]) if len(sys.argv) > 4 else 24
    t0 = time.time()
    bat = battery(nq)
    print('quiet rows', len(bat), 'max width', max(len(w) for w, _ in bat), flush=True)
    S = Search(m, n, val, [], 60)
    S.quiet = [(w, R, rows_of(w, R)) for w, R in bat]
    S.dfs([None] * (m * n), 2, 0, None)
    print('nodes', S.nodes, 'leaves', len(S.leaves), 'time', round(time.time() - t0), flush=True)
    for t, mq in S.leaves:
        print('  leaf', fmt(t, m, n))
    hits = hits_small()
    print('hit rows', len(hits), sorted(set(h[0] for h in hits)), flush=True)
    ncand = 0
    for table, maxq in S.leaves:
        found = {}
        fails = 0
        for nm, j, gap, row, tdev in hits:
            R2 = tdev + 40
            res, x, _ = S.run(table, row, R2, rows_of(row, R2), None, True)
            if res == 'undef':
                found.setdefault(x, []).append((nm, j, gap, tdev))
            elif res == 'fail':
                fails += 1
        if fails:
            print('  leaf fails on %d hit rows:' % fails, fmt(table, m, n))
        if found:
            ncand += 1
            print('CANDIDATE', fmt(table, m, n))
            for x, lst in found.items():
                q, s = divmod(x, n)
                kinds = sorted(set(k[0] for k in lst))
                print('   entry', 'ABCDEFGH'[q], s, 'reached on', len(lst), 'hits:', kinds, lst[:3])
    print('leaves', len(S.leaves), 'candidates', ncand, 'time', round(time.time() - t0), flush=True)
