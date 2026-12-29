"""decor.py's family plus routing at the wall: a mark entry (AM, BM, CM) may
send the pass to any end state (A, B, C) when the mark is the wall, which
picks the turn (A_, B_, C_; A_ is otherwise never read), each writing the
new wall as 2 or M.  A routed entry read mid-row would break the
simulation, so a table that ever reads a mark mid-row in a routed class is
rejected.  The walk home keeps marks (DM = M L D) or halts on one; DM =
erase is detsearch's space (only the wall mark is ever read), left out.

Mark entry options: 'S' / 'M' (pass on, writing 2 / M), 'H' (halt),
('R', e, w) (route to end state e, writing w in {0: 2, 1: M}); CM writes a
0 cell, so its options are 'S', 'H', ('R', e, 0).
"""
import sys, itertools
sys.path[:0] = ['../wall', '../engine']
from lib import compose, SPEC
from d63fast import step
NXT = {'A': 'B', 'B': 'C', 'C': 'C'}

def run(cfg, x, R):
    """-> 'halt', 'done' or 'bad' (a routed entry read mid-row)."""
    a2, b1, b2, c1, am, bm, cm, tA, tB, tC, dm = cfg
    ME = {'A': am, 'B': bm, 'C': cm}
    T = {'A': tA, 'B': tB, 'C': tC}
    m = 0
    for r in range(R):
        A = ~(x >> 1); B = (x >> 1) & ~(x >> 2); C = (x >> 1) & (x >> 2)
        mi = m & ~1
        h = 0; nm = 0
        for q, Q in (('A', A), ('B', B), ('C', C)):
            e = ME[q]
            if Q & mi:
                if e == 'H': h = 1
                elif isinstance(e, tuple): return 'bad'
                elif e == 'M': nm |= Q & mi
        if h: return 'halt'
        one = x & ~m & ~1; zero = ~x
        if a2: nm |= A & one
        if b1: nm |= B & zero
        if b2: nm |= B & one
        if c1: nm |= C & zero
        nm &= x | (x >> 1) | (x << 1)
        nm = nm << 1
        # the wall (bit 0): its class
        q0 = 'A' if not (x >> 1) & 1 else ('B' if not (x >> 2) & 1 else 'C')
        nx = step(x)
        if m & 1:
            e = ME[q0]
            if e == 'H': return 'halt'
            if isinstance(e, tuple):
                end = e[1]
                if e[2]: nm |= 2
            else:
                end = NXT[q0]
                if e == 'M': nm |= 2
        else:
            end = NXT[q0]
            if (q0 == 'A' and a2) or (q0 == 'B' and b2): nm |= 2
        nm &= nx & ~1
        if T[end]: nm |= 1
        if dm == 'H' and nm & ~1: return 'halt'
        x, m = nx, nm
    return 'done'

def mark_opts(val1):
    out = ['S', 'H'] + (['M'] if val1 else [])
    for e in 'ABC':
        for w in ((0, 1) if val1 else (0,)):
            out.append(('R', e, w))
    return out

def configs():
    for a2, b1, b2, c1 in itertools.product((0, 1), repeat=4):
        for am in mark_opts(1):
            for bm in mark_opts(1):
                for cm in mark_opts(0):
                    for tA, tB, tC in itertools.product((0, 1), repeat=3):
                        for dm in 'KH':
                            yield (a2, b1, b2, c1, am, bm, cm, tA, tB, tC, dm)

def job(args):
    k, nk = args
    from decor import battery
    quiet, hits = battery()
    out = []; nq = 0
    for i, cfg in enumerate(configs()):
        if i % nk != k: continue
        bad = False
        for x in quiet:
            if run(cfg, x, 150) != 'done': bad = True; break
        if bad: continue
        nq += 1
        d = a = 0
        for nm, j, gap, x in hits:
            o = run(cfg, x, 400)
            if o == 'bad': d = -1; break
            if o == 'halt':
                if nm == 'A': a += 1
                else: d += 1
        if d > 0 and a == 0: out.append((cfg, d))
    return nq, out

if __name__ == '__main__':
    from multiprocessing import Pool
    nk = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    with Pool(nk) as p:
        res = p.map(job, [(k, nk) for k in range(nk)])
    print('configs', sum(1 for _ in configs()), 'quiet survivors', sum(r[0] for r in res))
    for r in res:
        for cfg, d in r[1]: print('SURVIVOR', cfg, 'D halts', d)
    print('survivors', sum(len(r[1]) for r in res))
