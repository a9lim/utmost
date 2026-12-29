"""(4, 4) tables with R110F's pass on symbols 1 (a 0 cell) and 2 (a 1 cell),
walker D, and the fourth symbol M a *persistent* 1 cell: the pass reads M
mid-row and carries on (outside detsearch's architecture, which allows a
pass state on a CA symbol only at the left end).  The tape is then Rule 110
with one bit (a mark) on some 1 cells, and the family is small enough to
run whole at the CA level:

  A2 B1 B2 C1   value-1 pass writes: 2 or M (a mark made mid-row)
  AM BM         value-1 pass on a mark: write 2 or M, or halt
  CM            value-0 write (the mark dies), or halt
  B_ C_         the new wall: 2 or M
  DM            the walk home: keep the mark, erase it, or halt

16 entries: pass 6, AM BM CM, B_ C_, D_ D1 D2 DM; A_ is free.
Bit p of a row int is the cell p places left of the wall (bit 0).  The pass
reads bit p in class q = (bits p+2, p+1) and writes bit p+1 of the next row,
so the new mark at p+1 is W(q, x_p, m_p); the turn marks bit 0.
"""
import sys, itertools
sys.path[:0] = ['../wall', '../engine']
from lib import compose, SPEC
from d63fast import step

def run(cfg, x, R):
    """-> ('halt', round) or ('done', R)."""
    a2, b1, b2, c1, am, bm, cm, mb, mc, dm = cfg
    m = 0
    for r in range(R):
        A = ~(x >> 1); B = (x >> 1) & ~(x >> 2); C = (x >> 1) & (x >> 2)
        one = x & ~m; zero = ~x
        # halts during the pass (left to right; any is enough for 'halts this round')
        h = 0
        if am == 'H': h |= A & m
        if bm == 'H': h |= B & m
        if cm == 'H': h |= C & m
        if h & x: return ('halt', r)
        nm = 0
        if a2: nm |= A & one
        if am == 'M': nm |= A & m
        if b1: nm |= B & zero
        if b2: nm |= B & one
        if bm == 'M': nm |= B & m
        if c1: nm |= C & zero
        nm &= (x << 1) | x | (x >> 1) | 1  # stay near the row (zero is infinite)
        nm = (nm << 1) & ~1
        nx = step(x)
        nm &= nx
        e_b = not (x >> 1) & 1
        if (mb if e_b else mc): nm |= 1
        if dm == 'H' and nm & ~1: return ('halt', r)
        if dm == 'E': nm &= 1
        x, m = nx, nm
    return ('done', R)

def configs():
    for a2, b1, b2, c1 in itertools.product((0, 1), repeat=4):
        for am in 'SMH':
            for bm in 'SMH':
                for cm in 'SH':
                    for mb, mc in itertools.product((0, 1), repeat=2):
                        for dm in 'KEH':
                            yield (a2, b1, b2, c1, am, bm, cm, mb, mc, dm)

def battery(seed=1):
    sys.path.insert(0, '../engine')
    from detsearch import make_quiet
    quiet = make_quiet(40, 120, seed)
    hits = []
    for nm in ('D1', 'D2', 'A'):
        for j in range(SPEC[nm][0]):
            for gap in (0, 3, 6, 9, 12):
                row = compose([('ether', 0, 84), ('g', nm, j, 0), ('wall', 3, 30 + gap)]).lstrip('0')
                hits.append((nm, j, gap, int(row, 2)))
    return [int(w, 2) for w in quiet], hits

if __name__ == '__main__':
    from d63fast import E_at
    quiet, hits = battery()
    print('quiet', len(quiet), 'hits', len(hits), flush=True)
    surv = []
    for cfg in configs():
        ok = True
        for x in quiet:
            if run(cfg, x, 150)[0] == 'halt': ok = False; break
        if not ok: continue
        res = {'D': 0, 'Dn': 0, 'A': 0}
        for nm, j, gap, x in hits:
            out, r = run(cfg, x, 400)
            if nm == 'A':
                if out == 'halt': res['A'] += 1
            else:
                res['D' if out == 'halt' else 'Dn'] += 1
        if res['A'] == 0 and res['D'] > 0:
            surv.append((cfg, res))
            print('SURVIVOR', cfg, res, flush=True)
    print('survivors', len(surv))
