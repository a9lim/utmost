#!/usr/bin/env python3
"""visits.py RESULT CLOSEDDIR OUT [L...]: the visit counts of each machine's narrowest exemption.

For each OK line of narrow.py's result.tsv, every configuration of the exemption whose free side
has L cells (default 8, 10, 12) is run (fmap.run, 5,000 steps, at most 60 visits) with the
closed set CLOSEDDIR/<machine>.txt where there is one. OUT gets one line a machine: the
patterns, then per L the most visits before a halt, the most before entering the closed set,
and the counts halt / closed / still running (`fmap.py` for the chains themselves).
"""
import os
import sys
from concurrent.futures import ProcessPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fmap  # noqa: E402

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))


def closed_for(m, cdir):
    for p in (os.path.join(cdir, m + '.txt'),
              os.path.join(ROOT, 'decidability', 'docket4x2', 'noclosed', m + '.txt')):
        if os.path.exists(p):
            return [fmap.Pat(l.strip()) for l in open(p) if l.strip() and not l.startswith('#')]
    return []


def one(args):
    m, pats_s, cdir, Ls = args
    tm = fmap.parse(m)
    pats = [fmap.Pat(p) for p in pats_s]
    closed = closed_for(m, cdir)
    out = []
    for L in Ls:
        mh = mc = 0
        nh = nc = nr = 0
        mr = 0
        for p in pats:
            for q, tape, pos, w in fmap.starts(p, L):
                res, vis, t, last = fmap.run(tm, pats, q, dict(tape), pos, 5000, 60, closed)
                v = len(vis)
                if res == 'halt':
                    nh += 1
                    mh = max(mh, v)
                elif res in ('closed', 'closed-late'):
                    nc += 1
                    mc = max(mc, v)
                else:
                    nr += 1
                    mr = max(mr, v)
        out.append('L%d h%d c%d r%d | %d/%d/%d' % (L, mh, mc, mr, nh, nc, nr))
    return m, ' '.join(pats_s), bool(closed), out


def main():
    res, cdir, outp = sys.argv[1], sys.argv[2], sys.argv[3]
    Ls = [int(x) for x in sys.argv[4:]] or [8, 10, 12]
    jobs = []
    for l in open(res):
        p = l.rstrip('\n').split('\t')
        if len(p) < 4 or p[2] != 'OK':
            continue
        jobs.append((p[0], p[3].split(' '), cdir, Ls))
    with ProcessPoolExecutor(int(os.environ.get('PROCS', '4'))) as ex, open(outp, 'w') as f:
        for m, ps, hasc, out in ex.map(one, jobs):
            f.write('%s\t%s\t%s\t%s\n' % (m, ps, 'closed' if hasc else 'noclosed', '\t'.join(out)))
            f.flush()


if __name__ == '__main__':
    main()
