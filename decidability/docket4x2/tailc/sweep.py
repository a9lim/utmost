"""Exhaustive tails on every side of a list: adaptive L (the closure grown until it holds about
CAPW words or L = 56), Nerode rows by nfast, DFAs with the exact counts, then Extent at a few
configurations. One line a side."""
import sys, os, time, collections, signal, pickle
from multiprocessing import Pool
from cex import exact_c
from nfast import nerode_fast
from tryext import check_dfa, run
CAPW = int(os.environ.get('CAPW', '600000'))
CFG = [(5, 3, None, 'extent'), (5, 5, None, 'extent'), (7, 7, None, 'extent'), (3, 3, None, 'extent'),
       (5, 5, 'ones', 'extent'), (5, 5, 'zeros', 'extent')]
def one(row):
    spec, side = row[:2]
    t0 = time.time(); log = []
    L = 20
    while True:
        S = exact_c(spec, side, L)
        if len(S) > CAPW or L >= 56: break
        L2 = L + 4
        L = L2
    c = collections.Counter(len(t) for t in S)
    log.append('L=%d words=%d top=%s' % (L, len(S), ','.join(str(c[k]) for k in range(L - 4, L + 1))))
    seen = set(); ndfa = 0
    for d in range(1, L - 8):
        r = nerode_fast(S, L - 2, d)
        if r is None: continue
        dfa, R = r
        cc = check_dfa(dfa, R, S, L - 2)
        if any(a != b for k, a, b in cc) or (dfa, R) in seen: continue
        seen.add((dfa, R)); ndfa += 1
        log.append('d%d:%dcl' % (d, len(dfa)))
        for K, sim, wt, fam in CFG:
            res, t = run(spec, side, K, sim, dfa, R, wt, fam, lim=40)
            if res.startswith('pass'):
                pickle.dump((dfa, R, K, sim, wt, fam, d, L), open('pass_%s_%s.pkl' % (spec, side), 'wb'))
                return 'PASS\t%s\t%s\tL=%d d=%d classes=%d K=%d sim=%d %s %s %s\t%.0fs' % (spec, side, L, d, len(dfa), K, sim, wt, fam, res, time.time() - t0)
            log.append('%d/%d/%s:%s' % (K, sim, wt or '-', res[4:40]))
        if ndfa >= 2: break
    return 'FAIL\t%s\t%s\t%s\t%.0fs' % (spec, side, ' | '.join(log), time.time() - t0)
if __name__ == '__main__':
    rows = [l.split() for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
    with Pool(int(sys.argv[2])) as p:
        for line in p.imap_unordered(one, rows, chunksize=1):
            print(line, flush=True)
