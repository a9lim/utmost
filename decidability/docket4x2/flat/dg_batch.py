import sys, os
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from desc_gen import *
from concurrent.futures import ProcessPoolExecutor
WS = [(0,0,0,0), (1,1,1,1), (2,2,2,2), (0,3,0,3), (3,0,3,0), (1,3,1,3)]
def one(arg):
    m, side = arg
    path = 'evtc_all/%s.txt' % m
    if not os.path.exists(path): return '%s\t%s\tno evtc' % (m, side)
    out = []
    for w in WS:
        try:
            LA, RA, inN, inE = build(m, path, side, *w)
            if LA.k * RA.k * 8 > 3000000: out.append('%s:big' % ''.join(map(str, w))); continue
            r = check(m, LA, RA, inN, inE, verbose=False)[0]
            out.append('%s:%d/%d%s' % (''.join(map(str, w)), r['bad_components'], r['classes'], '' if r['Nopen'] == 0 else '!N%d' % r['Nopen']))
            if r['bad_components'] == 0 and r['Nopen'] == 0: break
        except Exception as e:
            out.append('%s:err %s' % (''.join(map(str, w)), str(e)[:30]))
    return '%s\t%s\t%s' % (m, side, ' '.join(out))
if __name__ == '__main__':
    jobs = []
    for f in [os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../data/') + '4x2-aside-exempt.tsv',
              os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../data/') + '4x2-nt-exempt.tsv']:
        for l in open(f):
            if l.startswith('#') or l.startswith('machine'): continue
            p = l.rstrip('\n').split('\t')
            m, er, el, eb = p[0], p[2], p[3], p[4]
            side = 'R' if er == 'rank' else 'L' if el == 'rank' else 'LR' if eb == 'rank' else None
            if side: jobs.append((m, side))
    print(len(jobs), 'machines', flush=True)
    with ProcessPoolExecutor(int(sys.argv[1])) as ex:
        for r in ex.map(one, jobs): print(r, flush=True)
