"""ExtentEsc (keys whose visits never come back exempt) with the tail DFA and a wide cycler window, on
the sides of sides37.tsv: K 3, 5, 7, sim K, weights none/zeros/ones, with and without vw"""
import sys, os, time, signal
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import extcert as E, esccert as ES
from multiprocessing import Pool
E.STEPS = 20000
DFA = {}
for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'dfas.tsv')):
    f = l.rstrip('\n').split('\t'); DFA[(f[0], f[1])] = eval(f[4])
def _al(*a): raise TimeoutError
def one(row):
    spec, side = row
    signal.signal(signal.SIGALRM, _al)
    dfa, R = DFA[(spec, side)]; R = frozenset(R)
    seen = []; t0 = time.time()
    for win in (20, 8):
        E.WIN = win
        for K in (3, 5, 7):
            for wt, vw in ((None, False), ('zeros', True), ('ones', True), ('zeros', False), ('ones', False)):
                if time.time() - t0 > 400: return 'FAIL\t%s\t%s\tbudget %s' % (spec, side, ' | '.join(seen[-4:]))
                signal.alarm(40)
                try: r, M = ES.run(spec, side, K, dfa, R, wt, vw, K)
                except TimeoutError: r = 'timeout'
                except Exception as e: r = 'err ' + type(e).__name__
                finally: signal.alarm(0)
                if r == 'pass':
                    return 'PASS\t%s\t%s\t%d\t%s\t%s\t%s\t%s\t%d\twin%d\tempty%d\tcost%d' % (spec, side, K, repr(dfa).replace(' ', ''), repr(sorted(R)).replace(' ', ''), wt or '-', 'vw' if vw else '-', K, win, len(M.empty), M.cost)
                seen.append('w%d/K%d/%s%s:%s' % (win, K, wt or '-', '/vw' if vw else '', r[9:40]))
    return 'FAIL\t%s\t%s\t%s' % (spec, side, ' | '.join(seen[-4:]))
if __name__ == '__main__':
    rows = [tuple(l.split()[:2]) for l in open(sys.argv[1]) if l.strip() and tuple(l.split()[:2]) in DFA]
    with Pool(int(sys.argv[2])) as p:
        for r in p.imap_unordered(one, rows): print(r, flush=True)
