"""the combos that closed the growth table (failure moved to the measure): Extent and ExtentRep, all weights"""
import sys, os, time, signal
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import extcert as E
import repcert as RC
from walkabs import mirror
from prod import product
import sweep as SW
def _al(*a): raise TimeoutError
signal.signal(signal.SIGALRM, _al)
rows = [l.rstrip('\n').split('\t') for l in open('sweep_ten.tsv') if 'without net descent' in l]
lim = int(sys.argv[1]) if len(sys.argv) > 1 else 30
for spec, side, name, n, K, *_ in rows:
    K = int(K)
    D, R = SW.DF.get((spec, side))
    X, Rx, _ = product(D, R, SW.cands[name])
    sp = mirror(spec) if side == 'R' else spec
    for cls_ in (E.Machine, RC.RM):
        for wt, vw in ((None, False), ('zeros', True), ('ones', True)):
            t0 = time.time(); signal.alarm(lim)
            try:
                M = cls_(sp, K, dfa=X, R=Rx, strata=True, sim=K, cap=4, wt=wt, vw=vw); r = M.analyze()
            except E.Fail as e: r = str(e)
            except TimeoutError: r = 'timeout'
            except Exception as e: r = 'err ' + repr(e)[:50]
            finally: signal.alarm(0)
            print(spec, side, name, K, cls_.__name__, wt, r, '%.1fs' % (time.time() - t0), flush=True)
