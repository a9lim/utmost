"""both sides of every machine of a holes file: the tail DFA (tailcert.tail_dfa, else blank-or-not)
times each named candidate, extcert and repcert at K = 3, LIMIT seconds a run"""
import sys, os, time, signal
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import extcert as E
import repcert as RC
import tailcert as TC
from walkabs import mirror
from prod import product
import sweep as SW
def _al(*a): raise TimeoutError
signal.signal(signal.SIGALRM, _al)
LIMIT = 5
specs = [l.split('\t')[0].strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
names = sys.argv[2].split(',')
for spec in specs:
    for side in ('L', 'R'):
        got = TC.tail_dfa(spec, side)
        D, R = (got[0], got[1]) if got is not None else (((0, 1), (1, 1)), [0, 1])
        sp = mirror(spec) if side == 'R' else spec
        for name in names:
            X, Rx, _ = product(D, sorted(R) if R is not None else list(range(len(D))), SW.cands[name])
            for cls_ in (E.Machine, RC.RM):
                t0 = time.time(); signal.alarm(LIMIT)
                try:
                    M = cls_(sp, 3, dfa=X, R=Rx, strata=True, sim=3, cap=4); r = M.analyze()
                except E.Fail as e: r = str(e)
                except TimeoutError: r = 'timeout'
                except Exception as e: r = 'err ' + type(e).__name__
                finally: signal.alarm(0)
                print('\t'.join([spec, side, name, cls_.__name__, r, '%.1f' % (time.time() - t0)]), flush=True)
