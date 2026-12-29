"""both sides of every machine of a holes file: top-run classes runs_dfa2(rf, rn, c), alone and
times the tail DFA, extcert at K = 2, 3 (sim 0 and K), LIMIT seconds a run; prints passes and a tally"""
import sys, os, time, signal, collections
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import extcert as E
import tailcert as TC
from walkabs import mirror
from prod import product
from runs import runs_dfa2
def _al(*a): raise TimeoutError
signal.signal(signal.SIGALRM, _al)
LIMIT = 5
specs = [l.split('\t')[0].strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
fams = [tuple(map(int, a.split('.'))) for a in sys.argv[2].split(',')]
tally = collections.Counter()
for spec in specs:
    for side in ('L', 'R'):
        got = TC.tail_dfa(spec, side)
        sp = mirror(spec) if side == 'R' else spec
        done = False
        for fam in fams:
            C = runs_dfa2(*fam)[0]
            opts = [('alone', C, None)]
            if got is not None:
                X, Rx, _ = product(got[0], sorted(got[1]), C); opts.append(('tail', X, frozenset(Rx)))
            for how, X, R in opts:
                for K in (2, 3):
                    for sim in (0, K):
                        t0 = time.time(); signal.alarm(LIMIT)
                        try: r, M = E.analyze(sp, K, X, R, strata=True, sim=sim)
                        except TimeoutError: r = 'timeout'
                        except Exception as e: r = 'err ' + type(e).__name__
                        finally: signal.alarm(0)
                        tally[r.split(':')[-1][:40]] += 1
                        if r == 'pass':
                            print('\t'.join(['PASS', spec, side, str(K), repr(X).replace(' ', ''),
                                             repr(sorted(R)).replace(' ', '') if R is not None else 'all',
                                             '-', '-', str(sim), 'runs%d%d%d' % fam, how, str(len(X))]), flush=True)
                            done = True; break
                    if done: break
                if done: break
            if done: break
print(dict(tally), file=sys.stderr)
