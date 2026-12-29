"""Non-strict V' (rep.py) over the open holes, both sides: which would a nested-repeat decider close?"""
import sys, signal, time, multiprocessing as mp
sys.path.insert(0, '/private/tmp/claude-501/s/108434598446/scratchpad/tailc')
import rep, extcert as E, esccert as ES
from walkabs import mirror
E.STEPS = 20000
def al(*a): raise TimeoutError
def one(row):
    spec, side = row
    signal.signal(signal.SIGALRM, al)
    t0 = time.time(); seen = []
    sp = mirror(spec) if side == 'R' else spec
    try:
        for src, dfa, R in ES.classes(spec, side):
            for K in (3, 5):
                for cls in (rep.RM, rep.REM):
                    if time.time() - t0 > 25: return 'FAIL\t%s\t%s\tbudget %s' % (spec, side, ' | '.join(seen[-3:]))
                    signal.alarm(8)
                    try:
                        M = cls(sp, K, dfa=dfa, R=R, strata=True, sim=K if src == 'tail' else 0)
                        r = M.analyze()
                    except E.Fail as e: r = str(e)
                    except Exception as e: r = type(e).__name__
                    finally: signal.alarm(0)
                    if r == 'pass':
                        return 'PASS\t%s\t%s\t%s %d K%d %s %.0fs' % (spec, side, src, len(dfa), K, cls.__name__, time.time() - t0)
                    seen.append('%s/%d/%s: %s' % (src, K, cls.__name__, r[:40]))
    except Exception as e:
        seen.append(type(e).__name__)
    return 'FAIL\t%s\t%s\t%s' % (spec, side, ' | '.join(seen[-3:]))
if __name__ == '__main__':
    rows = [(l.split('\t')[0], s) for l in open(sys.argv[1]) if l.strip() and not l.startswith('#') for s in 'LR']
    with mp.Pool(int(sys.argv[2])) as p:
        for r in p.imap_unordered(one, rows):
            print(r, flush=True)
