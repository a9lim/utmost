import sys, signal, time
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4d713cca74ce0bad/decidability/docket4x2')
import extcert as E
from walkabs import mirror
E.STEPS = 20000
def _al(*a): raise TimeoutError
signal.signal(signal.SIGALRM, _al)
def run(spec, side, K, sim, dfa=E.DFA2, R=None, wt=None, lim=30):
    sp = mirror(spec) if side == 'R' else spec
    signal.alarm(lim)
    try:
        M = E.Machine(sp, K, dfa=dfa, R=R, strata=True, sim=sim, wt=wt, vw=wt is not None)
        return M.analyze()
    except E.Fail as e: return str(e)
    except TimeoutError: return 'timeout'
    finally: signal.alarm(0)
if __name__ == '__main__':
    for line in open(sys.argv[1]):
        spec, side = line.split()
        res = []
        for K, sim in [(5, 5), (7, 7), (9, 9)]:
            res.append('%d/%d: %s' % (K, sim, run(spec, side, K, sim)[:55]))
        print(spec, side, ' || '.join(res), flush=True)
