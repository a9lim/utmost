"""each side x each candidate class family x K: extcert verdict (strata, sim K, cap 4) with the
product of the side's tail DFA and the candidate"""
import sys, os, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import extcert as E
from walkabs import mirror
from prod import product
from seg import Twin
from subset import subset_dfa
from altc import altc
from zsw import zsw
from runs import runs_dfa2
DF = {}
for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'catd', 'dfas.tsv')):
    f = line.rstrip('\n').split('\t')
    if len(f) >= 5:
        try: d, r = eval(f[4]); DF[(f[0], f[1])] = (d, r)
        except Exception: pass
cands = {
    'none': ((0, 1), (1, 1)),
    'X(win1)': subset_dfa(Twin(1)[0], ((0, 1), (1, 1)))[0],
    'X(win2)': subset_dfa(Twin(2)[0], ((0, 1), (1, 1)))[0],
    'alt3': altc(3)[0], 'alt5': altc(5)[0],
    'zsw2': zsw(2)[0], 'zsw3': zsw(3)[0],
    'runs022': runs_dfa2(0, 2, 2)[0], 'runs112': runs_dfa2(1, 1, 2)[0], 'runs023': runs_dfa2(0, 2, 3)[0],
}
if __name__ == "__main__":
    sides = [l.split() for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
    Ks = [int(k) for k in sys.argv[2].split(',')] if len(sys.argv) > 2 else [3, 5]
    only = sys.argv[3].split(',') if len(sys.argv) > 3 else list(cands)
    for spec, side in sides:
        D, R = DF.get((spec, side), (((0, 1), (1, 1)), [0, 1]))
        sp = mirror(spec) if side == 'R' else spec
        for name in only:
            C = cands[name]
            X, Rx, _ = product(D, R, C)
            for K in Ks:
                t0 = time.time()
                M = E.Machine(sp, K, dfa=X, R=Rx, strata=True, sim=K, cap=4)
                try: r = M.analyze()
                except E.Fail as e: r = str(e)
                except Exception as e: r = 'error ' + repr(e)[:60]
                print('\t'.join([spec, side, name, str(len(X)), str(K), r, '%.1fs' % (time.time() - t0)]), flush=True)
    