import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import extcert as E
from walkabs import mirror
spec, side = sys.argv[1], sys.argv[2]
dfa = eval(sys.argv[3]); Ks = [int(k) for k in sys.argv[4].split(',')]
cap = int(sys.argv[5]) if len(sys.argv) > 5 else 4
sp = mirror(spec) if side == 'R' else spec
for K in Ks:
    for sim in (0, K):
        M = E.Machine(sp, K, dfa=dfa, R=None, strata=True, sim=sim, cap=cap)
        try:
            r = M.analyze()
        except E.Fail as e:
            r = str(e)
        gmax = {}
        for (q, A), outs in M.S.items():
            for o in outs:
                if o: gmax[q] = max(gmax.get(q, 0), o[2])
        print('K=%d sim=%d keys=%d %s  maxg=%s' % (K, sim, len(M.S), r, gmax))
