import sys, os, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import extcert as E
import repcert as RC
from walkabs import mirror
from prod import product
from seg import Twin
from subset import subset_dfa
spec, side = sys.argv[1], sys.argv[2]
D, R = eval(sys.argv[3]), eval(sys.argv[4])
C = eval(sys.argv[5]); Ks = [int(k) for k in sys.argv[6].split(',')]
X, Rx, _ = product(D, R, C)
sp = mirror(spec) if side == 'R' else spec
for K in Ks:
    for cls_ in (E.Machine, RC.RM):
        for wt, vw in ((None, False), ('zeros', True), ('ones', True)):
            t0 = time.time()
            M = cls_(sp, K, dfa=X, R=Rx, strata=True, sim=K, cap=4, wt=wt, vw=vw)
            try: r = M.analyze()
            except E.Fail as e: r = str(e)
            print(K, cls_.__name__, wt, r, '%.1fs' % (time.time() - t0), flush=True)
