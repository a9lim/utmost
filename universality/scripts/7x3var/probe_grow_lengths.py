import sys, itertools
sys.path.insert(0, '.')
from systems import Queue, HALT, tokens
def surv(name, runs, w, G=10, cap=200000):
    Q = Queue(name, runs, list(w))
    for g in range(G):
        if len(Q) > cap: return True, Q
        if Q.run_pass(): return False, Q
    return True, Q
for runs in ([2,1,2,0,1],[2,0,1,2,1],[3,0,1,1,1]):
    print('N1', runs)
    for L in range(1, 17):
        ws = [w for w in itertools.product((0,1), repeat=L) if surv('N1', runs, w)[0]]
        print('  L', L, 'survivors', len(ws), [''.join(map(str,w)) for w in ws[:6]])
