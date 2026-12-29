import sys, random
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from lexlp import feats, stage
from test_pot import transitions
def evalpot(w, names, recs, K, loc):
    W = dict(zip(names, w)); bad = []
    for L, R, m in recs:
        a = feats(L, R, K, loc); b = feats(m[1], m[2], K, loc)
        d = sum(W.get(k, 0) * v for k, v in b.items()) - sum(W.get(k, 0) * v for k, v in a.items())
        if d > -1e-6: bad.append((L, R, m))
    return bad
if __name__ == '__main__':
    K, loc = int(sys.argv[3]), int(sys.argv[4])
    recs = list(transitions(int(sys.argv[1]), int(sys.argv[2])))
    random.seed(0); random.shuffle(recs)
    train = recs[:2000]
    allrecs = recs
    for it in range(8):
        T = [(feats(L, R, K, loc), feats(m[1], m[2], K, loc)) for L, R, m in train]
        names = sorted(set(k for a, b in T for k in list(a) + list(b)))
        w, t = stage(T, names)
        ns = (t > 1e-6).sum()
        bad = evalpot(w, names, allrecs, K, loc)
        print('iter', it, 'train', len(train), 'strict', ns, 'violations', len(bad), flush=True)
        if ns < len(train) or not bad: break
        train += bad[:1000]
    for k, v in zip(names, w):
        if abs(v) > 1e-6: print('   %-8s %7.3f' % (k, v))
