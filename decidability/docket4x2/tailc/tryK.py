import sys, pickle
from tryext import run
spec, side, fn = sys.argv[1], sys.argv[2], sys.argv[3]
dfa, R = pickle.load(open(fn, 'rb'))[:2]
for a in sys.argv[4:]:
    K, sim, lim = map(int, a.split(','))
    print(K, sim, run(spec, side, K, sim, dfa, R, None, 'extent', lim=lim), flush=True)
