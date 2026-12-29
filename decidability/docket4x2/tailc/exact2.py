import sys, pickle
from exact import exact_tails
spec, side, L = sys.argv[1], sys.argv[2], int(sys.argv[3])
T, lent, S, sh, unk = exact_tails(spec, side, L, int(sys.argv[4]) if len(sys.argv) > 4 else 100000)
pickle.dump(S, open('ex_%s_%s_%d.pkl' % (spec, side, L), 'wb'))
import collections
c = collections.Counter(len(t) for t in S)
print(spec, side, 'shrink', sh, 'unk', unk, ' '.join(str(c[i]) for i in range(L + 1)), flush=True)
