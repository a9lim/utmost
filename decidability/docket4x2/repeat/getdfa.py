import sys, pickle
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import tailccert as TCC
spec, side, L = sys.argv[1], sys.argv[2], int(sys.argv[3])
out = []
for d, dfa, R in TCC.tail_dfas(spec, side, L):
    print(d, len(dfa), dfa, sorted(R), flush=True)
    out.append((d, dfa, R))
pickle.dump(out, open(sys.argv[4], 'wb'))
