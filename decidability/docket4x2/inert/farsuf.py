# Far suffixes S that act like a reference far end S0 on the state: st(A(W S)) = st(A(W S0)) for all W
import sys, itertools, collections
import a4
from a4 import A
def words(n): return [''.join(p) for p in itertools.product('01', repeat=n)]
LS = int(sys.argv[1]); LW = int(sys.argv[2])
def st(r): return r if isinstance(r, str) else r[0]
def main():
    Ws = [w for l in range(0, LW+1) for w in words(l)]
    Ss = [s for l in range(1, LS+1) for s in words(l) if s[-1] == '1']
    sig = collections.defaultdict(list)
    for S in Ss:
        sig[tuple(st(A(W + S)) for W in Ws)].append(S)
    print(len(Ss), 'suffixes,', len(sig), 'classes')
    for k, v in sorted(sig.items(), key=lambda kv: -len(kv[1]))[:15]:
        print(len(v), v[:12])
a4.run(main)
