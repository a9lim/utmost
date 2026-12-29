import itertools, sys, collections
import lpq
N=int(sys.argv[1]); K=int(sys.argv[2])
def L1(t): return max([i for i,c in enumerate(t) if c],default=-1)
tr=collections.Counter()
for n in range(1,N+1):
    for w in itertools.product((0,1),repeat=n):
        if w[-1]==0: continue
        for q in 'BC':
            sn,r=lpq.rounds(q,w)
            for a,b in zip(sn,sn[1:]):
                La,Lb=L1(a),L1(b)
                if Lb>La:
                    fa=''.join(map(str,a[max(0,La-K+1):La+1])); fb=''.join(map(str,b[max(0,Lb-K+1):Lb+1]))
                    tr[(fa,fb,Lb-La)]+=1
for k,v in sorted(tr.items(),key=lambda x:-x[1])[:40]: print(k,v)
