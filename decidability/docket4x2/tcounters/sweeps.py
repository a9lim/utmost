# print the configurations at turning points of an M2 right visit
import sys
from vtrace import trace
q=sys.argv[1]; w=[int(c) for c in sys.argv[2]]
r,rows=trace(q,w)
prevdir=None
for i,(q,p,t) in enumerate(rows):
    if i+1<len(rows):
        d=rows[i+1][1]-p
    else: d=0
    # mark: start of a D left sweep (state D and previous not D) and start of right sweep segments
    if i>0 and q=='D' and rows[i-1][0]!='D' or (i>0 and q in 'BC' and rows[i-1][0]=='A') or i==0:
        W=max(max(k for k,v in enumerate(t) if v) if any(t) else 0, p)+2
        s=''.join((q if t[k] else q.lower()) if k==p else ('1' if t[k] else '.') for k in range(W))
        print('%5d %s'%(i,s))
print('returns',r)
