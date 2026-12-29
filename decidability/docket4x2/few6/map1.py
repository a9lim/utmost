# #1: canonical pass maps P u -> P' t' with absolute alignment of tails. few6.
import sys,itertools
from cls1 import nxt,cls
P=sys.argv[1]; n=int(sys.argv[2]); want=sys.argv[3] if len(sys.argv)>3 else None
rows=[]
for k in range(n+1):
  for bits in itertools.product('01',repeat=k):
    u=''.join(bits)
    if k and u[-1]=='0': continue
    w='011'+P+u
    o=nxt(w)
    if o[0]!='visit': continue
    s,p=o[1],o[4]
    c=cls(s[3:])
    if want and c!=want: continue
    # old u starts at cell 4+len(P); new t' starts at cell p+1+3+len(c)
    us=4+len(P); ts=p+4+len(c)
    rows.append((u,c,s[3+len(c):],us,ts,p,o[3]))
for r in rows[:40]:
    u,c,t,us,ts,p,st=r
    print('%-12s -> %-9s p=%d steps=%d  u@%d: %s   t@%d: %s' % (u,c,p,st,us,' '*(us-ts+3)+u if us>=ts else u, ts, ' '*3+t))
