import sys
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import scc, lplevels as LPL, t10run as TR
from t15lp import project
L,R=sys.argv[1],sys.argv[2]
lst,ldd=scc.LEFT[L](); rst,rdd=scc.RIGHT[R]()
c=LPL.Cert(TR.sweep(ldd,rdd,'2',None))
pl=project(c.kl,c.dl,ldd); pr=project(c.kr,c.dr,rdd)
bad,comp=scc.analyse(c,lst,pl,show=0)
adj={}
for t in c.transitions(): adj.setdefault(t[1],set()).add(t[2])
for t in bad[:int(sys.argv[3])]:
    cyc=scc.cycle(c,t,adj,comp)
    print('cycle length',len(cyc)-1)
    for v in cyc:
        a,q,s,b=c.decode(v)
        print('   %s %d  L%-3d %-28s R%-3d %s'%('ABCD'[q],s,a,lst[pl[a]],b,rst[pr[b]]))
