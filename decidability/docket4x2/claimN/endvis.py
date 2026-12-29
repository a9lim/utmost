# For runs from 11v (blank left), list events: bounces (offset from current frontier F),
# growth, relaunch positions, and the final outcome. Summarise the event sequences after the
# first growth.
import sys, itertools
from sim import T
from collections import Counter
def events(v, maxs=200000):
    tape={i:int(c) for i,c in enumerate('11'+v)}
    F=max(i for i,c in tape.items() if c); p=0; q='D'; ev=[]; hist=[]
    for t in range(maxs):
        if p<0: ev.append('ret'+q); return ev
        s=tape.get(p,0)
        if q=='D' and s==1 and tape.get(p+1,0)==1:
            rest=''.join(str(tape.get(i,0)) for i in range(p,F+1))
            if rest=='11': ev.append('rr'); return ev
            if rest=='111101': ev.append('gl'); return ev
            if tape.get(p+2,0)==1 and tape.get(p+3,0)==0:
                ev.append('b%d'%(p-F) if p+3<=F else 'G')   # bounce at p (particle at p), offset to F
        a=T[(q,s)]; w,d,q2=a
        tape[p]=w
        if w and p>F: F=p
        p+=d; q=q2
    ev.append('fuel'); return ev
if __name__=='__main__':
    N=int(sys.argv[1]); c=Counter()
    for n in range(N+1):
        for R in itertools.product('01',repeat=n):
            v=''.join(R)
            if v and v[-1]=='0': continue
            ev=events(v)
            if 'G' not in ev: continue
            i=ev.index('G')
            tail=[e for e in ev[i:] if e[0] in 'Gbrg' and (e[0]!='b' or int(e[1:])>=-9)]
            c[' '.join(tail)]+=1
    for k,vv in c.most_common(40): print(vv,k)
