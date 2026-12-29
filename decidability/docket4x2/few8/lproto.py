# L/R protocol for #12: run a pass from visit word, record each entry into R (boundary b), with
# the entry state, the depth of the L-excursion before it (min head pos relative to b), and the
# right end of L (cells b-1 down) at the entry.
import random,sys
from collections import Counter
from gen import rgaps,tape_of
TR={(0,0):(0,-1,1),(1,0):(1,-1,2),(1,1):(0,1,3),(2,0):(1,-1,1),(2,1):(0,-1,0),(3,0):(1,-1,2),(3,1):(1,1,1)}
S='ABCD'
def proto(gs, W=14, PAD=3000, maxsteps=10**6):
    left=tape_of(gs); n=len(left); tape=bytearray(PAD)+bytearray(left)+bytearray(PAD); p=PAD+n; q=1
    # find b: for first visit (g1>=2): b=p-2; for (1,k,...) b = p-k-4 (consumed zero of 3rd gap)
    if gs[0]>=2: b=p-2
    else: b=p-2-1-gs[1]-1
    ev=[]; inside=True; lo=p; t=0
    while t<maxsteps:
        x=tape[p]
        if t>0 and q==1 and x==0 and tape[p-1]==1 and tape[p-2]==0 and not any(tape[p+1:p+60]):
            ev.append(('V',)); return ev
        a=TR.get((q,x))
        if a is None: ev.append(('H',)); return ev
        tape[p]=a[0]; p2=p+a[1]; q=a[2]; t+=1
        if t>=7 or gs[0]>=2:
            if p2<b and inside: inside=False; lo=p2; ev.append(('exit',S[q]))
            elif p2>=b and not inside:
                inside=True
                ev.append(('in',S[q],b-lo,''.join(map(str,reversed(tape[b-W:b])))))
        if not inside: lo=min(lo,p2)
        p=p2
        if p<5: ev.append(('L',)); return ev
        if p>len(tape)-70: ev.append(('R',)); return ev
    ev.append(('run',)); return ev
if __name__=='__main__':
    random.seed(int(sys.argv[1])); N=int(sys.argv[2]); L=int(sys.argv[3]); pre=[int(x) for x in sys.argv[4].split(',')] if sys.argv[4] else []
    C=Counter(); D=Counter()
    for trial in range(N):
        gs=pre+rgaps(random.randint(2,L))
        if not pre: gs[0]=max(2,gs[0])
        ev=proto(gs)
        ins=[e for e in ev if e[0]=='in']
        for i,e in enumerate(ins):
            D[(i,e[2])]+=1
            if i>=1: C[(i,e[1],e[3])]+=1
    mx={}
    for (i,d),v in D.items(): mx[i]=max(mx.get(i,0),d)
    print('max depth per entry index', mx)
    for k,v in sorted(C.items(), key=lambda kv:-kv[1])[:40]: print(v,k)
