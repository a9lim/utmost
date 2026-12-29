"""T22 1LB---_1LC0RC_0RD0LA_0RB1RB: token cycle model, checked against the machine."""
import random
T={(0,0):(1,-1,1),(0,1):None,(1,0):(1,-1,2),(1,1):(0,1,2),(2,0):(0,1,3),(2,1):(0,-1,0),(3,0):(0,1,1),(3,1):(1,1,1)}
def g(l,i): return l[i] if i<len(l) else 0
def cycle(L,R):
    """A on slot (head 0), L,R nearest first. Returns ('halt',) or ('A',L2,R2,info)."""
    L=list(L); R=list(R); k=0
    while True:
        if g(L,0)==1: L=L[1:]; R=[0]+R; k+=1
        elif g(L,1)==1:
            if g(L,2)==1: return ('halt',)
            L=L[3:]; R=[0,1,1]+R; k+=1
        else: break
    tcell_from_head = None
    P=[0,1,0]+L[2:]
    while True:
        a,b,c,d=g(R,0),g(R,1),g(R,2),g(R,3)
        if a==1:
            if P[0]!=0: return ('halt',)
            return ('A',P[1:],[0]+R[1:],'t1')
        if b==1:
            if c==1: P=[0,1,0]+P; R=R[3:]
            else: return ('A',P,[0,1]+R[3:],'t0')
        elif c==1: P=[0,0,0]+P; R=R[3:]
        elif d==1: P=[0,1,0,0]+P; R=R[4:]
        else: return ('A',[0]+P,[0,1]+R[4:],'tb')
def machine_cycle(L,R,fuel=10**6):
    """run raw machine from A on slot until next A that follows a D-or-B... we stop at next A visit after the first left move past ... simpler: stop at the first A whose previous state was C after a right-moving phase."""
    tape={}
    for i,x in enumerate(L): tape[-1-i]=x
    tape[0]=0
    for i,x in enumerate(R): tape[1+i]=x
    p=0;q=0;moved_right=False
    for s in range(fuel):
        x=tape.get(p,0); t=T[(q,x)]
        if t is None: return ('halt',)
        w,d,q2=t; tape[p]=w; p+=d
        if q==3: moved_right=True
        q=q2
        if q==0 and moved_right:
            lo=min(tape); hi=max(tape)
            L2=[tape.get(i,0) for i in range(p-1,lo-1,-1)]
            R2=[tape.get(i,0) for i in range(p+1,hi+1)]
            if tape.get(p,0)!=0: return ('halt',)  # A on 1 halts next step
            return ('A',L2,R2)
    return None
def trim(l):
    l=list(l)
    while l and l[-1]==0: l.pop()
    return l
if __name__=='__main__':
    random.seed(1); bad=0
    for t in range(20000):
        L=[random.randint(0,1) for _ in range(random.randint(0,12))]
        R=[0]+[random.randint(0,1) for _ in range(random.randint(0,12))]
        a=cycle(L,R); b=machine_cycle(L,R)
        if a[0]!=b[0] or (a[0]=='A' and (trim(a[1])!=trim(b[1]) or trim(a[2])!=trim(b[2]))):
            bad+=1
            if bad<5: print(L,R,a,b)
    print('mismatches',bad)
