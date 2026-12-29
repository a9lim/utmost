# Wall-level model of T13: a configuration is a set of walls {pos: type} (wall at (i,i+1),
# type = the common cell value), and the head between sweeps. Checked against the machine.
import sys, random, collections
T = {(0,0):(0,-1,1),(0,1):None,(1,0):(0,-1,2),(1,1):(0,1,3),
     (2,0):(1,-1,3),(2,1):(1,-1,1),(3,0):(1,1,1),(3,1):(1,-1,0)}
def walls(t,lo,hi):
    return {i:t.get(i,0) for i in range(lo,hi) if t.get(i,0)==t.get(i+1,0)}
def toggle(W,i,newtype):
    if i in W: del W[i]
    else: W[i]=newtype
def right_sweep(W,s):
    """Right sweep from D at s (c_s=0); wall (s-1,s) is toggled (type 1 if created).
    Returns position of R1 (B reading 0) and mutates W."""
    # toggle at s-1: c_{s-1} unchanged, c_s 0->1. if c_{s-1}==0 there was a 00 wall: removed; else 11 created.
    toggle(W,s-1,1)
    ks=sorted(k for k in W if k>=s)
    moved=[]
    for k in ks:
        if W[k]==1: moved.append(k)
        else:
            first00=k; break
    for k in moved: del W[k]
    for k in moved: W[k-2]=0
    del W[first00]
    return first00+1
def left_sweep(W,x):
    """Left sweep from B at x (c_x=0). Returns ('turn', s) with W mutated, or ('halt',)."""
    while True:
        ks=sorted((k for k in W if k<x), reverse=True)
        y=ks[0]; yp=ks[1]; f=y-yp; v=W[y]
        if v==1:
            if f>=2:
                del W[y]; W[y-1]=0; x=y-1; continue          # LB1
            else:
                del W[y]; del W[y-1]; toggle(W,y-2,0); W[y+1]=0; return ('turn',y+2)   # LB0
        else:
            if f==1:
                del W[y-1]; toggle(W,y-2,1); return ('turn',y+1)   # LC0 (00@y removed by the sweep)
            if f==2: return ('halt',)
            if f==3:
                del W[y]; W[y-1]=1; x=y-3; continue          # LC1
            del W[y]; W[y-3]=0; toggle(W,y-4,0)
            W[y-2]=0   # created, removed by the right sweep's start toggle at s-1=y-2
            return ('turn',y-1)                               # LC1*
def cyc_model(W,x):
    r=left_sweep(W,x)
    if r[0]=='halt': return None
    return right_sweep(W,r[1])
def cyc_machine(t,x):
    q,p=1,x; prevd=-1; k=0
    while True:
        c=t.get(p,0); a=T[(q,c)]
        if a is None: return None
        if q==1 and c==0 and prevd==1 and k>0: return p
        w,d,q2=a; t[p]=w; prevd=d; p+=d; q=q2; k+=1
        if k>100000: return 'long'
if __name__=='__main__':
    random.seed(int(sys.argv[1])); cnt=collections.Counter()
    for trial in range(int(sys.argv[2])):
        n=random.randint(3,40)
        t={i:random.randint(0,1) for i in range(-n,n)}
        x=random.randint(-n+1,n-1); t[x]=0
        W=walls(t,-n-6,n+6)
        pm=cyc_machine(t,x)
        try:
            pw=cyc_model(W,x)
        except Exception as e:
            cnt['modelerr']+=1; continue
        if pm is None or pw is None:
            cnt['halt-agree' if pm==pw else 'halt-bad']+=1; continue
        Wm=walls(t,-n-6,n+6)
        Wp={k:v for k,v in W.items() if -n-6<=k<n+6}
        cnt['ok' if (pm==pw and Wm==Wp) else 'bad']+=1
        if not (pm==pw and Wm==Wp) and cnt['bad']<3:
            print('BAD',x,pm,pw,sorted(set(Wm.items())^set(Wp.items())))
    print(cnt)
