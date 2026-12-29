import sys, random
from sim import parse
M2='---1LB_1RC0LD_1LD0RB_0LA0LC'
def walls_right(tape,h,R):
    # positions k>h with c_k==c_{k+1}, k+1<=R+1
    return [k for k in range(h+1,R+2) if tape.get(k,0)==tape.get(k+1,0)]
def ER(tape,h):
    nz=[p for p,v in tape.items() if v]
    R=max(nz) if nz else h
    if R<=h: return 0
    # nearest wall strictly right of head: pair (k,k+1), k>h
    k=h+1
    while k<=R and tape.get(k,0)!=tape.get(k+1,0): k+=1
    return max(0,R-k)
def EL(tape,h):
    nz=[p for p,v in tape.items() if v]
    L=min(nz) if nz else h
    if L>=h: return 0
    k=h-1
    while k>=L and tape.get(k,0)!=tape.get(k-1,0): k-=1
    return max(0,k-L)
def show(tape,h,q,lo,hi):
    s=''
    for p in range(lo,hi+1):
        v=tape.get(p,0)
        s+=('ABCD'[q] if v==0 else 'abcd'[q]) if p==h else str(v)
    return s
def run(m,q,tape,h,cap,fns,report=5):
    tm=parse(m); tape=dict(tape); hist=[]
    lo=min(tape)-2; hi=max(tape)+2
    prev=[f(tape,h) for f in fns]
    bad=0
    for t in range(cap):
        x=tape.get(h,0); tr=tm[q,x]
        if tr is None: return t,bad
        w,d,q2=tr; tape[h]=w; h+=d; q=q2
        lo=min(lo,h-2); hi=max(hi,h+2)
        cur=[f(tape,h) for f in fns]
        if cur>prev and report>0:
            print('t=%d up %s -> %s'%(t,prev,cur)); print('   before:',hist[-1] if hist else ''); print('   after: ',show(tape,h,q,lo,hi)); report-=1; bad+=1
        hist.append(show(tape,h,q,lo,hi))
        prev=cur
    return None,bad
if __name__=='__main__':
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    for trial in range(int(sys.argv[2]) if len(sys.argv)>2 else 5):
        L=random.randint(6,14)
        tape={i:random.randint(0,1) for i in range(L)}
        h=random.randrange(L); q=random.randrange(4)
        print('== start',show(tape,h,q,-2,L+2))
        print(run(M2,q,tape,h,100000,[ER,EL]))
