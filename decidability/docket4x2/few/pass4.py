"""#4 1LB---_1LC0LA_1LB0RD_0RB1RC: the pass from a visit, predicted in pairs, checked by simulation.
Visit: C at p on blank, right blank, left list nearest first [r0,l0,r1,l1,...] with r0=r1=1, l0=l1=0."""
import random, itertools
def parse(m):
    tm={}
    for q,p in enumerate(m.split('_')):
        for x in range(2):
            t=p[3*x:3*x+3]
            tm[q,x]=None if t[0]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    return tm
tm=parse('1LB---_1LC0LA_1LB0RD_0RB1RC')
def simulate(left, steps=200000):
    n=len(left); tape={-1-k:v for k,v in enumerate(left)}; q,p=2,0; hi=0
    for t in range(steps):
        x=tape.get(p,0)
        if t>0 and q==2 and x==0 and p>=hi and [tape.get(p-1-i,0) for i in range(4)]==[1,0,1,0]:
            if tape.get(p-5,0)==0 and tape.get(p-6,0)==1: return ('closed',p,None)
            lo=min(tape); return ('visit',p,[tape.get(p-1-k,0) for k in range(p-lo)])
        a=tm[q,x]
        if a is None: return ('halt',p,None)
        wr,d,q2=a; tape[p]=wr; p+=d; q=q2; hi=max(hi,p)
        if p < -n-4: return ('left',p,None)
    return ('run',p,None)
def predict(left):
    L=list(left)+[0]*(len(left)%2)
    r=L[0::2]; l=L[1::2]
    i=next((j for j in range(len(l)) if l[j]==1), None)
    if i is None: return ('left',None,None)
    if r[i]==1: return ('halt',None,None)
    P=0
    for j in range(2,i): P^=r[j]
    if P==0: return ('closed',3,None)
    nr=[1,1,0,1]; nl=[0,0,0,0]   # new pair, pair0, pair1, pair2
    acc=0
    for k in range(3,i+1):
        # o(pair k) = r_2 ^ ... ^ r_{k-2}
        acc = 0
        for m in range(2,k-1): acc^=r[m]
        nr.append(acc); nl.append(0)
    nr+=r[i+1:]; nl+=l[i+1:]
    out=[]
    for a,b in zip(nr,nl): out+=[a,b]
    return ('visit',2,out)
def strip(w):
    w=list(w)
    while w and w[-1]==0: w.pop()
    return w
random.seed(3); bad=0; cnt={}
for trial in range(20000):
    n=random.randint(0,30)
    left=[1,0,1,0]+[random.randint(0,1) for _ in range(n)]
    s=simulate(left); pr=predict(left)
    cnt[s[0]]=cnt.get(s[0],0)+1
    ok = s[0]==pr[0] and (s[0]!='visit' or (s[1]==2 and strip(s[2])==strip(pr[2])))
    if not ok:
        bad+=1
        if bad<5: print('MISMATCH',left,s[:2],strip(s[2]) if s[2] else None,pr[0],strip(pr[2]) if pr[2] else None)
print('bad',bad,cnt)
