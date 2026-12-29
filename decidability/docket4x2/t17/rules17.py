# T17 two-mode model; verify against the machine
import random, sys
from sim import parse, T17
T=parse(T17)
def mstep(c,mode,p):
    g=lambda i:c.get(i,0)
    if mode=='A':
        if g(p)==0: c[p]=1; return 'A1','A',p-1
        if g(p-1)==1: c[p]=0; return 'A2',None,p
        if g(p-2)==0: c[p-2]=1;c[p-1]=1;c[p]=0; return 'A3','A',p-3
        c[p-2]=0; return 'A4','D',p+1      # 101 -> 001
    else: # D glider at x, c[x-1]==1
        if g(p)==0: c[p-1]=0;c[p]=1; return 'D1','D',p+1
        if g(p+1)==0: c[p]=0; return 'D2a','A',p+2
        c[p]=0; return 'D2b','D',p+2
def closed(c,mode,p):
    o=[i for i in c if c[i]]
    if mode=='A': return all(i>p for i in o)
    return all(i<p for i in o)
def macro_run(c,mode,p,maxn=5000):
    c=dict(c)
    for n in range(maxn):
        if closed(c,mode,p): return 'closed',c
        r,mode,p=mstep(c,mode,p)
        if r=='A2': return 'halt',c
    return 'run',c
def real_run(c,q,p,maxn=20000):
    # run machine; closed when A at p with blank <=p, or (D at x with blank >= x and c[x-1]==1 after D?) ; use macro-equivalent points:
    tape=dict(c)
    for n in range(maxn):
        s=tape.get(p,0); o=[i for i in tape if tape[i]]
        if q==0 and all(i>p for i in o): return 'closed',tape
        if q==3 and all(i<p for i in o) and tape.get(p-1,0)==1: return 'closed',tape
        a=T[(q,s)]
        if a is None: return 'halt',tape
        w,d,nq=a; tape[p]=w; p+=d; q=nq
    return 'run',tape
if __name__=="__main__":
  random.seed(1); bad=0
  for t in range(3000):
      L=random.randint(1,30); w=[random.randint(0,1) for _ in range(L)]
      c={i:w[i] for i in range(L) if w[i]}
      if random.random()<0.5:
          p=random.randint(-1,L); r1=macro_run(c,'A',p); r2=real_run(c,0,p)
      else:
          x=random.randint(1,L); c[x-1]=1; r1=macro_run(c,'D',x); r2=real_run(c,3,x)
      t1=(r1[0],{k for k,v in r1[1].items() if v}); t2=(r2[0],{k for k,v in r2[1].items() if v})
      if r1[0]!=r2[0] or (r1[0]=="halt" and t1!=t2):
          bad+=1
          if bad<4: print(w,r1[0],r2[0])
  print('mismatches',bad)
