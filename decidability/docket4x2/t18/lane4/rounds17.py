import random, sys
from sim17 import T
def rl(w):
    # run-length: list of (run, gap) pairs from a word starting with 1, trailing zeros dropped
    w=w.rstrip('0'); out=[]; i=0
    while i<len(w):
        j=i
        while j<len(w) and w[j]=='1': j+=1
        k=j
        while k<len(w) and w[k]=='0': k+=1
        out.append((j-i,k-j)); i=k
    return out
def canon_trace(tape, pos, q, fuel=600):
    t = dict(enumerate(tape)); hist=[]; grow=[]
    hi=max([i for i,v in t.items() if v==1]+[pos]); lo=min([i for i,v in t.items() if v==1]+[pos])
    hi0=hi
    for step in range(fuel):
        s=t.get(pos,0)
        if q==0 and s==1 and t.get(pos-1,0)==0 and t.get(pos-2,0)==1:
            hist.append((step,pos,'1'+''.join(str(t.get(i,0)) for i in range(pos+1,hi+1)), hi-hi0))
        a=T[(q,s)]
        if a is None: return 'halt',step,hist
        w,d,q2=a; t[pos]=w; pos+=d; q=q2
        if pos>hi: hi=pos
        if pos<lo: lo=pos
    return 'fuel',fuel,hist
if __name__=='__main__':
    random.seed(int(sys.argv[1]))
    shown=0
    for _ in range(4000):
        n=random.randint(8,18)
        tape=[random.randint(0,1) for _ in range(n)]
        q=random.randint(0,3); pos=random.randint(0,n-1)
        r,st,h=canon_trace(tape,pos,q)
        if r=='halt' and len(h)>=3 and shown<8:
            shown+=1
            print('HALT at',st,'start',''.join(map(str,tape)),q,pos)
            for x in h: print('   ',x[0],'p',x[1],'grow',x[3],x[2],rl(x[2]))
