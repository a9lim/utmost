import random, sys
from m22 import cycle, g
from phases import split, w_of, ext, fmt
from collections import Counter
def toks(L):
    t=[]; i=0
    while True:
        if g(L,i)==1: t.append('e'); i+=1
        elif g(L,i+1)==1:
            if g(L,i+2)==1: return t,'halt'
            t.append('b'); i+=3
        else: return t,'turn'
random.seed(int(sys.argv[1])); n=int(sys.argv[2]); N=int(sys.argv[3])
st=Counter(); maxround=0; shown=0; between=Counter()
for trial in range(N):
    x=[random.randint(0,1) for _ in range(random.randint(0,n))]
    y=[]
    for v in x:
        if v==1 and y and y[-1]==1: v=0
        y.append(v)
    if y and y[-1]==1: y[-1]=0
    L=y+[1,1]+[random.randint(0,1) for _ in range(3)]
    R=[0]+[random.randint(0,1) for _ in range(random.randint(0,n))]
    tail=L[len(y):]
    b=split(L); w,h=w_of(L,R,b); M=ext(w,h); grown=False; lastf=None; since=0; hist=[]
    for c in range(5000):
        Rt=list(R)
        while Rt and Rt[-1]==0: Rt.pop()
        tk,end=toks(L)
        m=cycle(L,R)
        if m[0]=='halt': break
        L2,R2,kind=m[1],m[2],m[3]
        if len(L2)<len(tail) or L2[len(L2)-len(tail):]!=tail or split(L2)!=len(L2)-len(tail): break
        b2=split(L2); w2,h2=w_of(L2,R2,b2); M2=ext(w2,h2)
        wa=w+[0]*max(0,len(w2)-len(w)); wb=w2+[0]*max(0,len(w)-len(w2))
        fd=next((i for i in range(len(wa)) if wa[i]!=wb[i]),None)
        hist.append(fmt(w,h)[-90:])
        if not grown:
            if M2>M: grown=True
        else:
            since+=1
            ist=[i for i,t in enumerate(tk) if t=='e']
            if Rt==[0,1] and end=='turn' and ist and ist[-1]>=1:   # case (i) from a clean visit
                if lastf is not None:
                    st['dec' if fd<lastf else ('same' if fd==lastf else 'inc')]+=1
                    between[since]+=1
                    if fd>=lastf and shown<1: shown+=1; print('\n'.join(hist[-25:])); print('---')
                maxround=max(maxround,since); since=0; lastf=fd
        L,R,w,h,M=L2,R2,w2,h2,M2
print(st); print('max cycles between breaks',maxround); print(sorted(between.items())[-5:])
