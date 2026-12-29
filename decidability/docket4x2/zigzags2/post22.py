import random, sys, re
from m22 import cycle
from phases import split, w_of, ext, fmt
from collections import Counter
random.seed(int(sys.argv[1])); n=int(sys.argv[2]); N=int(sys.argv[3])
def comp(s):
    s=re.sub(r'(?:001){2,}','(001)+',s)
    s=re.sub(r'(?:101){2,}','(101)+',s)
    s=re.sub(r'(?:010){2,}','(010)+',s)
    s=re.sub(r'(?:011){2,}','(011)+',s)
    return s
shapes=Counter(); ex={}
for t in range(N):
    x=[random.randint(0,1) for _ in range(random.randint(0,n))]
    y=[]
    for v in x:
        if v==1 and y and y[-1]==1: v=0
        y.append(v)
    if y and y[-1]==1: y[-1]=0
    L=y+[1,1]+[random.randint(0,1) for _ in range(3)]
    R=[0]+[random.randint(0,1) for _ in range(random.randint(0,n))]
    tail=L[len(y):]
    b=split(L); w,h=w_of(L,R,b); M=ext(w,h); grown=False; f=None
    for c in range(3000):
        m=cycle(L,R)
        if m[0]=='halt': break
        L2,R2,kind=m[1],m[2],m[3]
        if len(L2)<len(tail) or L2[len(L2)-len(tail):]!=tail or split(L2)!=len(L2)-len(tail): break
        b2=split(L2); w2,h2=w_of(L2,R2,b2); M2=ext(w2,h2)
        # turn cell of this cycle: first index where w and w2 differ
        wa=w+[0]*(len(w2)-len(w)) if len(w2)>len(w) else w
        wb=w2+[0]*(len(w)-len(w2)) if len(w)>len(w2) else w2
        fd=next((i for i in range(len(wa)) if wa[i]!=wb[i]),None)
        if not grown:
            if M2>M: grown=True; f=fd
        else:
            f=min(f,fd) if fd is not None else f
            S=''.join(map(str,w2[f:h2])); Rt=list(R2)
            while Rt and Rt[-1]==0: Rt.pop()
            key=comp(S)+' [0] '+comp(''.join(map(str,Rt)))
            shapes[key]+=1; ex.setdefault(key,fmt(w2,h2)[-70:])
        L,R,w,h,M=L2,R2,w2,h2,M2
print(len(shapes),'shapes')
for k,v in shapes.most_common(60): print(v,k)
