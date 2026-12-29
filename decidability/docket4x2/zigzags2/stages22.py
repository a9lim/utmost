import random, sys, re
from m22 import cycle
from phases import split, w_of, ext, fmt
from collections import Counter
random.seed(int(sys.argv[1])); n=int(sys.argv[2]); N=int(sys.argv[3])
pre_viol=0; Rshapes=Counter(); Lshapes=Counter(); post=0; ex={}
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
    b=split(L); w,h=w_of(L,R,b); M=ext(w,h); grown=False
    for c in range(3000):
        m=cycle(L,R)
        if m[0]=='halt': break
        L2,R2,kind=m[1],m[2],m[3]
        if len(L2)<len(tail) or L2[len(L2)-len(tail):]!=tail or split(L2)!=len(L2)-len(tail): break
        b2=split(L2); w2,h2=w_of(L2,R2,b2); M2=ext(w2,h2)
        Rt=list(R2)
        while Rt and Rt[-1]==0: Rt.pop()
        if not grown:
            if M2>M:
                # right-end event?
                if Rt==[0,1]: grown=True
                else: pre_viol+=1
            M=min(M,M2) if not grown else M2
        else:
            post+=1
            rs=''.join(map(str,Rt))
            rk = re.sub(r'(101)+$','(101)*',rs)
            Rshapes[rk]+=1
            ls=''.join(map(str,L2[:7]))
            Lshapes[(rk,ls)]+=1
            ex.setdefault((rk,ls),(fmt(w2,h2)))
        L,R=L2,R2
print('pre violations',pre_viol,'post visits',post)
for k,v in Rshapes.most_common(30): print(v,k)
print(len(Lshapes),'joint shapes')
for k,v in sorted(Lshapes.items(),key=lambda z:-z[1])[:40]: print(v,k,ex[k][-60:])
