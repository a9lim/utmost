import random, sys
from m22 import cycle, g
def split(L):
    for i in range(len(L)-1):
        if L[i]==1 and L[i+1]==1: return i
    return None
def w_of(L,R,b):
    x=L[:b]  # cells between barrier and slot, nearest first
    w=list(reversed(x))+[0]+list(R)
    while len(w)>len(x)+1 and w[-1]==0: w.pop()
    return w, len(x)
def ext(w,h):
    last=max([i for i,v in enumerate(w) if v==1], default=-1)
    return max(last+1,h+1)
def fmt(w,h): return ''.join(str(v) for v in w[:h])+'['+str(w[h])+']'+''.join(str(v) for v in w[h+1:])
def phase(L,R,maxc=5000,show=False):
    b=split(L)
    if b is None: return ('Q',0,0,0)
    tail=L[b:]
    w,h=w_of(L,R,b); E0=ext(w,h); Emax=E0; c=0
    while c<maxc:
        if show: print('%4d E=%3d %s'%(c,ext(w,h),fmt(w,h)))
        m=cycle(L,R); c+=1
        if m[0]=='halt': return ('halt',c,E0,Emax)
        L,R=m[1],m[2]
        if len(L)<len(tail) or L[len(L)-len(tail):]!=tail or split(L)!=len(L)-len(tail):
            return ('end',c,E0,Emax)
        b=split(L); w,h=w_of(L,R,b); Emax=max(Emax,ext(w,h))
    return ('long',c,E0,Emax)
if __name__=='__main__':
    random.seed(int(sys.argv[1])); n=int(sys.argv[2]); N=int(sys.argv[3])
    res=[]
    for t in range(N):
        x=[random.randint(0,1) for _ in range(random.randint(0,n))]
        # make x 11-free and not ending in 1
        y=[]
        for v in x:
            if v==1 and y and y[-1]==1: v=0
            y.append(v)
        if y and y[-1]==1: y[-1]=0
        L=y+[1,1]+[random.randint(0,1) for _ in range(3)]
        R=[0]+[random.randint(0,1) for _ in range(random.randint(0,n))]
        r=phase(L,R)
        res.append((r,L,R))
    from collections import Counter
    print(Counter(r[0][0] for r in res))
    res.sort(key=lambda r:-(r[0][3]-r[0][2]))
    for r in res[:5]: print(r[0], 'L=',r[1],'R=',r[2])
    res.sort(key=lambda r:-r[0][1])
    for r in res[:5]: print(r[0], 'L=',r[1],'R=',r[2])
