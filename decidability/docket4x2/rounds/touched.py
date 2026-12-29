# H4 macro with tracking of the deepest touched cell; prints at each phase start (after S) the
# processed part of u (head..deepest touched) and the old part.
import sys, random
def round_(x,b,touch):
    r=b
    while x.get(r,0)==1: r-=1
    d=b-r
    x[r]=1; x[r-1]=1-x.get(r-1,0); touch[0]=min(touch[0],r-1)
    k=1
    while x.get(r+2*k,0)==1: k+=1
    p=r+2*k
    for jj in range(r+1,p,2): x[jj]=1-x.get(jj,0)
    x[p]=1
    if x[p-1]==1: return None,d,p
    return p-2,d,p
def runL(L, verbose=True):
    n=len(L); x={i:int(c) for i,c in enumerate(L)}; x[n]=0; x[n+1]=1
    b=n-1; touch=[n]; hi=n+1; z=0; phases=[]
    while True:
        u_proc=''.join(str(x.get(i,0)) for i in range(b,touch[0]-1,-1))
        nb,d,p=round_(x,b,touch)
        if d%2==1: z+=1
        else:
            phases.append(z)
            if verbose: print('S z=%2d j=%2d  proc=%s'%(z,z+1,u_proc))
            z=0
        if nb is None:
            return phases
        b=nb
if __name__=='__main__':
    L=sys.argv[1]
    print(runL(L))
