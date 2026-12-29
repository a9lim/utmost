import sys
sys.setrecursionlimit(10000)
H=None
def F(s, d=0, st=None):
    """returns (result, maxdepth, ncalls)"""
    if st is None: st=[0,0]
    st[1]+=1; st[0]=max(st[0],d)
    a=s[0]; r=s[1:]
    if a==0:
        if not r: return H
        j=0
        while j<len(r) and r[j]==0: j+=1
        if j==len(r):
            c=j
            return [0,0,(c-1)//2] if c%2 else H
        b=r[j]; rho=r[j+1:]
        if j%2==0: return [0,0,j//2,b-1]+rho
        T=F([(j-1)//2,b-1]+rho,d+1,st)
        if T is H: return H
        return [0,T[0]+1]+T[1:]
    if a==1:
        if not r: return H
        j=0
        while j<len(r) and r[j]==0: j+=1
        if j==len(r): return H
        b=r[j]; rho=r[j+1:]
        T=F([b-1]+rho,d+1,st)
        if T is H: return H
        if j%2==0: return [0,T[0]+j//2+2]+T[1:]
        U=F([T[0]+(j+3)//2]+T[1:],d+1,st)
        if U is H: return H
        return [U[0]+1]+U[1:]
    X=F([a-2]+r,d+1,st)
    if X is H: return H
    V=F([X[0]+1]+X[1:],d+1,st)
    if V is H: return H
    return [V[0]+1]+V[1:]
def cells(s): return sum(2*a+1 for a in s)
