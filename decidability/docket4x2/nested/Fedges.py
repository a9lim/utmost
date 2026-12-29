import sys
sys.setrecursionlimit(10000)
H=None
edges=[]
def F(s, log=True):
    a=s[0]; r=s[1:]
    def call(t, kind):
        if log: edges.append((tuple(s),tuple(t),kind))
        return F(t,log)
    if a==0:
        if not r: return H
        j=0
        while j<len(r) and r[j]==0: j+=1
        if j==len(r):
            c=j
            return [0,0,(c-1)//2] if c%2 else H
        b=r[j]; rho=r[j+1:]
        if j%2==0: return [0,0,j//2,b-1]+rho
        T=call([(j-1)//2,b-1]+rho,'0odd')
        if T is H: return H
        return [0,T[0]+1]+T[1:]
    if a==1:
        if not r: return H
        j=0
        while j<len(r) and r[j]==0: j+=1
        if j==len(r): return H
        b=r[j]; rho=r[j+1:]
        T=call([b-1]+rho,'1a')
        if T is H: return H
        if j%2==0: return [0,T[0]+j//2+2]+T[1:]
        U=call([T[0]+(j+3)//2]+T[1:],'1b')
        if U is H: return H
        return [U[0]+1]+U[1:]
    X=call([a-2]+r,'2a')
    if X is H: return H
    V=call([X[0]+1]+X[1:],'2b')
    if V is H: return H
    return [V[0]+1]+V[1:]
def cells(s): return sum(2*a+1 for a in s)
