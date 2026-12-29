import sys
sys.setrecursionlimit(10000)
H=None
calls=[0]
def F(s):
    """E(s) = 0.F(s) on S-words starting with 1, given as segment lists"""
    calls[0]+=1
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
        T=F([(j-1)//2,b-1]+rho)
        if T is H: return H
        return [0,T[0]+1]+T[1:]
    if a==1:
        if not r: return H
        j=0
        while j<len(r) and r[j]==0: j+=1
        if j==len(r): return H
        b=r[j]; rho=r[j+1:]
        T=F([b-1]+rho)
        if T is H: return H
        if j%2==0: return [0,T[0]+j//2+2]+T[1:]
        U=F([T[0]+(j+3)//2]+T[1:])
        if U is H: return H
        return [U[0]+1]+U[1:]
    X=F([a-2]+r)
    if X is H: return H
    V=F([X[0]+1]+X[1:])
    if V is H: return H
    return [V[0]+1]+V[1:]
if __name__=='__main__':
    from seg import Eseq
    import itertools, random
    bad=0;tot=0
    random.seed(3)
    for trial in range(30000):
        m=random.randint(1,8)
        sq=[random.choice([0,0,0,1,1,2,3,4,5]) for _ in range(m)]
        r1=Eseq(sq); r2=F(sq)
        tot+=1
        if r1!=r2:
            bad+=1
            if bad<10: print(sq,r1,r2)
    print('bad',bad,tot)
