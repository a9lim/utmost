import sys
sys.setrecursionlimit(100000)
H=None
def phi(u): return 2*u+1-(u&1)
def B(n):
    if n%2==0: return n+1
    return phi(B(n//2))
cnt=[0]
def K(u):
    if u is None: return None
    if u&1:
        d=D(u)
        return None if d is None else phi(d)
    return phi(B(u))
def A(n):
    cnt[0]+=1
    if n%2==0: return None
    return K(B(n//2))
def D(n):
    cnt[0]+=1
    if cnt[0]>10**7: raise Exception('budget')
    if n%2==1:
        d=D(n//2)
        return None if d is None else phi(d)
    return K(A(n//2))
if __name__=='__main__':
    for n in range(64):
        cnt[0]=0
        print(n, bin(n), D(n), A(n), B(n))
