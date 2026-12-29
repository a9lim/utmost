import sys, collections
sys.setrecursionlimit(100000)
from functools import lru_cache
@lru_cache(None)
def g(k,last):
    if k==0: return 1
    return g(k-1,1)+(g(k-1,0) if last==1 else 0)
def room(w):
    # w near-first list, far cell 1 (or empty). count no-00 words of same length, far cell 1, greater than w
    n=len(w)
    if n==0: return 0
    s=w[::-1]  # MSB first, s[0]=1
    cnt=0; prev=1
    for i in range(1,n):
        b=s[i]
        if b==0:
            # put 1 here instead: completions after position i with last=1
            cnt+=g(n-1-i,1)
        if b==0 and prev==0: break
        prev=b
    return cnt
# call graph edges via exact recursion with words
def phi(u): return [1-(u[0] if u else 0)]+u
def strip(u):
    u=list(u)
    while u and u[-1]==0: u.pop()
    return u
edges=[]
def B(w):
    w=strip(w)
    if not w or w[0]==0: return strip([1]+w[1:])
    r=B(w[1:]); edges.append((('B',tuple(w)),('B',tuple(strip(w[1:])))))
    return phi(r)
def K(u, parent):
    if u is None: return None
    if u and u[0]==1:
        edges.append((parent,('D',tuple(u)))); d=D(u)
        return None if d is None else phi(d)
    edges.append((parent,('B',tuple(u))))
    return phi(B(u))
def A(w):
    w=strip(w)
    if not w or w[0]==0: return None
    edges.append((('A',tuple(w)),('B',tuple(strip(w[1:])))))
    return K(B(w[1:]),('A',tuple(w)))
def D(w):
    w=strip(w)
    if not w: return None
    if w[0]==1:
        edges.append((('D',tuple(w)),('D',tuple(strip(w[1:])))))
        d=D(w[1:]); return None if d is None else phi(d)
    edges.append((('D',tuple(w)),('A',tuple(strip(w[1:])))))
    return K(A(w[1:]),('D',tuple(w)))
if __name__=='__main__':
    L=int(sys.argv[1])
    for n in range(1<<(L-1),1<<L):
        s=bin(n)[2:]
        if '00' in s: continue
        w=[int(c) for c in s[::-1]]
        D(w); A(w)
    st=collections.Counter(); ex={}
    for (X,w),(Y,w2) in set(edges):
        if X=='B' or Y=='B': continue
        r1,r2=room(list(w)),room(list(w2))
        key=(X,Y,'dec' if r2<r1 else 'eq' if r2==r1 else 'inc')
        st[key]+=1; ex.setdefault(key,(w,w2,r1,r2))
    for k in sorted(st): print(k,st[k],ex[k] if k[2]!='dec' else '')
