# Phi on words X (the right pass after its first token, left junk gone)
import sys, itertools, collections
def strip(l):
    l=list(l)
    while l and l[-1]==0: l.pop()
    return l
def h(l,i): return l[i] if i<len(l) else 0
PHI={(1,1):[0,1],(1,0,0):[0,1,1],(1,0,1,0):[0,1,1,1]}
def parse(X):
    """tokens and Y' or None (halt)"""
    i=0; toks=[]
    while True:
        if h(X,i)==0: return toks, strip(X[i+1:])
        if h(X,i+1)==1: toks.append((1,1)); i+=2; continue
        if h(X,i+2)==0: toks.append((1,0,0)); i+=3; continue
        if h(X,i+3)==0: toks.append((1,0,1,0)); i+=4; continue
        return None
def Phi(X):
    p=parse(X)
    if p is None: return None
    toks,Y=p
    out=[1,1,1]
    for t in toks: out+=PHI[t]
    return strip(out+Y)
C=[1,1,1,0,1,0]
def stripC(X):
    X=strip(X); k=0
    while X[:6]==C and len(X)>=6: X=X[6:]; k+=1
    # careful: C followed by blank: X == C exactly handled above since len>=6
    return X,k
BASE=[[],[1,1,1],[1,1]]
if __name__=='__main__':
    N=int(sys.argv[1])
    # check Phi(C ++ R) = C ++ Phi(R)
    bad=0
    for n in range(N+1):
        for R in itertools.product([0,1],repeat=n):
            R=list(R); a=Phi(C+R); b=Phi(R)
            if (a is None)!=(b is None) or (a is not None and strip(a)!=strip(C+b)): bad+=1
    print('rides check bad =',bad)
    lens=collections.Counter(); ex=[]
    for n in range(N+1):
        for R in itertools.product([0,1],repeat=n):
            R,_=stripC(list(R))
            if R!=strip(R): continue
            X=R; i=0
            while True:
                if X in BASE: lens['base',i]+=1; break
                Y=Phi(X)
                if Y is None: lens['halt',i]+=1; break
                X,_=stripC(Y); i+=1
                if i>200: lens['long']+=1; ex.append(R); break
    print(sorted(lens.items()))
    print(ex[:5])
