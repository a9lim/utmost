"""Stack-level model of S2's right half. State at a launch: x (launch cell), P (defect stack,
list of j's, top first; defect j occupies 2j+1 cells: 1 (10)^j nearest first), S (untouched
junk: the original word w from index s on, positions fixed), M (marks, sorted).
Cells of U = P ++ S, nearest first from x-1."""
import sys, itertools, random
from collections import Counter

def cellsP(P):
    out=[]
    for j in P: out += [1]+[1,0]*j
    return out

def to_cell_state(x,P,w,s,M):
    U=cellsP(P)+list(w[s:])
    while U and U[-1]==0: U.pop()
    return x,U,M

def rsweep(x,P,M):
    """right sweep from launch x: flips push defects onto P. returns ('cyc',)|('halt',)|('turn',x,P,M,d,isA,flips)"""
    M=list(M); P=list(P); f=0
    while True:
        if not M: return ('cyc',)
        d=M[0]
        if (d-x)%2==1:
            if len(M)>1 and M[1]==d+1: return ('halt',)
            return ('turn',x,P,M,d,len(M)==1,f)
        P=[(d-x-2)//2]+P; x=d-1; M=M[1:]; f+=1

def lsweep(x,P,w,s,M,d):
    """after a turn at d: mark d -> d+1; left sweep enters P ++ S at x-1 in phase B.
    returns (x',P',s',M',kind,case)"""
    M=sorted([m for m in M if m!=d]+[d+1])
    pos=x-1; ph='beta'; P=list(P); strays=[]
    erased_lead=False   # for D' : the current defect's leading 1 already erased
    while P:
        j=P[0]
        if ph=='beta':
            if j>=1:
                # D-launch at the defect's second cell: pos+0 is its first cell
                c=pos-1
                P=[j-1]+P[1:]
                return c,P,s,sorted(M+strays),'D','stack'
            # pop D_0, no stray
            pos-=1; P=P[1:]; ph='delta'; continue
        else:  # delta at defect with leading 1 at pos
            if j>=1:
                strays.append(pos); pos-=2*j+1; P=P[1:]; ph='beta'; continue
            # j==0: next cell
            if len(P)>1:
                strays.append(pos); pos-=1; P=P[1:]
                # next defect's leading 1 erased: enter it as beta-with-lead-erased: same as beta except position
                # beta on D_j (lead erased): j>=1 -> D-launch at its second cell (pos-1); j==0 -> delta at next (pos-1)
                j2=P[0]
                if j2>=1:
                    c=pos-1; P=[j2-1]+P[1:]
                    return c,P,s,sorted(M+strays),'D','stack'
                pos-=1; P=P[1:]; ph='delta'; continue
            # bottom D_0 in delta: next cell is S[s] (or blank)
            nxt = w[s] if s<len(w) else 0
            if nxt==1:
                strays.append(pos); pos-=2; s+=1; P=[]; ph='delta'
                break
            else:
                # D-launch at pos, the next cell (S[s] or blank) := 1 -> P=[0], S from s+1
                c=pos; P=[0]
                return c,P,(s+1 if s<len(w) else s),sorted(M+strays),'D','C' if s>=len(w) else 'S'
    # now in S at index s, position pos, phase ph ('beta'=B, 'delta'=D)
    while True:
        u = w[s] if s<len(w) else 0
        if ph=='beta':
            if u==1: s+=1; pos-=1; ph='delta'; continue
            # B-launch at pos
            return pos,[],(s+1 if s<len(w) else s),sorted(M+strays),'B','S'
        else:
            if u==0: s+=1; pos-=1; ph='beta'; continue
            u2 = w[s+1] if s+1<len(w) else 0
            if u2==1: strays.append(pos); s+=2; pos-=2; continue
            return pos,[0],(s+2 if s+1<len(w) else len(w)),sorted(M+strays),'D','S'

def exitleft(x,P,w,s,M):
    return (not P) and not any(w[s:]) and M and (M[0]-x)%2==1

def run(L, maxb=100000, trace=False):
    w=[1,0,1]+list(L)
    # initial: A at 0 writes mark 0; left sweep from -1 in phase B into S=w (s=0)
    # emulate: a 'turn' at d=-1 from launch x=0 with P=[], M=[-1]
    x,P,s,M,kind,case=lsweep(0,[],w,0,[-1],-1)
    hist=[(x,P,s,M,kind,case)]
    for b in range(maxb):
        if exitleft(x,P,w,s,M): return 'left',hist
        r=rsweep(x,P,M)
        if r[0]!='turn': return r[0],hist
        _,x2,P2,M2,d,isA,f=r
        x,P,s,M,kind,case=lsweep(x2,P2,w,s,M2,d)
        hist.append((x,P,s,M,kind,case))
    return 'long',hist

if __name__=='__main__':
    import s2c_abs as s2abs
    bad=0; badm=0; cnt=Counter()
    def meas(h,w):
        x,P,s,M,kind,case=h
        return (len(w)-s, len(P)+len(M), len(M))
    def chk(L):
        global bad,badm
        a=s2abs.run(list(L))[0]
        r,hist=run(L)
        if a!=r: bad+=1; print('mismatch',L,a,r) if bad<5 else None
        w=[1,0,1]+list(L)
        for h1,h2 in zip(hist,hist[1:]):
            if not meas(h2,w)<meas(h1,w):
                badm+=1
                if badm<6: print('measure fails',''.join(map(str,L)),h1,h2)
        cnt[r]+=1
    for n in range(15):
        for L in itertools.product([0,1],repeat=n): chk(list(L))
    random.seed(11)
    for t in range(30000):
        n=random.randint(5,80); p=random.random()
        chk([1 if random.random()<p else 0 for _ in range(n)])
    print('outcome mismatches',bad,'measure failures',badm,cnt)
