# M2 = ---1LB_0RC1RD_1RB0LC_1LA0LD, right-side visits as a recursion.
# A word is a tuple, near cell first; blanks beyond. Particle table (same from above or below):
#  A0 halt, A1 -> write 1, up, B;  B0 -> 0, down, C;  B1 -> 1, down, D;
#  C0 -> 1, down, B;  C1 -> 0, up, C;  D0 -> 1, up, A;  D1 -> 0, up, D.
# V(q, w) = ('H',None) | ('E',None) escape | (r, w') return state r leaving w'.
import sys, itertools
sys.setrecursionlimit(100000)
DOWN = {('B',0):(0,'C'), ('B',1):(1,'D'), ('C',0):(1,'B')}
UP = {('A',1):(1,'B'), ('C',1):(0,'C'), ('D',0):(1,'A'), ('D',1):(0,'D')}
def strip(w):
    w=list(w)
    while w and w[-1]==0: w.pop()
    return tuple(w)
def V(q, w, depth=0, budget=[0]):
    # returns (r, w') or ('H',None) or ('E',None)
    w = strip(w)
    if not w:
        if q in 'BC': return ('E', None)
        c, u = 0, ()
    else:
        c, u = w[0], w[1:]
    while True:
        if q=='A' and c==0: return ('H', None)
        if (q,c) in UP:
            c2, r = UP[(q,c)]
            return (r, strip((c2,)+u))
        c2, q2 = DOWN[(q,c)]
        r, u2 = V(q2, u, depth+1)
        if r in 'HE': return (r, None)
        q, c, u = r, c2, u2
def sim(q, w, fuel=10**6):
    # direct simulation of the machine on the right tail, head at its first cell; returns like V
    T={('A',0):None,('A',1):(1,-1,'B'),('B',0):(0,1,'C'),('B',1):(1,1,'D'),('C',0):(1,1,'B'),('C',1):(0,-1,'C'),('D',0):(1,-1,'A'),('D',1):(0,-1,'D')}
    tape=list(w)+[0]*8; pos=0; steps=0
    while steps<fuel:
        steps+=1
        if pos>=len(tape)-1: tape+=[0]*64
        a=T[(q,tape[pos])]
        if a is None: return ('H',None)
        wr,d,q=a[0],a[1],a[2]; tape[pos]=wr; pos+=d
        if pos<0: return (q, strip(tape))
        # escape: B or C at a cell beyond which all blank
        if q in 'BC' and all(x==0 for x in tape[pos:]): return ('E',None)
    return ('F',None)
if __name__=='__main__':
    N=int(sys.argv[1]) if len(sys.argv)>1 else 12
    bad=0; tot=0
    for n in range(N+1):
        for w in itertools.product((0,1),repeat=n):
            for q in 'BCD':
                a=V(q,w); b=sim(q,w); tot+=1
                if a!=b: bad+=1; print('mismatch',q,w,a,b) if bad<10 else None
    print('checked',tot,'mismatches',bad)
