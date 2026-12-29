# T16 0LB---_1RC0LC_0RD0RA_1LA1RB macro model (hand-derived), checked against the machine.
# Q L Y : D on a 0 with 0 :: L to its left (nearest first) and Y to its right.
# Left sweep: L = P ++ 0 :: L3, P in (1^+ 0)* maximal  ->  Dr (0::1::L3) (1 :: rev P ++ Y)
# Right pass Dr (0::P0) w reads tokens 11->10, 100->110, 1010->1110, 1011 halt, 0 turn.
import sys, random
sys.path.insert(0, __import__('os').path.dirname(__file__))
from sim import parse
M='0LB---_1RC0LC_0RD0RA_1LA1RB'
T=parse(M)
def h(l): return l[0] if l else 0
def t(l): return l[1:]
def sweep(L):
    """split L = P ++ 0 :: L3; return (P, L3)"""
    P=[]; l=L
    while True:
        if h(l)==0: return P, t(l)
        # run of 1s then a 0
        k=0
        while h(l)==1: k+=1; l=t(l)
        # now h(l)==0 (or blank): this 0 ends the run
        P+= [1]*k+[0]; l=t(l)
def rp(P0,w):
    """D on first cell of w with 0::P0 behind. returns ('Q',P,Y) or ('halt',)"""
    P=P0
    while True:
        a=h(w)
        if a==0: return ('Q',P,t(w))
        b=h(t(w))
        if b==1: P=[1,0]+P; w=t(t(w)); continue
        c=h(t(t(w)))
        if c==0: P=[1,1,0]+P; w=t(t(t(w))); continue
        d=h(t(t(t(w))))
        if d==0: P=[1,1,1,0]+P; w=t(t(t(t(w)))); continue
        return ('halt',)
def bounce(L,Y):
    P,L3=sweep(L)
    return rp([1]+L3, [1]+P[::-1]+Y)
def strip(l):
    l=list(l)
    while l and l[-1]==0: l.pop()
    return l
def cfg_Q(L,Y):
    # D (state 3) on a 0; left list 0::L ; right Y
    return (3, strip([0]+L), 0, strip(Y))
def simulate_to(L,Y,target,fuel=200000):
    # tape as dict
    tape={}; pos=0
    left=[0]+L
    for i,x in enumerate(left): tape[-1-i]=x
    tape[0]=0
    for i,x in enumerate(Y): tape[1+i]=x
    q=3
    for step in range(fuel):
        s=tape.get(pos,0)
        if target is not None and q==target[0] and s==target[2]:
            lo=min(tape) if tape else 0; hi=max(tape) if tape else 0
            lf=strip([tape.get(pos-1-i,0) for i in range(pos-lo)])
            rt=strip([tape.get(pos+1+i,0) for i in range(hi-pos)])
            if (lf,rt)==(target[1],target[3]): return 'hit',step
        a=T[q,s]
        if a is None: return 'halt',step
        w,d,n=a; tape[pos]=w; pos+=d; q=n
    return 'fuel',fuel
if __name__=='__main__':
    random.seed(1); bad=0; n=0
    for trial in range(20000):
        L=[random.randint(0,1) for _ in range(random.randint(0,14))]
        Y=[random.randint(0,1) for _ in range(random.randint(0,10))]
        r=bounce(L,Y)
        if r[0]=='halt':
            res=simulate_to(L,Y,None,5000)
            ok = res[0]=='halt'
        else:
            res=simulate_to(L,Y,cfg_Q(r[1],r[2]))
            ok = res[0]=='hit'
        n+=1
        if not ok:
            bad+=1
            if bad<10: print('MISMATCH',L,Y,r,res)
    print(n,'checked',bad,'bad')
