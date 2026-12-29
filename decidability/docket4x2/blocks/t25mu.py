# T25: the growth lemma and the frontier measure (section 8 of 4x2-block-bouncers.md).
#   A l = cells up to the last 1, plus adjacent 1 1 pairs;  e l = [strip01 l starts 0 0 0 1]
#   growth:  A (tr l) + e (tr l) <= A l + e l + 4            for every l that does not halt
#   measure: mu J = 3 A J + bonus J, bonus: 1.. 6, 0000.. 0, 0001 then 0 or blank 4, 00011.. 5
#   mu (strip01 (tr J)) < mu J  for every J = strip01 J that does not halt, unless strip01 (tr J) = []
import sys, itertools, collections
sys.path.insert(0,'.')
from t25tr import tr, norm
def strip01(L):
    L=list(L)
    while L[:2]==[0,1]: L=L[2:]
    return tuple(L)
def n11(L): return sum(1 for i in range(len(L)-1) if L[i]==1 and L[i+1]==1)
def A(L): L=norm(L); return len(L)+n11(L)
def e(L): return 1 if list(strip01(norm(L)))[:4]==[0,0,0,1] else 0
def bonus(J):
    J=list(norm(J))+[0]*6
    if J[0]==1: return 6
    if J[:4]==[0,0,0,1]: return 5 if J[4]==1 else 4
    return 0
mu=lambda J: 3*A(J)+bonus(J)
N=int(sys.argv[1])
g=collections.Counter(); bad=0; tot=0; mbad=0; mtot=0; slack=collections.Counter()
for n in range(N+1):
    for L in itertools.product([0,1],repeat=n):
        if n and L[-1]==0: continue
        t=tr(L)
        if t is None: continue
        tot+=1
        d=A(t)+e(t)-A(L)-e(L); g[d]+=1
        if d>4: bad+=1
        if strip01(L)==tuple(L) and L:
            J2=strip01(t)
            if J2==(): continue
            mtot+=1; slack[mu(L)-mu(J2)]+=1
            if not mu(J2)<mu(L): mbad+=1; print('MU FAIL',L,J2)
print('growth: words',tot,'dF dist',sorted(g.items()),'violations',bad)
print('measure: J',mtot,'violations',mbad,'slack dist',sorted(slack.items())[:6])
