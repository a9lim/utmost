import sys, os
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'lam.py')).read().split("for name,f in [('lam")[0])
def strip1(w):
    k=0
    while k<len(w) and w[k]==1: k+=1
    return w[k:],k
def valn(w): return sum(x<<i for i,x in enumerate(w))
def f(q,w):
    w=trim(w)
    if S[q]=='D': u,k=strip1(w); return (valn(u),k)
    return (valn(w),0)
bad=[e for e in E if S[e[3]]!='B' and S[e[0]]!='B' and e[1] and not f(e[3],e[4])<f(e[0],e[1])]
for e in bad:
    p=''.join(map(str,e[1]))[::-1]; c=''.join(map(str,trim(e[4])))[::-1]
    print('%s:%28s (%d) -> %s:%28s (%d)  sub #%d'%(S[e[0]],p,len(p),S[e[3]],c,len(c),e[2]))
from vis import visit
hal=0
for e in bad:
    r,_=visit(M,e[3],tuple(trim(e[4])))
    hal+= (r=='H')
print('children that halt: %d of %d'%(hal,len(bad)))
for e in bad:
    r,w2=visit(M,e[3],tuple(trim(e[4])))
    if r!='H':
        print('returns:', S[e[0]], ''.join(map(str,e[1]))[::-1], '->', S[e[3]], ''.join(map(str,trim(e[4])))[::-1], '=>', S[r], ''.join(map(str,w2))[::-1])
        sv,_=subs(e[3],tuple(trim(e[4])))
        for q2,w3 in sv: 
            r3,_=visit(M,q2,w3); print('   sub', S[q2], ''.join(map(str,trim(w3)))[::-1], r3 if not isinstance(r3,int) else S[r3])
