from fm import *
import random
CORE=[int(c) for c in '11111100000001000100111']
TT=[0,0,1,0,0]
g=[[0,0]+[1]*7+[0,0],[0,0]+[1]*5+[0],[0,0,1,1,1,0,0,0,0,0],[0,0,1,0,0,0,1,1,1,1,0,0],[0,0,1,0,0,0,1,1,0],[0,0,1]+[0]*8]
# CORE frontier phases
CF=[CORE]; w=list(CORE)
for j in range(10):
    r=dv(w); w=r[1]
    CF.append(w)
S=lambda w:''.join(map(str,w))
for j,c in enumerate(CF): print(j, S(c))
import re
blocks=[S(TT)]+[S(x) for x in g]
pat=re.compile('^[01]*(' + '|'.join(S(c) for c in CF[:10]) + ')(' + '|'.join(blocks) + ')*$')
random.seed(11)
bad=0; tot=0
for it in range(3000):
    u=[random.randint(0,1) for _ in range(random.randint(0,8))]
    j=random.randint(0,9)
    Sb=[]
    for k in range(random.randint(0,5)):
        Sb+= (TT if random.random()<0.4 else random.choice(g))
    w=u+CF[j]+Sb
    assert pat.match(S(w))
    r=dv(w)
    tot+=1
    if r[0]!='V' or not pat.match(S(r[1])): bad+=1; print('BAD',S(u),j,S(Sb),r[0])
print(tot,bad)
