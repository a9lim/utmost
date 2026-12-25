"""Trace Rogozhin's UTM(4,6) on a tiny T2 tag system. Symbols renamed to single chars:
0 -> '0' (blank), 1 -> '1', b -> 'b', b< -> '<', b> -> '>', c -> 'c'. States 1..4 -> P,Q,R,S."""
from tm import TM, Run
T = TM.parse("PQRS", "01blrc", """
P: 1>lLP b>rRP r>bLP l>0RP 0>lLP c>0RS
Q: 1>0RQ b>rLR r>lRQ l>rLQ 0>1LQ c>bRQ
R: 1>1RR b>lRS r>bRR l>-   0>cRP c>1RP
S: 1>0RS b>cLQ r>lRS l>-   0>cLQ c>bRS
""", '0')
def lengths(prods):
    n=[1]
    for p in prods[:-1]:
        n.append(n[-1]+2*len(p))
    return n
def program(prods):
    N=lengths(prods); n=len(prods)-1
    out=['l','b']
    for i in reversed(range(n)):
        w=prods[i]
        out+=['b','1','b']
        for a in reversed(w[2:]):
            out+=['1']*N[a]+['b','b']
        out+=['1']*N[n-1]+['b','b']+['1']*(N[n-1]-N[i])
    out.append('b')
    return out
def data(prods, word):
    N=lengths(prods); out=[]
    for i,a in enumerate(word):
        if i: out.append('c')
        out+=['1']*N[a]
    return out
import sys
prods=[[1,1,2],[1,1],None]
word=[0,1,0,1]
print('N',lengths(prods))
P=program(prods); D=data(prods,word)
print('program',''.join(P)); print('data',''.join(D))
r=Run(T,P+D,len(P),'P')
last=None; 
def rle(s):
    out='';i=0
    while i<len(s):
        j=i
        while j<len(s) and s[j]==s[i]: j+=1
        out+=s[i]+(str(j-i) if j-i>1 else '')+' '
        i=j
    return out
mode=sys.argv[1] if len(sys.argv)>1 else 'state'
prev=(r.state,None)
for _ in range(200000):
    key=(r.state,r.get(r.head))
    st=r.state
    if not r.step():
        print('HALT',r.steps,key,r.show()); break
    if mode=='state' and r.state!=st:
        print(r.steps, st,'->',r.state, 'on',key[1], r.show())
print(r.uses)
