import itertools, collections
from m2 import visit, S
for n in (8,12,14):
    c=collections.Counter(); mx=0; mxg=0
    for w in itertools.product((0,1),repeat=n):
        for q in (1,2):
            r,o,mp,st=visit(q,w,fuel=200000)
            c[(S[q],r if r in 'HF' else 'ret')]+=1
            if r!='F': mx=max(mx,st)
            if o is not None: mxg=max(mxg,len(o)-n)
    print(n,dict(c),'max steps (non-escape)',mx,'max growth',mxg)
