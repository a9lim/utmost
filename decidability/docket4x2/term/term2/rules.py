#!/usr/bin/env python3
"""rules.py MACHINE SIDE STATE CTX L: visit-to-visit pairs w -> w', split as p u -> p' u with u the
longest common far-end suffix (cells the run left alone, as far as the final tape shows), then the
prefix pair run-length encoded with runs >= 2 squashed to x+ (a shape). Prints shape counts."""
import sys, re, collections
from itertools import product
from vmap import parse, run_visit

def rle(s):
    out=[]
    for m in re.finditer(r'0+|1+', s):
        r=m.group(0); out.append(r[0]+('+' if len(r)>=2 else ''))
    return ' '.join(out)

spec, side, st, ctx, L = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5])
tm=parse(spec); q0=ord(st)-65
shapes=collections.Counter(); ex={}
outs=collections.Counter()
for n in range(L+1):
    for u in product('01',repeat=n):
        u=''.join(u)
        if n and u[-1]=='0': continue
        w=ctx+u
        r,t=run_visit(tm,side,q0,ctx,w,3000)
        if r in ('HALT','OUT'):
            outs[r]+=1; continue
        outs['visit']+=1
        # common suffix (far end = end of string), pad with zeros
        a,b=w,r
        k=0
        while k<min(len(a),len(b)) and a[len(a)-1-k]==b[len(b)-1-k]: k+=1
        p,pp=a[:len(a)-k],b[:len(b)-k]
        key=rle(p)+'  ->  '+rle(pp)
        shapes[key]+=1; ex.setdefault(key,(w,r,t))
print(outs)
for k,v in shapes.most_common(40): print(v, '\t', k, '\t e.g.', ex[k])
print(len(shapes),'shapes')
