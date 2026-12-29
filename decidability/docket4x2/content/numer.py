"""How each visit acts on the tail read as a number.
numer.py SPEC SIDE N LANG: for every left-entered state q, the visit on every tail of up to N
cells (LANG: no00, no000, all): the change in value (binary, near end least significant) and in
rank (the place of the word among the tails of the language in that order), as a distribution,
with the commonest near-end pattern for each change."""
import sys, os, itertools, collections
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','ind'))
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from vis import mach, visit, S
spec, side, N, lang = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
M = mach(spec, side); lent = M[2]
def ok(w):
    s=''.join(map(str,w)).rstrip('0')
    return {'no00':'00' not in s, 'no000':'000' not in s, 'all':True}[lang]
def val(w): return sum(x<<i for i,x in enumerate(w))
allw=[w for l in range(N+6) for w in itertools.product((0,1),repeat=l) if (not w or w[-1]==1) and ok(w)]
vals=sorted(set(val(w) for w in allw)); rk={v:i for i,v in enumerate(vals)}
for q in lent:
    dv=collections.Counter(); dr=collections.Counter(); outs=collections.Counter(); ex={}
    for w in allw:
        if len(w)>N: continue
        r,w2=visit(M,q,w)
        if not isinstance(r,int): outs[r]+=1; continue
        outs[S[r]]+=1
        v0,v1=val(w),val(w2)
        d=v1-v0; dv[d]+=1
        if v1 in rk:
            e=rk[v1]-rk[v0]; dr[(S[r],e)]+=1; ex.setdefault((S[r],e),''.join(map(str,w))+'>'+''.join(map(str,w2)))
        else: dr[(S[r],'out')]+=1; ex.setdefault((S[r],'out'),''.join(map(str,w))+'>'+''.join(map(str,w2)))
    print('== %s visit: outcomes %s'%(S[q],dict(outs)))
    print('   rank change (state, +k): ' + ', '.join('%s%+s:%d'%(a,b,c) if b!='out' else '%s out:%d'%(a,c) for (a,b),c in sorted(dr.items(),key=lambda kv:-kv[1])[:14]))
    print('   examples: ' + '  '.join('%s%s %s'%(a,b,ex[(a,b)]) for (a,b),c in sorted(dr.items(),key=lambda kv:-kv[1])[:8]))
