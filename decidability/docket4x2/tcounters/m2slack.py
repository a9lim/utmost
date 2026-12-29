import sys, itertools, functools, random, collections
from m2F import F, strip
from m2depth import depth
from m2mutest import gen
sys.setrecursionlimit(100000)
def sig(w): w=strip(w); return len(w)-2*depth(w)-1
st=collections.Counter(); ex={}
def look(y):
    y=strip(y)
    if not y: return
    T,v=F(y)
    if T!='A': return
    u=strip(v[2:]); L=len(v)-len(y)-2
    a=sig(u)-L; b=sig(u)-sig(y)-L
    st[('sig(u)-L',a)]+=1; st[('sig(u)-sig(y)-L',b)]+=1
    if L>=1: st[('L>=1: sig(u)-sig(y)-L',b)]+=1
    for key in [('sig(u)-L',a),('L>=1: sig(u)-sig(y)-L',b)]:
        if key not in ex: ex[key]=(''.join('1' if c else '.' for c in y),L)
for n in range(1,int(sys.argv[1]) if len(sys.argv)>1 else 17):
    for y in itertools.product((0,1),repeat=n):
        if y[-1]: look(y)
for k in sorted(st): print(k,st[k])
for k in sorted(ex):
    if k[1]<=0: print(k,ex[k])
