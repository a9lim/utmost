import sys, pickle, collections
from vis import runs
from pairs import c00
P=pickle.load(open(sys.argv[1],'rb'))
same=[(a,b) for a,b in P if c00(a)==c00(b)]
def prefix(rs):
    k=0
    while 1+k<len(rs) and rs[1+k]==6: k+=1
    return k
cnt=collections.Counter(); ex=collections.defaultdict(list)
for a,b in same:
    ra,rb=runs(a),runs(b)
    p=next((i for i,r in enumerate(ra) if r%2),None)
    m=ra[p]
    key=('m1' if m==1 else 'm3+', 'dk=%d'%(prefix(rb)-prefix(ra)))
    cnt[key]+=1
    if len(ex[key])<8: ex[key].append((ra,rb))
for k in sorted(cnt): print(k,cnt[k]); print('   ',ex[k])
