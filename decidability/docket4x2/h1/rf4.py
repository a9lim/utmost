import sys, random, collections
from h1lib import mstep, blocks
def tape(T):
    ks=[i for i,v in T.items() if v]; return ''.join(str(T.get(i,0)) for i in range(min(ks),max(ks)+1))
def feats(s):
    z00=sum(1 for i in range(len(s)-1) if s[i:i+2]=='00')
    o=sum(1 for zz,oo in blocks(s) if oo%2)
    nz=s.count('0'); nr=len(blocks(s))
    return dict(z00=z00,odd1=o,zo=z00+o,nz=nz,runs=nr)
random.seed(int(sys.argv[1])); st=collections.Counter()
for t in range(int(sys.argv[2])):
    L=int(sys.argv[3]); bits=[1]+[random.randint(0,1) for _ in range(L)]+[0]
    T={i:bits[i] for i in range(L+2)}; p=L+1
    fs=[]; n=0
    while n<10**5:
        ks=[i for i,v in T.items() if v]
        if p<min(ks): break
        if p+1>max(ks) and T.get(p,0)==0: fs.append(feats(tape(T)))
        p=mstep(T,p); n+=1
        if p is None: break
    for a,b in zip(fs,fs[1:]):
        for k in a: st[(k,'<' if b[k]<a[k] else '=' if b[k]==a[k] else '>')]+=1
for k in sorted(st): print(k,st[k])
