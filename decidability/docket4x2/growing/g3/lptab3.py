import sys, random, collections
from lptok import lp
from vis import word, runs, M34, M28
from lptab2 import rl, split
random.seed(int(sys.argv[1]))
lq=collections.defaultdict(collections.Counter)
ex=collections.defaultdict(list)
for t in range(8000):
    rs=[2]+[random.choice([0,0,1,2,2,3,4,5,6,7,8,10]) for _ in range(random.randint(1,10))]
    while rs[-1]==0: rs.pop()
    toks,arr,out=lp(word(rs))
    if toks is None or not arr: continue
    for (k1,s1,r1),(k2,s2,r2) in zip(arr,arr[1:]):
        if k1=='turn': continue
        j=toks[k1]; ra=rl(r1); rb=rl(r2); Q,P=split(ra,rb)
        lq[(s1,min(j,4))][len(Q)]+=1
        if len(Q)>=3 and len(ex[(s1,min(j,4))])<6: ex[(s1,min(j,4))].append((j,ra[:6],s2,rb[:7]))
for k in sorted(lq): print(k, sorted(lq[k].items()))
for k in sorted(ex):
    print(k)
    for e in ex[k]: print('   ',e)
