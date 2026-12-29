# T17: for each growing Y, run with S unknown until S is read / halt / fuel.  Classify by the
# number of growths before S is read.  Cases with >= 2 growths that later read S are what would
# break (G').
import sys
from gen17 import gen, grows, T
from adv import cells
def run(Y, fuel):
    c = cells(list(Y)); t = {i: v for i, v in enumerate(c)}; t[-1]=0; t[-2]=0
    hi = len(c)-1; pos=0; q=2; g=0
    for s in range(fuel):
        if pos < -2: return ('S', g, s)
        x = t.get(pos,0); a = T[(q,x)]
        if a is None: return ('halt', g, s)
        w,d,q2 = a; t[pos]=w; pos+=d; q=q2
        if pos>hi:
            hi=pos
            if q==0: g+=1
    return ('fuel', g, s)
from collections import Counter
MAXC=int(sys.argv[1]); F=int(sys.argv[2])
cnt=Counter(); worst=[]
for Y in gen(MAXC):
    if not grows(Y): continue
    r=run(Y,F); key=(r[0], min(r[1],3)); cnt[key]+=1
    if r[0] in ('S','halt') and r[1]>=2: worst.append((Y,r))
print(sorted(cnt.items())); print('S/halt after >=2 growths:', worst[:10], len(worst))
