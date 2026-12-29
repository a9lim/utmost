# excursions of N-runs: from D at y (no-return or start) to the next no-return point; count turns and frontier extension
import random, sys
TR={(0,0):(0,-1,1),(1,0):(1,-1,2),(1,1):(0,1,3),(2,0):(1,-1,1),(2,1):(0,-1,0),(3,0):(1,-1,2),(3,1):(1,1,1)}
from collections import Counter
random.seed(int(sys.argv[1])); L=int(sys.argv[2]); N=int(sys.argv[3])
turnsC=Counter(); ext=Counter(); outc=Counter()
for it in range(N):
    R=[1,1]+[random.randint(0,1) for _ in range(L)]
    PAD=10; tape=[0]*PAD+R+[0]*(L+50); p=PAD; q=3
    # first excursion: from t=0 until head returns to cell PAD (B) or goes below, or reaches far
    F0=max(i for i in range(len(tape)) if tape[i]); turns=0; lastd=None; t=0; F=F0
    res='?'
    while t<100000:
        if p<PAD: res='left-end'; break
        a=TR.get((q,tape[p]))
        if a is None: res='halt'; break
        if t>0 and p==PAD: res='return'; break
        d=a[1]
        if lastd is not None and d!=lastd: turns+=1
        lastd=d
        tape[p]=a[0]; p+=d; q=a[2]; t+=1
        F=max(F,p if tape[p] else F)
        if p>len(tape)-5: res='far'; break
    outc[res]+=1
    if res=='return':
        F1=max(i for i in range(len(tape)) if tape[i])
        turnsC[turns]+=1; ext[F1-F0]+=1
print('outcomes',outc); print('turns',sorted(turnsC.items())[:30]); print('frontier ext',sorted(ext.items()))
