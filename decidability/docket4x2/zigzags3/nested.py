"""Find a clean-state case-(i) break whose turn cell is right of the previous break's."""
from t22 import *
from breaks import toks, show_clean
import sys
rng=random.Random(int(sys.argv[1])); n=int(sys.argv[2]); N=int(sys.argv[3])
found=0
for t in range(N):
    L,R=rand_phase(n,rng)
    b=split(L)
    if b is None: continue
    tail=L[b:]; hist=[]; last=None; grown=False
    w,h=absw(L,R,b); E0=None
    for c in range(3000):
        hist.append(show_clean(L,R,c)+(' clean' if trim(R)==[0,1] else ''))
        tk,end,i=toks(L)
        bb=split(L); w,h=absw(L,R,bb)
        if trim(R)==[0,1] and end=='turn' and 'e' in tk and tk.index('e')>=0:
            ie=[j for j,x in enumerate(tk) if x=='e']
            if ie[-1]>=1:
                p=h-1-i
                if last is not None and p>last and found<int(sys.argv[4]):
                    found+=1
                    print('\n'.join(hist[-40:])); print('=====')
                last=p
        m=cycle(L,R)
        if m[0]=='halt': break
        L,R=m[1],m[2]
        bb=split(L)
        if bb is None or len(L)-bb!=len(tail): break
    if found>=int(sys.argv[4]): break
