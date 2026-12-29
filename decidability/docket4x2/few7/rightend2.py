# exact pass from the visit word (1, k, ...) with the first m cells after the k-gap's far 1 explicit
# and the rest arbitrary (head re-enters the explicit window from the left in D or B).
import sys, itertools
from collections import Counter
TR={(0,0):(0,-1,1),(1,0):(1,-1,2),(1,1):(0,1,3),(2,0):(1,-1,1),(2,1):(0,-1,0),(3,0):(1,-1,2),(3,1):(1,1,1)}
def explore(cells, pos, q, cap=80):
    start=(tuple(cells),pos,q)
    seen={start}; stack=[start]; ev=Counter()
    while stack:
        cells,pos,q=stack.pop()
        if pos=='out':
            for q0 in (3,1):
                s=(cells,0,q0)
                if s not in seen: seen.add(s); stack.append(s)
            continue
        cells=list(cells)
        if pos>=len(cells): cells.append(0)
        R=max(i for i,c in enumerate(cells) if c)
        x=cells[pos]; a=TR.get((q,x))
        if a is None: ev['halt']+=1; continue
        if q==3 and pos==R:
            near=tuple(cells[R-i] if R-i>=0 else 9 for i in range(6)); ev[near]+=1; continue
        cells[pos]=a[0]; np=pos+a[1]
        if len(cells)>cap: ev['cap']+=1; continue
        s=(tuple(cells),'out' if np<0 else np,a[2])
        if s not in seen: seen.add(s); stack.append(s)
    return ev
k=int(sys.argv[1]); m=int(sys.argv[2])
tot=Counter(); bad=[]
for xs in itertools.product([0,1],repeat=m):
    # tape, left to right: xs reversed (deep..near), 1 (far end of k-gap), 0^k, 1, 0, 1, head B on blank
    left=list(reversed(xs))+[1]+[0]*k+[1,0,1]
    cells=left+[0]
    ev=explore(cells, len(left), 1)
    for e in ev:
        tot[e]+=1
        if e not in ('halt','cap') and e[3:6]==(0,0,0): bad.append((xs,e))
        if k==1 and e==(1,0,1,0,1,0): bad.append((xs,e))
print(dict(tot)); print('bad',len(bad), bad[:6])
