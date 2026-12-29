"""region.py: track the untouched prefix and the region right of the leftmost modified run, over E-iterations."""
import itertools, sys, random
from collections import Counter
from emap import E

def E2(st, lo):
    """E plus the index of the leftmost run modified (top index in the new list), given lo = number of untouched runs so far."""
    n=len(st); i=None
    for k in range(n-1,-1,-1):
        if st[k][0]%3!=0: i=k; break
    a=E(st)
    if a[0]!='next': return a, None
    st2=a[1]
    if i>0 and st[i-1][1]==1: top=i-1
    else: top=i  # inserted 4 at index i (or i-1 shift?)
    return a, top

runs=Counter(); words=Counter()
random.seed(2)
for trial in range(20000):
    n=random.randint(1,5)
    st=[(random.randint(1,12),random.randint(1,4)) for _ in range(n)]
    untouched=len(st)
    steps=0
    while steps<2000:
        a,top=E2(st,untouched)
        if a[0]!='next': break
        st=a[1]; steps+=1
        # untouched prefix: runs strictly left of min(top) so far (indices shift only right of top)
        untouched=min(untouched, top)
        reg=st[untouched+1:]
        for r,s in reg: runs[(r, 1 if s==1 else 2)]+=1
print(sorted(runs.items()))
