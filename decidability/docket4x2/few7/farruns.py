#!/usr/bin/env python3
"""farruns.py r K P J > table: reads a half-tape from its far end. Keeps the first r runs
(after the blank prefix) with lengths exact below K, then K + (len-K) mod P, and once more runs
come, the last J cells. State 0 = blank."""
import sys
r,K,P,J=map(int,sys.argv[1:5])
def cap(l): return l if l<K else K+(l-K)%P
def step(s,x):
    if s==('blank',):
        return s if x==0 else ('pre',((1,1),))
    if s[0]=='pre':
        runs=list(s[1])
        sym,l=runs[-1]
        if x==sym:
            runs[-1]=(sym,cap(l+1)); return ('pre',tuple(runs))
        if len(runs)<r:
            runs.append((x,1)); return ('pre',tuple(runs))
        return ('deep',tuple(runs),(x,))
    _,runs,w=s
    return ('deep',runs,(w+(x,))[-J:])
idx={('blank',):0}; order=[('blank',)]; tab=[]
i=0
while i<len(order):
    s=order[i]; row=[]
    for x in (0,1):
        t=step(s,x)
        if t not in idx: idx[t]=len(order); order.append(t)
        row.append(idx[t])
    tab.append(row); i+=1
for a,b in tab: print(a,b)
print(len(tab),file=sys.stderr)
