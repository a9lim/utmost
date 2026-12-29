#!/usr/bin/env python3
"""wtrans2.py N K: overflow transitions of the W-tail (last K cells of W+g0), indexed by overflow number."""
import sys, itertools, collections
from lexcheck import frontier_tapes
from parse import parse
def tapestr(ones, head):
    lo=min(ones) if ones else head
    return ''.join('1' if i in ones else '0' for i in range(lo, head))
N=int(sys.argv[1]); K=int(sys.argv[2])
byk=collections.defaultdict(collections.Counter); maxov=collections.Counter()
for n in range(N+1):
    for bits in itertools.product('01',repeat=n):
        L=''.join(bits)
        o,r=frontier_tapes(L)
        seq=[]
        for (t,ones,head,mn) in o:
            s=tapestr(ones,head); p=parse(s)
            if p is None: continue
            W,g0,d,g,tail=p
            if tail!='11110': continue
            cur=(W+'0'*g0, len(d))
            if not seq or seq[-1]!=cur: seq.append(cur)
        maxov[len(seq)]+=1
        for i in range(1,len(seq)):
            a=seq[i-1]; b=seq[i]
            # header tail relative: strip common prefix
            A=a[0]; B=b[0]
            c=0
            while c<min(len(A),len(B)) and A[c]==B[c]: c+=1
            byk[min(i,4)][(A[max(0,c-3):], B[max(0,c-3):], b[1]-a[1])]+=1
        if seq: byk['end'][(seq[-1][0][-K:], r)]+=1
print(sorted(maxov.items()))
for k in [1,2,3,4,'end']:
    print('== overflow', k, len(byk[k]))
    for kv in byk[k].most_common(25): print(kv)
