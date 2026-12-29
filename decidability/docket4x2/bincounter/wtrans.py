#!/usr/bin/env python3
"""wtrans.py N: over all D:L[0] with |L| <= N, collect W+g0 (parsed) at deep frontier visits (tail 11110)
and the overflow transitions between consecutive distinct W's."""
import sys, itertools, collections
from lexcheck import frontier_tapes
from parse import parse
def tapestr(ones, head):
    lo=min(ones) if ones else head
    return ''.join('1' if i in ones else '0' for i in range(lo, head))
N=int(sys.argv[1]); K=int(sys.argv[2]) if len(sys.argv)>2 else 14
trans=collections.Counter(); unparsed_after=collections.Counter(); firstparse=collections.Counter()
for n in range(N+1):
    for bits in itertools.product('01',repeat=n):
        L=''.join(bits)
        o,r=frontier_tapes(L)
        prev=None; seen_parse=False; idx=0
        for (t,ones,head,mn) in o:
            idx+=1
            s=tapestr(ones,head); p=parse(s)
            if p is None:
                if seen_parse: unparsed_after[s[-20:]]+=1
                continue
            W,g0,d,g,tail=p
            if tail!='11110': continue
            if not seen_parse: firstparse[idx]+=1
            seen_parse=True
            cur=((W+'0'*g0)[-K:], len(d))
            if prev is not None and (prev[0]!=cur[0] or prev[1]!=cur[1]):
                trans[(prev[0], cur[0], cur[1]-prev[1])]+=1
            prev=cur
        if prev is not None:
            trans[(prev[0], r, 0)]+=1
print('first parse at visit #', sorted(firstparse.items()))
print('unparsed after parse:', len(unparsed_after), unparsed_after.most_common(5))
for k,v in sorted(trans.items(), key=lambda kv:-kv[1])[:80]: print(v, k)
print(len(trans))
