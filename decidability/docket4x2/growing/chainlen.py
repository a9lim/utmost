"""chainlen.py MACHINE STATE SIDE CLOSED N [SUFFIX]: visit-chain lengths over every word of up to
N free cells plus SUFFIX at the head end (4x2-growing.md §10), with vmap.py's visit and closed
tests. Prints the histogram of visits before halting (H), closing (C) or no visit in 200,000 steps (T)."""
import os, sys, itertools, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vmap import parse, nxt
import vmap
M=sys.argv[1]; q=ord(sys.argv[2])-65; side=sys.argv[3]
vmap.CLOSED_G.update({ord(t[0])-65:t[1] for t in sys.argv[4].split(',')})
N=int(sys.argv[5]); suffix=sys.argv[6] if len(sys.argv)>6 else ''
T=parse(M)
hist=collections.Counter(); ends=collections.Counter(); worst=(0,'')
for L in range(0,N+1):
  for bits in itertools.product('01',repeat=L):
    w=''.join(bits)
    w = (w+suffix) if side=='R' else (suffix+w)
    if not w: continue
    if side=='R' and w[0]!='1': continue
    if side=='L' and w[-1]!='1': continue
    n=0; cur=w; steps=0
    while True:
        r,s=nxt(T,q,side,cur); steps+=s
        if r in ('H','C','T') or r=='': ends[r or 'blank']+=1; break
        n+=1; cur=r
        if n>50: ends['long']+=1; break
    hist[n]+=1
    if n>worst[0]: worst=(n,w)
print('visits', dict(sorted(hist.items())), 'ends', dict(ends), 'worst', worst)
