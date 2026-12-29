"""Collect visit pairs of #34 where the 00-count stays; classify by front movement."""
import sys, itertools, collections, random, pickle
from vis import *
from front import fo_end
def c00(w): return sum(1 for i in range(len(w)-1) if w[i:i+2]=='00')
def allpairs(N):
    P=[]
    for n in range(N+1):
      for bits in itertools.product('01',repeat=n):
        w='110'+''.join(bits)
        if n and w.endswith('0'): continue
        r=nextvisit(w)
        if r[0]!='V': continue
        P.append((w,r[1]))
    return P
if __name__=='__main__':
    P=allpairs(int(sys.argv[1]))
    pickle.dump(P,open('pairs%s.pkl'%sys.argv[1],'wb'))
    same=[(a,b) for a,b in P if c00(a)==c00(b)]
    up=[(a,b) for a,b in P if c00(b)>c00(a)]
    print(len(P),'pairs',len(same),'keep 00',len(up),'raise 00')
    cnt=collections.Counter()
    for a,b in same:
        ra=runs(a); p=next((i for i,r in enumerate(ra) if r%2),None)
        cnt[('m=%d'%ra[p] if ra[p]<=1 else 'm>=3', 'zone00' if 0 in ra[1:p] else 'clean')]+=1
    print(cnt)
