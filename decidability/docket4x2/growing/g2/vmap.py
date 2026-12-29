import sys, itertools, random, re, collections; sys.path.insert(0,'.')
from tm import *
from rle import rle
M='---1LB_1LC1RD_1RD0LD_1LA0RB'
closed=['B:.*0[0]','C:.*[0]1','D:.*1[1]']; watch=['D:.*10101[0]','B:[0].*']
def split(c):
    q,rest=c.split(':'); l,r=rest.split('['); h,r=r.split(']'); return q,l,h,r
def strip_prefix(w):
    m=re.match(r'110((?:1111110)*)',w)
    if not m: return None,w
    return len(m.group(1))//7, w[m.end():]
def visits(s):
    out=[]
    for ev in run(M,s,10**6,closed,watch):
        if ev[0]=='visit': out.append(ev[2])
        else: out.append(ev[0].upper())
    return out
if __name__=='__main__':
    random.seed(2); seen=collections.Counter()
    pairs=collections.Counter()
    for t in range(4000):
        n=random.randint(5,24)
        w=''.join(random.choice('01') for _ in range(n))
        for s in ['B:[0]'+w, 'D:'+w+'10101[0]']:
            vs=visits(s)
            for a,b in zip(vs,vs[1:]):
                qa,la,ha,ra=split(a)
                if qa!='B': continue
                ka,xa=strip_prefix(ra)
                if ka is None: continue
                if b in('HALT','CLOSED'): pairs[(rle(xa),b)]+=1; continue
                qb,lb,hb,rb=split(b)
                if qb=='B':
                    kb,xb=strip_prefix(rb)
                    if kb is None: pairs[(rle(xa),'B?'+rle(rb))]+=1; continue
                    pairs[(rle(xa),'B k%+d %s'%(kb-ka,rle(xb)))]+=1
                else: pairs[(rle(xa),'D')]+=1
    for (x,y),c in sorted(pairs.items(),key=lambda z:-z[1])[:60]: print(c,'|',x,'->',y)
