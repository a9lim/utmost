#!/usr/bin/env python3
"""emap.py: the run-level map E on deep frontier visits, checked against the TM.

A state is a list of (r, s) pairs: run 1^r then gap 0^s (s >= 1), followed by the accumulator 1111 0 [0].
E(state) -> ('halt',) | ('closed',) | ('next', state', leftshift)
"""
import sys, random

def E(st):
    n=len(st)
    i=None
    for k in range(n-1,-1,-1):
        if st[k][0]%3!=0: i=k; break
    if i is None: return ('closed',)
    r,s=st[i]
    if r%3==1: return ('halt',)
    j=(r-2)//3
    out=[list(x) for x in st[:i]]
    ext=0
    twos=[]
    # bounced run -> j twos with single gaps; then gap s+1
    if i>0 and out[-1][1]==1:
        out[-1][0]+=4; out[-1][1]=1
        head=[]
    else:
        if i>0: out[-1][1]-=1
        else: ext=1
        head=[[4,1]]
    blk=[[2,1] for _ in range(j)]
    cur=head+blk
    if cur: cur[-1][1]=s+1
    else: out[-1][1]=s+1   # j=0 merge: the merged run's gap is s+1
    out+=cur
    for k in range(i+1,n):
        r2,s2=st[k]; m=r2//3
        b=[[2,1] for _ in range(m)]; b[-1][1]=s2+1
        out+=b
    return ('next',[tuple(x) for x in out],ext)

def tape(st):
    return ''.join('1'*r+'0'*s for r,s in st)+'11110'

def tm_next(st):
    """run the TM from the deep visit to the next deep visit; return parsed state or outcome"""
    from lexcheck import frontier_tapes
    L=tape(st)
    o,res=frontier_tapes(L, cap=10**6)
    # o[0] is the start; need visit index 2 (first-of-pair is 1, second is 2)
    if len(o)<3: return (res,)
    t,ones,head,mn=o[2]
    lo=min(ones)
    s=''.join('1' if i in ones else '0' for i in range(lo,head))
    if not s.endswith('11110'): return ('badtail',s)
    body=s[:-5]
    import re
    rs=[]
    for m in re.finditer(r'(1+)(0+)', body):
        rs.append((len(m.group(1)),len(m.group(2))))
    if ''.join('1'*r+'0'*s for r,s in rs)!=body: return ('badbody',s)
    return ('next',rs,-lo)

if __name__=='__main__':
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    bad=0; tot=0; outc={}
    for trial in range(3000):
        n=random.randint(1,5)
        st=[(random.randint(1,9),random.randint(1,4)) for _ in range(n)]
        a=E(st); b=tm_next(st)
        tot+=1
        ok = (a[0]==b[0]) and (a[0]!='next' or (a[1]==b[1] and a[2]==b[2]))
        outc[a[0]]=outc.get(a[0],0)+1
        if not ok:
            bad+=1
            if bad<10: print('MISMATCH',st,a,b)
    print(tot,bad,outc)
