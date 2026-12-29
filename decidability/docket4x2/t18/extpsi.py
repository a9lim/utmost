import itertools, collections, re, sys
from extev import events
def runs_pos(cc):
    o=[i for i in cc if cc[i]]; m=min(o); r=max(o)
    out=[]; i=m
    while i<=r:
        v=cc.get(i,0); j=i
        while j<=r and cc.get(j,0)==v: j+=1
        out.append((v,j-i,i)); i=j
    return out,m,r
def psi(rp): return sum(n-1 for v,n,i in rp if v==0)+sum(1 for v,n,i in rp if v==1 and n==1)
def junk(rp,r):
    # first junk beyond the leading run (a1 at m) and its z1
    for k,(v,n,i) in enumerate(rp):
        if k==0: continue
        if (v==0 and n>=2) or (v==1 and n==1): return i
    return r+1
if __name__=="__main__":
    st=collections.Counter(); ex={}
    Lmax=int(sys.argv[1])
    for L in range(1,Lmax+1):
      for bits in itertools.product([0,1],repeat=L):
        if bits[0]==0 or bits[-1]==0: continue
        c={i:b for i,b in enumerate(bits)}
        for mode in 'AC':
          for p in range(-1,L+1):
            res,ev=events(c,mode,p)
            Ls=[runs_pos(cc) for k,pp,cc in ev if k=='L']
            for (ra,ma,Ra),(rb,mb,Rb) in zip(Ls,Ls[1:]):
                pa,pb=psi(ra),psi(rb)
                if pb>pa: st['psi_up']+=1; continue
                if pb<pa: st['psi_dn']+=1; continue
                ja,jb=junk(ra,Ra),junk(rb,Rb)
                k='tie_J'+('up' if jb>ja else 'dn' if jb<ja else 'eq')
                k+='_r'+('up' if Rb>Ra else 'dn' if Rb<Ra else 'eq')
                st[k]+=1
                if k not in ex: ex[k]=(bits,mode,p)
    print(st); print(ex)
    
    st2=collections.Counter(); ex2={}
    for L in range(1,Lmax+1):
      for bits in itertools.product([0,1],repeat=L):
        if bits[0]==0 or bits[-1]==0: continue
        c={i:b for i,b in enumerate(bits)}
        for mode in 'AC':
          for p in range(-1,L+1):
            res,ev=events(c,mode,p)
            Ls=[runs_pos(cc) for k,pp,cc in ev if k=='L']
            for (ra,ma,Ra),(rb,mb,Rb) in zip(Ls,Ls[1:]):
                if psi(ra)!=psi(rb): continue
                ja,jb=junk(ra,Ra),junk(rb,Rb)
                if ja!=jb or Ra!=Rb: continue
                free = ja==Ra+1
                za=sum(1 for v,n,i in ra if v==0); zb=sum(1 for v,n,i in rb if v==0)
                k=('free' if free else 'junk')+'_z'+('up' if zb>za else 'dn' if zb<za else 'eq')
                st2[k]+=1
                if k not in ex2: ex2[k]=(bits,mode,p)
    print(st2); print(ex2)
    