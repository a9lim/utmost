import itertools, collections, re, sys, random
from extev import events
from extpsi import runs_pos, psi, junk
def mu(cc):
    rp,m,r=runs_pos(cc)
    J=junk(rp,r)
    zs=[i for v,n,i0 in rp if v==0 for i in range(i0,i0+n) if i<J]
    return (psi(rp), -J, -r, len(zs), sum(z-m for z in zs))
st=collections.Counter(); ex={}
def check(c,mode,p,tag):
    res,ev=events(c,mode,p)
    Ls=[mu(cc) for k,pp,cc in ev if k=='L']
    for a,b in zip(Ls,Ls[1:]):
        if b<a: st['ok']+=1
        else:
            st['bad']+=1
            if len(ex)<5: ex[(a,b)]=tag
if __name__=='__main__':
    Lmax=int(sys.argv[1])
    for L in range(1,Lmax+1):
      for bits in itertools.product([0,1],repeat=L):
        if bits[0]==0 or bits[-1]==0: continue
        c={i:b for i,b in enumerate(bits)}
        for mode in 'AC':
          for p in range(-1,L+1): check(c,mode,p,(bits,mode,p))
    print('exhaustive',st,ex)
    random.seed(7)
    for t in range(int(sys.argv[2])):
        L=random.randint(10,80); w=[random.randint(0,1) for _ in range(L)]; w[0]=1; w[-1]=1
        c={i:w[i] for i in range(L)}
        mode=random.choice('AC'); p=random.randint(0,L-1)
        check(c,mode,p,(''.join(map(str,w)),mode,p))
    print('random',st,ex)
