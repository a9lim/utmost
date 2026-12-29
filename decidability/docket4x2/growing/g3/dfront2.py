"""From D:u10101[0] (u no-00): run until left-end B visit, halt, closed cycler, or another D at the right end."""
import sys, random, collections, itertools
from vis import *
def run_from_D(left, m=M34, fuel=10**6):
    T=parse(m)
    tape=bytearray(len(left)+4000); off=2000
    for i,c in enumerate(left): tape[off-len(left)+i]=int(c)
    pos=off; q=3; lo=off-len(left); hi=off
    for n in range(fuel):
        s=tape[pos]
        lo=min(lo,pos); hi=max(hi,pos)
        if n>0 and q==1 and s==0 and pos<=lo and not any(tape[lo-3:pos]):
            return ('V',''.join(str(b) for b in tape[pos+1:hi+2]).rstrip('0'),n)
        if n>0 and s==0 and pos>=hi and not any(tape[pos:pos+4]):
            if q==1 and tape[pos-1]==0: return ('C',n)
            if q==3: return ('D',''.join(str(b) for b in tape[lo:pos]).lstrip('0'),n)
        a=T[q,s]
        if a is None: return ('H',n)
        w,d,nq=a; tape[pos]=w; pos+=d; q=nq
    return ('F',)
if __name__=='__main__':
    c=collections.Counter(); ex=collections.defaultdict(list)
    N=int(sys.argv[1])
    for n in range(N+1):
      for bits in itertools.product(['1','01'],repeat=n):
        left=''.join(bits)+'10101'
        r=run_from_D(left)
        k=r[0] if r[0]!='V' else ('V110' if r[1].startswith('110') else 'Vother')
        if k=='D': k=('D', r[1].endswith('10101'))
        c[k]+=1
        if len(ex[k])<4: ex[k].append((left, r[1] if r[0] in 'VD' else None))
    print(c)
    for k in ex: print(k, ex[k])
