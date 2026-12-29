"""From D:(1|01)*10101[0] (D at the right end), run to the first left-end visit, halt, or closed."""
import sys, random, collections
from vis import *
def run_from_D(left, m=M34, fuel=10**6):
    T=parse(m)
    tape=bytearray(len(left)+4000); off=2000
    for i,c in enumerate(left): tape[off-len(left)+i]=int(c)
    pos=off; q=3; lo=off-len(left); hi=off
    for n in range(fuel):
        s=tape[pos]
        lo=min(lo,pos); hi=max(hi,pos)
        if q==1 and s==0 and pos<=lo and not any(tape[lo-3:pos]) and n>0:
            return ('V',''.join(str(b) for b in tape[pos+1:hi+2]).rstrip('0'),n)
        if q==1 and s==0 and pos>=hi and tape[pos-1]==0: return ('C',n)
        a=T[q,s]
        if a is None: return ('H',n)
        w,d,nq=a; tape[pos]=w; pos+=d; q=nq
    return ('F',)
if __name__=='__main__':
    random.seed(1); c=collections.Counter(); ex=collections.defaultdict(list)
    for t in range(20000):
        n=random.randint(0,30)
        left=''.join(random.choice(['1','01']) for _ in range(n))+'10101'
        r=run_from_D(left)
        k=r[0] if r[0]!='V' else ('V110' if r[1].startswith('110') else 'Vother')
        c[k]+=1
        if len(ex[k])<6: ex[k].append((left, r[1] if r[0]=='V' else None))
    print(c)
    for k in ex: print(k, ex[k])
