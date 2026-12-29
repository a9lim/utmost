"""Context analysis: for each state X and each transition (Y,t) that enters X,
the set of symbols X reads right after it, over runs of many inputs.
usage: python3 ctx.py SPEC nmin nmax [offset] [blank]"""
import sys
from tr import parse
from collections import defaultdict
def runctx(spec, inits, fuel=10**6):
    tab=parse(spec); C=defaultdict(lambda: defaultdict(int))
    for init,pos0 in inits:
        tape={i:v for i,v in enumerate(init) if v}; pos=pos0; q=0; prev=('start',)
        for t in range(fuel):
            s=tape.get(pos,0)
            C[q][(prev,s)]+=1
            a=tab[q][s]
            if a is None: break
            w,d,q2=a
            if w: tape[pos]=w
            else: tape.pop(pos,None)
            prev=(q,s); pos+=d; q=q2
    return C
def report(spec,C,n):
    N="ABCDEFGHIJKLMNOP"
    for q in range(n):
        byctx=defaultdict(dict)
        for (prev,s),c in C[q].items(): byctx[prev][s]=c
        parts=[]
        for prev,d in sorted(byctx.items(),key=str):
            pn=prev[0] if prev[0]=='start' else N[prev[0]]+str(prev[1])
            parts.append(pn+'->'+'/'.join(f"{s}:{d[s]}" for s in sorted(d)))
        print(N[q], ' '.join(parts))
if __name__=='__main__':
    spec=sys.argv[1]; a=int(sys.argv[2]); b=int(sys.argv[3]); c=int(sys.argv[4]) if len(sys.argv)>4 else 0
    blank=len(sys.argv)>5 and sys.argv[5]=='1'
    inits=[([0]+[1]*(n+c),0) if blank else ([1]*(n+c),0) for n in range(a,b+1)]
    C=runctx(spec,inits,fuel=2*10**5)
    report(spec,C,len(spec.split('_')))
