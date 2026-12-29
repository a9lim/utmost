# for chains: per visit stretch, h, k, s=h+5k, hi (max cell reached), rightmost nonblank b
import sys, random
from sim import *
U='00010'
def chain(word, steps=10**7):
    tape={i:int(c) for i,c in enumerate(word) if c=='1'}
    pos=0;q='C';vis=[];t=0;cur_hi=None
    while t<steps:
        if is_visit(tape,pos,q):
            if vis: vis[-1]['hi']=cur_hi
            w=''.join(str(tape.get(p,0)) for p in range(pos, max(list(tape)+[pos])+1)).rstrip('0')
            k=0
            while w.startswith(U,5*k): k+=1
            vis.append(dict(h=pos,k=k,s=pos+5*k,b=max(tape) if tape else None,R=w[5*k:]))
            cur_hi=pos
        if t and closed(tape,pos,q):
            vis[-1]['hi']=cur_hi; return 'C',vis
        x=tape.get(pos,0); tr=T[(q,x)]
        if tr is None: vis[-1]['hi']=cur_hi; return 'H',vis
        w,d,q=tr
        if w: tape[pos]=1
        else: tape.pop(pos,None)
        pos+=d; t+=1
        if cur_hi is not None: cur_hi=max(cur_hi,pos)
    return 'T',vis
if __name__=='__main__':
    for w in sys.argv[1:]:
        e,vis=chain(w)
        for v in vis: print(v)
        print(e)
