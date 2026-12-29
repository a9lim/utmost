"""Print a visit of #34 pass by pass: each maximal right-moving or left-moving stretch, with the tape."""
import sys
from vis import *
T=parse(M34)
def passes(w,maxsteps=10**5):
    tape=bytearray(len(w)+200); off=100
    for i,c in enumerate(w): tape[off+1+i]=int(c)
    pos=off; q=1; n=0; d0=None; seg_start=pos
    lo=off-4; hi=off+len(w)+6
    def show():
        return ''.join(('[%s]'%tape[i] if i==pos else str(tape[i])) for i in range(lo,hi))
    print('   start      ', show(), 'B')
    lastdir=None; turns=[]
    while n<maxsteps:
        s=tape[pos]
        if n>0 and q==1 and s==0 and not any(tape[:pos]):
            print('   visit      ', show(), 'B'); return
        a=T[q,s]
        if a is None: print('   HALT', show()); return
        wr,d,nq=a
        if lastdir is not None and d!=lastdir:
            print('%5d %s-pass end'%(n,'R' if lastdir==1 else 'L'), show(), 'ABCD'[q])
        lastdir=d
        tape[pos]=wr; pos+=d; q=nq; n+=1
if __name__=='__main__':
    passes(word(eval(sys.argv[1])))
