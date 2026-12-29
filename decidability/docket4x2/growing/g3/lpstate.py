"""For a clean visit of #34, record the left-pass state at each token boundary of the right-pass
texture: the first time the head arrives (moving left) at a cell that is the trailing 0 of a
texture token. Print state, the unprocessed texture to the left, and the processed part as runs."""
import sys
from vis import *
T=parse(M34)
def run_visit(rs):
    w=word(rs)
    N=len(w)+60; off=20
    tape=bytearray(N+off)
    for i,c in enumerate(w): tape[off+1+i]=int(c)
    pos=off; q=1; n=0; hist=[]
    rightmost=pos; phase='R'; arrived=set(); lo=10**9
    snaps=[]
    while n<10**6:
        s=tape[pos]
        if n>0 and q==1 and s==0 and not any(tape[:pos]): break
        a=T[q,s]
        if a is None: snaps.append(('HALT',)); break
        wr,d,nq=a
        tape[pos]=wr; pos+=d; q=nq; n+=1
        if pos>rightmost: rightmost=pos; lo=10**9
        # after the global rightmost point, record first arrivals at new minima
        if pos<lo:
            lo=pos
            snaps.append((pos,'ABCD'[q],bytes(tape).decode('latin1')))
    return snaps,off
if __name__=='__main__':
    rs=eval(sys.argv[1]); snaps,off=run_visit(rs)
    for sn in snaps:
        if sn[0]=='HALT': print('HALT'); continue
        pos,q,t=sn
        t=''.join(str(ord(c)) for c in t)
        L=t[:pos].lstrip('0'); R=t[pos+1:].rstrip('0')
        print('%3d %s  %s [%s] %s'%(pos-off,q,L.rjust(40),t[pos],R))
