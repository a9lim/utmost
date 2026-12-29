# signal-level trace of passes: R-sweeps (start,turn), L-sweeps (start,end,L,outcome); glider steps compressed
from fsim import W, PRE
import sys
def run(word, OFF=60, maxsteps=10**6, show_tape=True):
    cells=PRE+list(word); n=len(cells)
    tape=bytearray(OFF+n+OFF)
    for i,c in enumerate(cells): tape[OFF+i]=c
    q=2;p=OFF;lo=OFF
    ev=[]
    rs=p  # current R-sweep start
    mode='R'; ls=None
    for t in range(maxsteps):
        x=tape[p]
        if t>0 and q==2 and x==0 and p<=lo and tape[p+1:p+7]==bytes([0,0,0,1,0,0]):
            ones=[k-p for k in range(p,OFF+n+3) if tape[k]]
            ev.append(('VISIT',p-OFF, ''.join('#' if tape[k] else '.' for k in range(p,OFF+n+3))))
        a=W.get((q,x))
        if a is None: ev.append(('HALT',p-OFF)); break
        # detect sweep boundaries
        if mode=='R' and q==1 and x==1:
            ev.append(('R',rs-OFF,p-OFF)); mode='L'; ls=p-1
        elif mode=='L' and x==0:
            L=ls-p
            kind={3:'D',0:'A',1:'B'}[q]
            ev.append(('L',ls-OFF,p-OFF,L,kind))
            if q==3: rs=p-1; mode='R'
            elif q==1: rs=p+1; mode='R'
        tape[p]=a[0]; p+=a[1]; q=a[2]
        if p<lo: lo=p
        if p>=OFF+n+2: ev.append(('ESC',)); break
        if p<3: ev.append(('LEFT',)); break
    return ev
def compress(ev):
    out=[];i=0
    while i<len(ev):
        e=ev[i]
        # glider: R x->x+4 then L x+3->x-1 L=3 D
        if e[0]=='R' and e[2]-e[1]==4 and i+1<len(ev) and ev[i+1][0]=='L' and ev[i+1][3]==3 and ev[i+1][4]=='D':
            j=i; start=e[1]
            while j+1<len(ev) and ev[j][0]=='R' and ev[j][2]-ev[j][1]==4 and ev[j+1][0]=='L' and ev[j+1][3]==3 and ev[j+1][4]=='D': j+=2
            out.append(('GLIDE',start,ev[j-2][1], (j-i)//2)); i=j; continue
        out.append(e); i+=1
    return out
if __name__=='__main__':
    w=[int(c) for c in sys.argv[1]]
    for e in compress(run(w)): print(e)
