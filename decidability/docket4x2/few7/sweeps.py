# print sweep structure of each pass
from fsim import W, PRE
import sys
def show(tape,lo,hi,OFF,mark=None):
    return ''.join(('|' if k==mark else '')+('#' if tape[k] else '.') for k in range(lo,hi))
def run(word, OFF=60, maxsteps=10**5):
    cells=PRE+list(word); n=len(cells)
    tape=bytearray(OFF+n+OFF)
    for i,c in enumerate(cells): tape[OFF+i]=c
    q=2;p=OFF;lo=OFF
    seg_start=p; seg_dir=+1
    out=[]
    for t in range(maxsteps):
        x=tape[p]
        if t>0 and q==2 and x==0 and p<=lo and tape[p+1:p+7]==bytes([0,0,0,1,0,0]):
            out.append(f'VISIT at {p-OFF}: {show(tape,OFF-16,OFF+n+2,OFF,p)}')
        a=W.get((q,x))
        if a is None:
            out.append(f'HALT at {p-OFF}'); break
        np_=p+a[1]
        d=a[1]
        if d!=seg_dir:
            out.append(f"  {'R' if seg_dir>0 else 'L'} {seg_start-OFF}->{p-OFF} {'ABCD'[q]}")
            seg_start=p; seg_dir=d
        tape[p]=a[0]; p=np_; q=a[2]
        if p<lo: lo=p
        if p>=OFF+n+2: out.append('ESC'); break
        if p<3: out.append('LEFT'); break
    return out
w=[int(c) for c in sys.argv[1]]
for l in run(w): print(l)
