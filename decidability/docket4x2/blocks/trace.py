import sys
from sim import parse, show
spec=sys.argv[1]; cfg=sys.argv[2]; steps=int(sys.argv[3])
T=parse(spec)
st,rest=cfg.split(':'); q=ord(st)-65
cells=[];head=None
for ch in rest:
    if ch=='[': head=len(cells)
    elif ch!=']': cells.append(int(ch))
tape={j-head:c for j,c in enumerate(cells)}; pos=0
lo=-head; hi=len(cells)-head-1
for t in range(steps):
    print(t, show(q,tape,pos,lo,hi))
    a=T[q,tape.get(pos,0)]
    if a is None: print('HALT'); break
    w,d,n=a
    tape[pos]=w; pos+=d; q=n; lo=min(lo,pos); hi=max(hi,pos)
