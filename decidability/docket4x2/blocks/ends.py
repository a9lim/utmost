import sys
from sim import parse, show
spec=sys.argv[1]; cfg=sys.argv[2]; steps=int(sys.argv[3]); H=int(sys.argv[4]) if len(sys.argv)>4 else 6
T=parse(spec)
st,rest=cfg.split(':'); q=ord(st)-65
cells=[];head=None
for ch in rest:
    if ch=='[': head=len(cells)
    elif ch!=']': cells.append(int(ch))
tape={j-head:c for j,c in enumerate(cells)}; pos=0
lo=-head; hi=len(cells)-head-1
dirn=1; ext=pos; snap=(0,q,dict(tape),pos)
for t in range(steps):
    if (dirn==1 and pos>ext) or (dirn==-1 and pos<ext):
        ext=pos; snap=(t,q,dict(tape),pos)
    a=T[q,tape.get(pos,0)]
    if a is None: print(t,'HALT',show(q,tape,pos,lo,hi)); break
    if dirn==1 and pos<=ext-H:
        print(snap[0],'R',show(snap[1],snap[2],snap[3],lo,hi)); dirn=-1; ext=pos; snap=(t,q,dict(tape),pos)
    elif dirn==-1 and pos>=ext+H:
        print(snap[0],'L',show(snap[1],snap[2],snap[3],lo,hi)); dirn=1; ext=pos; snap=(t,q,dict(tape),pos)
    w,d,n=a
    tape[pos]=w; pos+=d; q=n; lo=min(lo,pos); hi=max(hi,pos)
