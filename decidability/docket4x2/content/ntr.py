import sys
from sim import parse, S
from turns import cfgparse
T=parse(sys.argv[1]); q,tape=cfgparse(sys.argv[2]); steps=int(sys.argv[3]); lo,hi=int(sys.argv[4]),int(sys.argv[5])
mode=sys.argv[6] if len(sys.argv)>6 else 'turn'
pos=0; last=0
def show():
    out=[]
    for i in range(lo,hi+1):
        u=tape.get(i,0)^(i&1)
        ch='#' if u else '.'
        if i==pos: ch=S[q] if not u else S[q].lower()
        out.append(ch)
    return ''.join(out)
for t in range(steps):
    x=tape.get(pos,0); a=T[(q,x)]
    if a is None: print('%5d HALT %s'%(t,show())); break
    w,d,q2=a
    if mode=='all' or d!=last: print('%5d %4d %s'%(t,pos,show()))
    last=d; tape[pos]=w; pos+=d; q=q2
    if pos>hi or pos<lo: print('out'); break
