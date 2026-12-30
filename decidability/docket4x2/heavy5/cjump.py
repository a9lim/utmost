import sys
from exc import setup, trace, s
m, side, q, w = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
m, T, closed, qin = setup(m, side)
tape={i+1:int(c) for i,c in enumerate(w)}; p=1; qq='ABCD'.index(q)
hi=len(w)+2
steps=0
while True:
    if qq==2:
        hi=max(hi,max([k for k,v in tape.items() if v]+[0])+2)
        print('%4d'%steps, ''.join(('|' if i==0 else '')+('[%d]'%tape.get(i,0) if i==p else str(tape.get(i,0))) for i in range(0,hi+1)))
    x=T[qq,tape.get(p,0)]
    if x is None: print('halt'); break
    tape[p]=x[0]; p+=x[1]; qq=x[2]; steps+=1
    if p==0: print('exit','ABCD'[qq], steps, ''.join(str(tape.get(i,0)) for i in range(1,hi+1))); break
    if p>hi+20: print('far'); break
