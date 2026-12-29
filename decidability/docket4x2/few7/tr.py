import sys
# #11 ---0LB_1RC0LD_1RB0RC_0LC1LA; (state, read) -> (write, move, next); A=0 .. D=3
tm={(0,1):(0,-1,1),(1,0):(1,1,2),(1,1):(0,-1,3),(2,0):(1,1,1),(2,1):(0,1,2),(3,0):(0,-1,2),(3,1):(1,-1,0)}
pre='0000100'
def trace(w, lo=-14, steps=10**6, mode='visits'):
    cells=[int(c) for c in pre+w]
    tape={i:v for i,v in enumerate(cells)}
    hi=len(cells)+2
    q,p=2,0; last=None
    def s():
        return ''.join(('ABCD'[q] if k==p else ' ')+('#' if tape.get(k,0) else '.') for k in range(lo,hi))
    print(f'{0:7d} {p:4d} START {s()}')
    for t in range(steps):
        x=tape.get(p,0); a=tm[q,x]
        if t>0 and q==2 and x==0 and all(tape.get(p+i,0)==int(pre[i]) for i in range(7)) and not any(v for k,v in tape.items() if k<p and v):
            print(f'{t:7d} {p:4d} VISIT {s()}')
        elif mode=='turns' and last is not None and a is not None and a[1]!=last:
            print(f'{t:7d} {p:4d}       {s()}')
        if a is None: print(f'{t:7d} {p:4d} HALT  {s()}'); return
        wr,d,q2=a; tape[p]=wr; p+=d; q=q2; last=d
        if p>hi: print(f'{t:7d} {p:4d} ESC   {s()}'); return
trace(sys.argv[1], mode=sys.argv[2] if len(sys.argv)>2 else 'visits')
