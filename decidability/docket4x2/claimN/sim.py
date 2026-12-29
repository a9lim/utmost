# #12 0LB---_1LC0RD_1LB0LA_1LC1RB
T = {('A',0):(0,-1,'B'),('A',1):None,('B',0):(1,-1,'C'),('B',1):(0,1,'D'),
     ('C',0):(1,-1,'B'),('C',1):(0,-1,'A'),('D',0):(1,-1,'C'),('D',1):(1,1,'B')}
def run(tape, p, q, maxsteps=100000, cb=None):
    tape = dict(tape)
    for t in range(maxsteps):
        s = tape.get(p,0)
        if cb: 
            r = cb(t,tape,p,q)
            if r: return r,t,tape,p,q
        a = T[(q,s)]
        if a is None: return 'halt',t,tape,p,q
        w,d,q2 = a
        tape[p]=w; p+=d; q=q2
    return 'fuel',t,tape,p,q
def show(tape,p,q,lo=None,hi=None):
    ks=[k for k,v in tape.items() if v]+[p]
    if lo is None: lo=min(ks)
    if hi is None: hi=max(ks)
    s=''
    for i in range(lo,hi+1):
        c=str(tape.get(i,0))
        s+= f'[{q}{c}]' if i==p else c
    return s
