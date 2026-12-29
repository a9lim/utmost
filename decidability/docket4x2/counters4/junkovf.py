import sys, random, itertools
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-ab16f4cd3e7a881bc/decidability/docket4x2/counters3')
import audit as A
spec='0LB---_1RC0LC_0RD0LA_1LA0RC'
T=A.parse(spec); pats=A.load(sys.argv[1]); n=int(sys.argv[2]); steps=int(sys.argv[3]); maxy=int(sys.argv[4])
res={}
for ly in range(1, maxy+1):
  for Y in itertools.product('01', repeat=ly):
    Y=''.join(Y)
    if Y[0]!='1': continue
    left=Y+'1'+'01'*n+'000'; cells=[int(c) for c in left+'0011']
    pad=400; tape=bytearray(pad)+bytearray(cells)+bytearray(pad); p=pad+len(left); q=1
    fate='open'
    for t in range(steps):
        if t%8==0 and A.member(pats,q,tape,p): fate='enter@%d'%t; break
        a=T[q,tape[p]]
        if a is None: fate='halt@%d'%t; break
        w,d,q=a; tape[p]=w; p+=d
    res[Y]=(fate, A.show(q,tape,p)[:80])
for Y,(f,s) in res.items(): print(Y, f, s)
