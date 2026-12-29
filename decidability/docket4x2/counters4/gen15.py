"""gen15.py PATTERNS K STEPS W0 : run from P0(K) with many digit strings, abstract each config that
is not in PATTERNS as Q:1(00|01)*X[s]Y.* (X: the last >= W0 cells of the left after the longest
valid pair parse; Y: exact to E, with runs (01)^n / (10)^n, n >= 3, left of E-6 compressed)."""
import sys, re, itertools
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-ab16f4cd3e7a881bc/decidability/docket4x2/counters3')
import audit as A
spec='0LB---_1RC0LC_0RD0LA_1LA0RC'
T=A.parse(spec); pats=A.load(sys.argv[1]); K=int(sys.argv[2]); steps=int(sys.argv[3]); W0=int(sys.argv[4])
def comp(s):
    # compress (01)^n and (10)^n with n>=3 to two copies plus a star
    out=re.sub(r'(?:01){3,}', '0101(01)*', s)
    return out
def abstract(q, tape, p, H, E):
    L=''.join(str(x) for x in tape[H:p]); R=''.join(str(x) for x in tape[p+1:E+1])
    if p < H:  # head left of the header
        L=''; R=''.join(str(x) for x in tape[p+1:E+1])
        pre=''
    else:
        # longest j with L[0]=='1', L[1:1+2j] valid pairs, and len(L)-1-2j >= W0
        j=0
        lim=min(len(L)-W0, (E-6)-H)
        while 1+2*(j+1) <= lim and L[1+2*j]=='0': j+=1
        if L and L[0]=='1':
            L='1(00|01)*'+L[1+2*j:]
    cut=max(0, (E-6)-(p+1))
    R=comp(R[:cut])+R[cut:]
    return '%s:%s[%d]%s.*' % ('ABCD'[q], L, tape[p], R)
out={}
for n in range(0,7):
    for ds in itertools.product('01', repeat=n):
        ds=''.join(ds)
        left='1'+''.join('0'+c for c in ds)+'000'; eng='001'+'00'*K+'1'
        cells=[int(c) for c in left+eng]
        pad=200; tape=bytearray(pad)+bytearray(cells)+bytearray(pad); p=pad+len(left); q=1; E=pad+len(cells)-1
        for t in range(steps):
            if not A.member(pats,q,tape,p):
                H=next(i for i in range(len(tape)) if tape[i])
                out.setdefault(abstract(q,tape,p,H,E), (ds,t))
            a=T[q,tape[p]]
            if a is None: print('HALT', ds); break
            w,d,q=a; tape[p]=w; p+=d
for k,v in out.items(): print(k)
