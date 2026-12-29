"""Left-end visit sequences of #34 as run lists (fast simulator)."""
import sys, itertools, collections
M34='---1LB_1LC1RD_1RD0LD_1LA0RB'; M28='---1LB_1LC1RD_1RA0LD_1LA0RB'
def parse(m):
    T={}
    for q,row in enumerate(m.split('_')):
        for s in range(2):
            c=row[3*s:3*s+3]
            T[q,s]=None if c[0]=='-' else (int(c[0]),1 if c[1]=='R' else -1,ord(c[2])-65)
    return T
def runs(x): return [len(r) for r in x.split('0')]
def word(rs): return '0'.join('1'*r for r in rs)
def nextvisit(w, m=M34, fuel=10**7):
    """From B:[0]w at the left end: run until halt, closed cycler, or the next left-end B:[0] visit.
    Returns ('H',), ('C',), ('R',...) for right-frontier never-returning? , ('V', w2), ('F',)"""
    T=parse(m)
    tape=bytearray(len(w)+4*10**4); off=2*10**4
    for i,c in enumerate(w): tape[off+1+i]=int(c)
    pos=off; q=1; lo=off; hi=off+len(w)
    n=0; first=True
    while n<fuel:
        s=tape[pos]
        if pos<lo: lo=pos
        if pos>hi: hi=pos
        # left-end visit: B on 0 with all blank to the left
        if q==1 and s==0 and not first and pos<=lo:
            if not any(tape[lo-2:pos]):
                wl=bytes(tape[pos+1:hi+2]).decode('latin1')
                ww=''.join(str(b) for b in tape[pos+1:hi+2]).rstrip('0')
                return ('V',ww,n)
        first=False
        # closed: B at right end on blank with 0 to left -> cycler
        if q==1 and s==0 and pos>=hi and tape[pos-1]==0 and not any(tape[pos:pos+3]): return ('C',n)
        a=T[q,s]
        if a is None: return ('H',n)
        wr,d,nq=a; tape[pos]=wr; pos+=d; q=nq; n+=1
    return ('F',n)
def chain(w,m=M34,maxv=1000):
    out=[runs(w)]
    for _ in range(maxv):
        r=nextvisit(w,m)
        if r[0]!='V': out.append(r[0]); return out
        w=r[1]; out.append(runs(w))
    out.append('...'); return out
if __name__=='__main__':
    print(chain(sys.argv[1]))
