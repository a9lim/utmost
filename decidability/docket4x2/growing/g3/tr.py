"""Trace #34 (or #28) with head position, for reading the macro steps by eye."""
import sys
M34='---1LB_1LC1RD_1RD0LD_1LA0RB'; M28='---1LB_1LC1RD_1RA0LD_1LA0RB'
def parse(m):
    T={}
    for q,row in enumerate(m.split('_')):
        for s in range(2):
            c=row[3*s:3*s+3]
            T[q,s]=None if c[0]=='-' else (int(c[0]),1 if c[1]=='R' else -1,ord(c[2])-65)
    return T
def pcfg(t):
    st,rest=t.split(':'); q=ord(st)-65
    l,r=rest.split('['); h,r=r.split(']')
    tape={}
    for i,c in enumerate(l): tape[i-len(l)]=int(c)
    tape[0]=int(h)
    for i,c in enumerate(r): tape[i+1]=int(c)
    return q,tape,0
def show(q,tape,pos,lo,hi):
    s=''
    for i in range(lo,hi+1):
        c=str(tape.get(i,0))
        s+=('[%s]'%c if i==pos else ' %s '%c)
    return '%s %s'%(chr(65+q),s)
def trace(m,start,n,lo=None,hi=None):
    T=parse(m); q,tape,pos=pcfg(start)
    if lo is None: lo=min(tape)-3
    if hi is None: hi=max(tape)+3
    for k in range(n):
        print('%4d'%k, show(q,tape,pos,lo,hi))
        a=T[q,tape.get(pos,0)]
        if a is None: print('HALT'); return
        w,d,nq=a; tape[pos]=w; pos+=d; q=nq
if __name__=='__main__':
    m=M28 if (len(sys.argv)>3 and sys.argv[3]=='28') else M34
    trace(m,sys.argv[1],int(sys.argv[2]))
