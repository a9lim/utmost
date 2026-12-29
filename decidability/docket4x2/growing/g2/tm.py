"""Small TM toolkit for the growing2 lane: run, pattern membership, visit logs."""
import re, sys
def parse(m):
    T={}
    for q,row in enumerate(m.split('_')):
        for s in range(2):
            c=row[3*s:3*s+3]
            T[q,s]=None if c[0]=='-' else (int(c[0]),1 if c[1]=='R' else -1,ord(c[2])-65)
    return T
class Pat:
    def __init__(self,p):
        qs,rest=p.split(':'); self.qs={ord(c)-65 for c in qs}
        l,r=rest.split('['); h,r=r.split(']')
        self.l=re.compile(l+r'\Z'); self.h=int(h); self.r=re.compile(r+r'\Z'); self.src=p
    def match(self,q,L,s,R):
        # L: left half-tape in tape order, trimmed of far blanks; R: right, trimmed.
        if q not in self.qs or s!=self.h: return False
        ok=any(self.l.match('0'*k+L) for k in range(4))
        return ok and any(self.r.match(R+'0'*k) for k in range(4))
def cfg(tape,pos):
    ks=[k for k,v in tape.items() if v]
    lo=min(ks+[pos]); hi=max(ks+[pos])
    L=''.join(str(tape.get(i,0)) for i in range(lo,pos))
    R=''.join(str(tape.get(i,0)) for i in range(pos+1,hi+1))
    L=L.lstrip('0'); R=R.rstrip('0')
    return L,tape.get(pos,0),R
def show(q,tape,pos):
    L,s,R=cfg(tape,pos); return '%s:%s[%d]%s'%(chr(65+q),L,s,R)
def pcfg(t):
    st,rest=t.split(':'); q=ord(st)-65
    l,r=rest.split('['); h,r=r.split(']')
    tape={}
    for i,c in enumerate(l): tape[i-len(l)]=int(c)
    tape[0]=int(h)
    for i,c in enumerate(r): tape[i+1]=int(c)
    return q,tape,0
def run(m,start,steps,closed=(),watch=(),every=False):
    """yield events: ('visit',n,cfgstr,patidx) for watch hits, then ('halt'|'closed'|'fuel',n,cfg)."""
    T=parse(m); q,tape,pos=pcfg(start) if isinstance(start,str) else start
    cl=[Pat(p) for p in closed]; wa=[Pat(p) for p in watch]
    for n in range(steps+1):
        L,s,R=cfg(tape,pos)
        if any(p.match(q,L,s,R) for p in cl):
            yield ('closed',n,show(q,tape,pos)); return
        for i,p in enumerate(wa):
            if p.match(q,L,s,R): yield ('visit',n,show(q,tape,pos),i)
        if every: yield ('step',n,show(q,tape,pos))
        a=T[q,s]
        if a is None: yield ('halt',n,show(q,tape,pos)); return
        w,d,nq=a; tape[pos]=w; pos+=d; q=nq
    yield ('fuel',steps,show(q,tape,pos))
