# instrumented recursion with absolute positions, logging calls
import sys
sys.setrecursionlimit(100000)
def norm(w): return w.rstrip('0')
LOG=[]
def post0(r):
    if r[0]=='closed': return r
    s,w=r
    return {'A':('B','0'+w),'B':('C','1'+w),'C':('B','1'+w)}[s]
def G(v,z,depth=0):
    # particle at z, tape from z is 11 v
    v=norm(v)
    LOG.append(('call',z,v))
    if v=='' : LOG.append(('rr',z)); return ('closed',)
    if v=='1101': LOG.append(('glider',z)); return ('closed',)
    if v[0]=='0': return post0(G(v[1:],z+1,depth+1))
    if v[:2]=='10' or v=='1':
        if v=='1': LOG.append(('grow',z))
        return ('B','1101'+v[2:])
    r=G(v[2:],z+2,depth+1)
    if r[0]=='closed': return r
    s,w=r
    if s=='A': return ('B','11'+w)
    if s=='B': return ('A','01'+w)
    w=norm(w); LOG.append(('relaunch',z+1,w[1:]))
    return post0(G(w[1:],z+1,depth+1))
