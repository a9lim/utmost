import sys
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import frontev as F
def parsecfg(s):
    q='ABCD'.index(s[0]); body=s[2:]
    i=body.index('['); cells=[int(c) for c in body[:i]]+[int(body[i+1])]+[int(c) for c in body[i+3:]]
    return q,cells,i
def macro(cfg,N=100000,off=60,show=60):
    q,cells,pos=parsecfg(cfg)
    L=len(cells)+2*off+200; tape=[0]*L
    for i,c in enumerate(cells): tape[off+i]=c
    pos+=off; hi=max([i for i in range(L) if tape[i]]+[pos]); k=0
    for t in range(N):
        a=F.T[q,tape[pos]]
        if a is None: print('HALT t=%d'%t, F.tstr(tape,pos,q,off-3,hi+2)); return
        inA=F.audit.member(F.PATS,q,tape,pos)
        if q==0 and tape[pos]==1:   # sweep start
            k+=1
            if k<=show: print('t=%-5d %s %s'%(t,F.tstr(tape,pos,q,off-3,hi+2),'IN-A' if inA else ''))
            if inA: return
        cross=(q in (1,3) and tape[pos]==0 and pos>hi)
        w,d,q2=a; tape[pos]=w; pos+=d; q=q2
        if cross: print('      cross %s at %d'%('BCD'[q2-1] if False else 'ABCD'[q2],pos))
        if w==1 and pos-d>hi: hi=pos-d
macro(sys.argv[1],show=int(sys.argv[2]) if len(sys.argv)>2 else 60)
