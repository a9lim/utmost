import frontev as front
def wallof(tape,pos):
    for i in range(pos-1,0,-1):
        if tape[i]==1 and tape[i-1]==1: return i
    return None
def tokens(tape,start,hi):
    """parse cells start..hi into Z (run of 1s, length) and units (d,e)"""
    out=[];i=start
    while i<=hi:
        if tape[i]==1:
            z=0
            while tape[i]==1: z+=1;i+=1
            out.append('Z' if z==1 else 'W%d'%z)
        else:
            d,e=tape[i+1],tape[i+2]
            out.append(str(d)+('!' if e else ''))
            i+=3
    return ' '.join(out)
def trace_walls(q,cells,pos,N=100000,off=600):
    L=len(cells)+2*off; tape=[0]*L
    for i,c in enumerate(cells): tape[off+i]=c
    pos+=off
    for t in range(N):
        if t%4==0 and front.audit.member(front.PATS,q,tape,pos): print('enter',t); return
        a=front.T[q,tape[pos]]
        if a is None: print('halt',t); return
        if q==0 and tape[pos]==1 and tape[pos-1]==1:
            hi=max(i for i in range(L) if tape[i])
            w=pos
            while tape[w+1]==1: w+=1
            print('%6d wall@%d  %s'%(t,w-off,tokens(tape,w+1,hi)))
        w_,d,q2=a; tape[pos]=w_; pos+=d; q=q2
import sys
if __name__=='__main__':
    s=sys.argv[1]
    q='ABCD'.index(s[0]); body=s[2:]; i=body.index('['); cells=[int(c) for c in body.replace('[','').replace(']','')]
    trace_walls(q,cells,i)
