"""Abstract model of S2 at launches. State: x (launch cell), U (left word beyond x, nearest
first, finite, implicit zeros beyond), M (sorted mark positions > x+1).
Right sweep from the launch; left sweep through U in phase B."""
import sys
def rsweep(x,U,M):
    """returns ('cyc',..) | ('halt',..) | ('turn', x, U, M, d, isA)"""
    M=list(M); U=list(U)
    while True:
        if not M: return ('cyc',)
        d=M[0]
        if (d-x)%2==1:
            if len(M)>1 and M[1]==d+1: return ('halt',)
            isA = (len(M)==1)
            return ('turn',x,U,M,d,isA)
        j=(d-x-2)//2
        U=[1]+[1,0]*j+U
        x=d-1; M=M[1:]
def lsweep(x,U,M,d):
    """after a turn at d (from launch x): mark d -> d+1; left sweep enters U at x-1 in phase B.
    returns new (x,U,M) and the strays"""
    M=[m for m in M if m!=d]+[d+1]; M.sort()
    U=list(U)+[0,0,0]
    pos=x-1; i=0; ph='B'; strays=[]
    while True:
        u=U[i] if i<len(U) else 0
        if ph=='B':
            if u==1: U[i]=0; i+=1; pos-=1; ph='D'; continue
            # B-launch at pos
            nx=pos; nU=U[i+1:]; kind='B'; break
        else:
            if u==0: i+=1; pos-=1; ph='B'; continue
            u2=U[i+1] if i+1<len(U) else 0
            if u2==1:
                strays.append(pos); U[i+1]=0; i+=2; pos-=2; ph='D'; continue
            nx=pos; nU=[1]+U[i+2:]; kind='D'; break
    while nU and nU[-1]==0: nU.pop()
    M=sorted(M+strays)
    return nx,nU,M,kind,strays
def exitleft(x,U,M):
    return (not any(U)) and M and (M[0]-x)%2==1
def run(L, maxb=100000, show=False):
    # A at position 0 with left word 1 0 1 L: this is a turn at mark -1 from launch... 
    # simpler: A writes mark at 0; left sweep from -1 in phase B through w = 1 0 1 L
    # equivalently: launch state after a turn at d=-1 from launch x=0 with U = (0) 1 L?  
    # Do it directly: left sweep entering w at position -1 in phase B, M = [0].
    w=[1,0,1]+L
    x,U,M,kind,strays = lsweep(0, w, [-1], -1)  # turn at -1 moves it to 0; enters w at -1
    seq=[]
    for b in range(maxb):
        if show: print(b, x, ''.join(map(str,U)), [m-x for m in M], kind)
        if exitleft(x,U,M): return 'left',b
        r=rsweep(x,U,M)
        if r[0]!='turn': return r[0],b
        _,x,U,M,d,isA=r
        if show and isA: print('   A visit', ''.join(map(str,U)))
        x,U,M,kind,strays=lsweep(x,U,M,d)
    return 'long',maxb
if __name__=='__main__':
    print(run([int(c) for c in sys.argv[1]], show=True))
