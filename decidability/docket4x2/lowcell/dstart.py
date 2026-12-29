# runs from D at the left end reading 1 1, blank left; print turns
import random, sys
TR={(0,0):(0,-1,1),(1,0):(1,-1,2),(1,1):(0,1,3),(2,0):(1,-1,1),(2,1):(0,-1,0),(3,0):(1,-1,2),(3,1):(1,1,1)}
S='ABCD'
random.seed(int(sys.argv[1])); L=int(sys.argv[2])
R=[1,1]+[random.randint(0,1) for _ in range(L)]
PAD=50
tape=[0]*PAD+R+[0]*400; p=PAD; q=3
print('start', ''.join(map(str,R)))
lastd=None; t=0
def show():
    hi=max(i for i in range(len(tape)) if tape[i])
    lo=min(i for i in range(len(tape)) if tape[i])
    lo=min(lo,p)
    s=''.join(map(str,tape[lo:p]))+'['+S[q]+str(tape[p])+']'+''.join(map(str,tape[p+1:hi+1]))
    return '%6d p=%3d %s'%(t,p-PAD,s)
while t<20000:
    if p<PAD-1: print(show(),'LEFT END'); break
    x=tape[p]; a=TR.get((q,x))
    if a is None: print(show(),'HALT'); break
    d=a[1]
    if lastd is not None and d!=lastd: print(show())
    lastd=d
    tape[p]=a[0]; p+=d; q=a[2]; t+=1
    if p>len(tape)-3: print('RIGHT'); break
