# check the lowest-point lemma and the isolated-1 lemma on every pass of random runs
import random,sys
from gen import rgaps,tape_of
TR={(0,0):(0,-1,1),(1,0):(1,-1,2),(1,1):(0,1,3),(2,0):(1,-1,1),(2,1):(0,-1,0),(3,0):(1,-1,2),(3,1):(1,1,1)}
def check(left, PAD=3000, maxsteps=10**6):
    n=len(left); tape=bytearray(PAD)+bytearray(left)+bytearray(PAD); p=PAD+n; q=1
    start=bytes(tape); lo=p; npass=0; lo_visits=0
    for t in range(maxsteps):
        x=tape[p]
        if t>0 and q==1 and x==0 and tape[p-1]==1 and tape[p-2]==0 and not any(tape[p+1:p+60]):
            assert start[:lo]==bytes(tape[:lo]), 'left of lo changed'
            assert start[lo]==1 and tape[lo]==0, 'lo not 1->0'
            assert lo_visits==1, 'lo visited %d times'%lo_visits
            reg=tape[lo:p]
            assert all(not(reg[i] and reg[i+1]) for i in range(len(reg)-1)), '11 in region'
            npass+=1; start=bytes(tape); lo=p; lo_visits=0
            if tape[p-3]==1 and tape[p-4]==0 and tape[p-5]==0 and tape[p-6]==1: return npass
        a=TR.get((q,x))
        if a is None: return npass
        tape[p]=a[0]; p+=a[1]; q=a[2]
        if p<lo: lo=p; lo_visits=0
        if p==lo: lo_visits+=1
        if p<5 or p>len(tape)-70: return npass
    return npass
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); L=int(sys.argv[3])
tot=0
for _ in range(N):
    gs=rgaps(random.randint(1,L))
    if random.random()<0.3: gs=[1,random.choice([1,3,5])]+gs
    tot+=check(tape_of(gs))
print('passes checked', tot)
