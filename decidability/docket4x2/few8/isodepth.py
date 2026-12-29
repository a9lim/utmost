import random,sys, itertools
from collections import Counter
TR={(0,0):(0,-1,1),(1,0):(1,-1,2),(1,1):(0,1,3),(2,0):(1,-1,1),(2,1):(0,-1,0),(3,0):(1,-1,2),(3,1):(1,1,1)}
def first_pass(T, PAD=600, maxsteps=400000):
    tape=bytearray(PAD)+bytearray([0])+bytearray(T)+bytearray(PAD); w=PAD; p=PAD+1+len(T); q=1; p0=p; lo=p
    for t in range(maxsteps):
        if p<=w: return ('wall',None,None)
        x=tape[p]
        if t>0 and q==1 and x==0 and tape[p-1]==1 and tape[p-2]==0 and not any(tape[p+1:p+60]):
            g = tape[p-3]==1 and tape[p-4]==0 and tape[p-5]==0 and tape[p-6]==1
            near=''.join(map(str,reversed(tape[lo:p])))
            return ('G' if g else 'V', p0-lo, near)
        a=TR.get((q,x))
        if a is None: return ('H',None,None)
        tape[p]=a[0]; p+=a[1]; q=a[2]; lo=min(lo,p)
        if p>len(tape)-70: return ('R',p0-lo,None)
    return ('run',None,None)
if __name__=="__main__":
    n=int(sys.argv[1]); suf=[int(c) for c in sys.argv[2]]
    C=Counter(); D=Counter(); NV=Counter()
    for m in range(0,n+1):
        for bits in itertools.product((0,1),repeat=m):
            T=list(bits)+suf
            if any(T[i]==1 and T[i+1]==1 for i in range(len(T)-1)): continue
            r=first_pass(T); C[r[0]]+=1
            if r[1] is not None: D[(r[0],r[1])]+=1
            if r[0]=='V': NV[r[2]]+=1
    print(C); print(sorted(D.items()))
    for k,v in sorted(NV.items(), key=lambda kv:-kv[1])[:30]: print(v,k)
