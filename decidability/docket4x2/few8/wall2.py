# Lemma W' test (multi-visit): wall 0 | T | B on blank; continue through non-glider visits.
import random,sys, itertools
from collections import Counter
TR={(0,0):(0,-1,1),(1,0):(1,-1,2),(1,1):(0,1,3),(2,0):(1,-1,1),(2,1):(0,-1,0),(3,0):(1,-1,2),(3,1):(1,1,1)}
def go(T, PAD=600, maxsteps=400000):
    tape=bytearray(PAD)+bytearray([0])+bytearray(T)+bytearray(PAD); w=PAD; p=PAD+1+len(T); q=1; nv=0
    for t in range(maxsteps):
        if p<=w: return ('wall',nv)
        x=tape[p]
        if t>0 and q==1 and x==0 and tape[p-1]==1 and tape[p-2]==0 and not any(tape[p+1:p+60]):
            g = tape[p-3]==1 and tape[p-4]==0 and tape[p-5]==0 and tape[p-6]==1
            if g: return ('G',nv)
            nv+=1
        a=TR.get((q,x))
        if a is None: return ('H',nv)
        tape[p]=a[0]; p+=a[1]; q=a[2]
        if p>len(tape)-70: return ('R',nv)
    return ('run',nv)
if __name__=='__main__':
    n=int(sys.argv[1]); suf=[int(c) for c in sys.argv[2]]
    C=Counter(); ex={}
    for m in range(0,n+1):
        for bits in itertools.product((0,1),repeat=m):
            T=list(bits)+suf
            if any(T[i]==1 and T[i+1]==1 for i in range(len(T)-1)): continue
            r=go(T); C[r]+=1
            if r[0] in ('run',) or (r[1]>0 and r[0]!='wall'): ex.setdefault(r,''.join(map(str,T)))
    print(C); print(ex)
