import sys, collections
T={(0,0):None,(0,1):(1,-1,1),(1,0):(1,1,2),(1,1):(0,-1,1),(2,0):(0,1,1),(2,1):(0,-1,3),(3,0):(1,-1,0),(3,1):(0,-1,3)}
def widths(q,w):
    tape=list(w)+[0]*80; pos=0; cnt=collections.Counter()
    cnt[0]=1
    while True:
        if pos>=len(tape)-2: tape+=[0]*80
        a=T[(q,tape[pos])]
        if a is None: return cnt,'H'
        w_,d,q2=a; tape[pos]=w_
        npos=pos+(1 if d==-1 else -1)
        if npos>pos: cnt[npos]+=1
        if npos<0: return cnt,'R'
        pos=npos; q=q2
L=int(sys.argv[1])
mx=collections.Counter(); ex={}
for n in range(1<<(L-1),1<<L):
    s=bin(n)[2:]
    if '00' in s: continue
    w=[int(c) for c in s[::-1]]
    for q in (0,1,3):
        cnt,res=widths(q,w)
        for d,v in cnt.items():
            if v>mx[d]: mx[d]=v; ex[d]=(q,s)
print([mx[d] for d in range(max(mx)+1)])
