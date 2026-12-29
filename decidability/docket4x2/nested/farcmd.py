import collections, sys, random
T={(0,0):None,(0,1):(1,-1,1),(1,0):(1,1,2),(1,1):(0,-1,1),(2,0):(0,1,1),(2,1):(0,-1,3),(3,0):(1,-1,0),(3,1):(0,-1,3)}
S='ABCD'
def arrivals(q,w,c0):
    tape=list(w)+[0]*50; pos=0; log=[]
    while True:
        if pos>=len(tape)-2: tape+=[0]*50
        a=T[(q,tape[pos])]
        if a is None: return log,'H'
        w_,d,q2=a; tape[pos]=w_
        npos=pos+(1 if d==-1 else -1)
        if npos==c0 and pos==c0-1: log.append(S[q2])
        if npos<0: return log,'R'
        pos=npos; q=q2
L=int(sys.argv[1]); k=int(sys.argv[2])
c=collections.Counter(); mx=0; ex=None
for n in range(1<<(L-1), 1<<L):
    s=bin(n)[2:]
    if '00' in s: continue
    w=[int(ch) for ch in s[::-1]]  # near first
    for q in (0,3):
        log,res=arrivals(q,w,L-k)
        c[''.join(log)+'/'+res]+=1
        if len(log)>mx: mx=len(log); ex=(q,s,log,res)
print('max',mx,ex)
for kk,v in sorted(c.items(),key=lambda kv:-kv[1])[:40]: print(kk,v)
