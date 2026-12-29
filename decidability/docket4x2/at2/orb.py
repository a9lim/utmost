# CORE orbit: for each step t in a period, the relevant left part (from min future head pos) and right part.
T_={(0,0):(1,-1,0),(0,1):(0,-1,1),(1,0):(1,-1,2),(1,1):(0,1,3),(2,0):(0,-1,0),(2,1):None,(3,0):(0,1,1),(3,1):(1,1,3)}
CORE=[int(c) for c in '11111100000001000100111']
import sys
def trace(w, steps):
    tape=dict(enumerate(w)); pos=len(w); q=3; out=[]
    for t in range(steps):
        out.append((q,pos,dict(tape)))
        s=tape.get(pos,0); a=T_[q,s]
        tape[pos]=a[0]; pos+=a[1]; q=a[2]
    return out
P=976
tr=trace(CORE, 4*P)
poss=[p for (_,p,_) in tr]
# future min
fm=[0]*len(poss); cur=10**9
for i in range(len(poss)-1,-1,-1):
    cur=min(cur,poss[i]); fm[i]=cur
pats=set(); L=set(); R=set()
for t in range(P, 2*P):
    q,p,tape=tr[t]
    m=fm[t]
    # relevant left: cells m..p-1 ; we also include one extra cell? the head reads cell m at some point; left part = [m, p)
    hi=max([k for k,v in tape.items() if v]+[p])
    left=tuple(tape.get(i,0) for i in range(m,p))
    s=tape.get(p,0)
    right=tuple(tape.get(i,0) for i in range(p+1,hi+1))
    pats.add((q,left,s,right)); L.add(left); R.add(right)
print(len(pats), len(L), len(R))
print('max left len',max(map(len,L)),'max right len',max(map(len,R)))
# trie sizes: left read in tape order (far end first) -> prefixes of left strings (Aho-Corasick nodes = distinct prefixes)
pre=set()
for l in L:
    for i in range(len(l)+1): pre.add(l[:i])
print('left trie nodes',len(pre))
preR=set()
for r in R:
    rr=tuple(reversed(r))
    for i in range(len(rr)+1): preR.add(rr[:i])
print('right trie nodes',len(preR))
import pickle; pickle.dump(sorted(pats),open('corepats.pkl','wb'))
