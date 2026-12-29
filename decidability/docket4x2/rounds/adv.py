# Adversarial search for H4 R-empty runs: delta word with unknown tail; branch on unknown symbols
# when read. Maximize number of S (right visits). The tail eventually must end (left end: 1 then 0^inf).
import sys
sys.setrecursionlimit(100000)
def op(d,j):
    # returns ('need', idx) if needs unknown symbol at index idx; else new state
    c=0
    while True:
        if c>=len(d): return ('need',c)
        if d[c]==0: c+=1
        else: break
    if c+2>=len(d): return ('need',len(d))
    a=d[c+1]; e=d[c+2]; tau=d[c+3:]
    if c%2==0: return ('ok',[1]*c+[a,1-e]+tau, j+1, 'Z')
    if j%2==1: return ('ok',None,j,'H')
    return ('ok',[1]*(j-2)+[0,0]+[1]*(c+1)+[a,1-e]+tau, 1, 'S')
best=[0,None]
def dfs(d,j,nS,known,budget):
    # known: the junk symbols chosen so far (for reporting)
    while True:
        r=op(d,j)
        if r[0]=='need':
            if budget<=0:
                if nS>best[0]: best[0]=nS; best[1]=list(known)
                return
            for x in (0,1):
                dfs(d+[x],j,nS,known+[x],budget-1)
            return
        _,d2,j2,k=r
        if k=='H':
            if nS>best[0]: best[0]=nS; best[1]=list(known)
            return
        if k=='S': nS+=1
        d,j=d2,j2
B=int(sys.argv[1])
# start: arbitrary delta from scratch (fresh phase, j=1), all unknown
dfs([],1,0,[],B)
print('max S with junk budget',B,':',best[0],''.join(map(str,best[1])))
