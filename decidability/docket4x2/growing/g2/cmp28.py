import sys, random; sys.path.insert(0,'.')
from tm import *
A='---1LB_1LC1RD_1RD0LD_1LA0RB'; B='---1LB_1LC1RD_1RA0LD_1LA0RB'
def outcome(M,s,N=200000):
    T=parse(M); q,tape,pos=pcfg(s)
    for n in range(N):
        a=T[q,tape.get(pos,0)]
        if a is None: return ('H',n,show(q,tape,pos))
        w,d,nq=a; tape[pos]=w; pos+=d; q=nq
    return ('F',N,None)
random.seed(4); same=diff=0; ex=[]
for t in range(3000):
    n=random.randint(1,18); w=''.join(random.choice('01') for _ in range(n)); k=random.randint(0,n)
    st=random.choice('ABD')
    s=st+':'+w[:k]+'['+random.choice('01')+']'+w[k:]
    oa=outcome(A,s,20000); ob=outcome(B,s,40000)
    if oa[0]==ob[0] and (oa[0]!='H' or oa[2]==ob[2]): same+=1
    else: diff+=1; ex.append((s,oa,ob))
print(same,diff); print(ex[:5])
