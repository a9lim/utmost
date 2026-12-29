import sys, itertools, collections
from fast import T, in_closed
def frontier_tapes(L, cap=2*10**6):
    ones={i for i,c in enumerate(L) if c=='1'}
    head=len(L); q=3; out=[]; lo=0; mn=head
    for t in range(cap):
        x=1 if head in ones else 0
        mn=min(mn,head)
        hi1=max(ones) if ones else -10**9
        if q==3 and x==0 and head>hi1:
            out.append((t,frozenset(ones),head,mn)); mn=head
        if ones and head<=min(ones)+2 and in_closed(q,{k:1 for k in ones if k<=head+3},head,min(ones)): return out,'closed'
        if not ones and in_closed(q,{},head,None): return out,'closed'
        tr=T[q][x]
        if tr is None: return out,'halt'
        w,d,q=tr
        if w: ones.add(head)
        else: ones.discard(head)
        head+=d
    return out,'cap'
def firstdiff(a,b):
    s=sorted(a^b)
    return s[0] if s else None
if __name__=='__main__':
    N=int(sys.argv[1])
    viol=collections.Counter(); tot=0; ex=[]
    for n in range(N+1):
        for bits in itertools.product('01',repeat=n):
            L=''.join(bits)
            o,r=frontier_tapes(L)
            for i in range(1,len(o)):
                a=o[i-1][1]; b=o[i][1]; fd=firstdiff(a,b); tot+=1
                if fd is None: viol['same']+=1; continue
                if fd in b: viol['up']+=1
                else:
                    viol['down']+=1
                    if len(ex)<10: ex.append((L,i,fd,o[i][3]))
                # first diff vs leftmost visited in excursion
                if fd < o[i][3]: viol['fd<min']+=1
    print(tot, viol); print(ex)
