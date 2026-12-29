import sys, itertools, collections; sys.path.insert(0,'.')
from tm import *
M='---1LB_1LC1RD_1RD0LD_1LA0RB'
closed=['B:.*0[0]','C:.*[0]1','D:.*1[1]']
def runs(x): return [len(r) for r in x.split('0')]
def I(e):
    if e==2: return '111'
    if e>=6 and e%4==2: return '1'*6+'0'+'1110'*((e-2)//4-1)
    return None
def Im(m):
    if m==3: return '1'*6
    if m>=7 and m%4==3: return '1'*6+'0'+'1110'*((m-3)//4-1)+'111'
    return None
def predict(w):
    rs=runs(w)
    if rs[0]!=2: return ('?','first')
    p=next((i for i,r in enumerate(rs) if r%2),None)
    if p is None: return ('CLOSED',)
    m=rs[p]; a=rs[p+1] if p+1<len(rs) else 0; R=rs[p+2:]
    if m==1: return ('?','m1')
    if m%4==3: ph=0; mm=m
    else: ph=1; mm=m-2
    s=Im(mm)+'1'*a
    for e in reversed(rs[1:p]):
        if e%4==2: img=I(e)
        elif e==0: return ('?','empty')
        else:
            img=I(e-2) if ph==0 else I(e+2); ph^=1
        s=img+s
    if ph==1: return ('HALT',)
    out='110'+s
    if R: out+='0'+'0'.join('1'*r for r in R)
    return ('B',out.rstrip('0'))
def actual(w):
    s='B:[0]'+w
    first=True
    for ev in run(M,s,10**6,closed,['B:[0].*']):
        if ev[0]=='visit':
            if first: first=False; continue
            return ('B',ev[2][5:].rstrip('0'))
        return (ev[0].upper(),)
if __name__=='__main__':
    N=int(sys.argv[1]); stats=collections.Counter(); bad=[]
    for n in range(N+1):
        for bits in itertools.product('01',repeat=n):
            w='110'+''.join(bits)
            if w.endswith('0') and n>0: continue
            p=predict(w); a=actual(w)
            if p[0]=='?': stats['skip:'+p[1]]+=1; continue
            if p==a: stats['ok']+=1
            else: stats['bad']+=1; bad.append((runs(w),p,a))
    print(stats)
    for b in bad[:20]: print(b)
