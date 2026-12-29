import sys, random, collections, itertools; sys.path.insert(0,'.')
from tm import *
M='---1LB_1LC1RD_1RD0LD_1LA0RB'
closed=['B:.*0[0]','C:.*[0]1','D:.*1[1]']
watch=['C:[0].*']
def vword(c):
    q,rest=c.split(':'); l,r=rest.split('['); h,r=r.split(']'); return r.rstrip('0')
def runs(x): return [len(r) for r in x.split('0')]
def cseq(s):
    out=[]
    for ev in run(M,s,10**6,closed,watch):
        out.append(vword(ev[2]) if ev[0]=='visit' else ev[0].upper())
    return out
def feats(v):
    rs=runs(v)
    return {'Z':v.count('0'),'len':len(v),'00':v.count('00'),
            'nonsix':sum(1 for r in rs[1:] if r!=6),
            'odd':sum(1 for r in rs if r%2),
            'Zns': sum(1 for i,r in enumerate(rs[:-1]) if not (i>0 and r==6)),
           }
if __name__=='__main__':
    random.seed(7); bad=collections.Counter(); tot=0; ex=collections.defaultdict(list)
    for t in range(3000):
        n=random.randint(4,26); w=''.join(random.choice('01') for _ in range(n))
        for s in ['B:[0]'+w,'C:[0]1'+w]:
            cs=cseq(s)
            vs=[c for c in cs if c not in('HALT','CLOSED','FUEL')]
            for a,b in zip(vs,vs[1:]):
                tot+=1; fa,fb=feats(a),feats(b)
                for k in fa:
                    if fb[k]>fa[k]: bad[k]+=1; ex[k].append((a,b))
    print(tot,dict(bad))
    for k in ex:
        for a,b in ex[k][:4]: print(k, runs(a),'->',runs(b))
