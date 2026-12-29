"""Along chains: the processed front = Y (word after [2,6^k]) up to the last cell that differs from the
original word (absolute alignment: each visit shifts the word start left by 2)."""
import sys, random, collections
from vis import *
from dk import prefix
def chainw(w):
    out=[w]
    while True:
        r=nextvisit(w)
        if r[0]!='V': return out, r[0]
        w=r[1]; out.append(w)
def fronts(w0):
    ws,end=chainw(w0)
    res=[]
    for v,w in enumerate(ws):
        # w index j <-> w0 index j-2v
        sh=2*v
        rs=runs(w); k=prefix(rs); ystart=3+7*k
        # last differing cell
        d=-1
        for j in range(len(w)):
            i=j-sh
            o=w0[i] if 0<=i<len(w0) else '0'
            if o!=w[j]: d=j
        for i in range(len(w0)):
            j=i+sh
            if j>=len(w) and w0[i]=='1': d=max(d,j)
        front=w[ystart:d+1] if d>=ystart else ''
        tail=w[d+1:]
        res.append((runs(w)[:1+k] and k, front, tail))
    return res,end
if __name__=='__main__':
    random.seed(int(sys.argv[2])); sizes=collections.Counter(); shapes=collections.Counter()
    for t in range(int(sys.argv[3])):
        n=int(sys.argv[1])
        w='110'+''.join(random.choice(['1','1','10','110','11']) for _ in range(n)); w=w.rstrip('0')
        res,end=fronts(w)
        for v,(k,f,tl) in enumerate(res[1:]):
            sizes[len(f)]+=1
            shapes[f]+=1
    print(sorted(sizes.items()))
    for f,c in shapes.most_common(40): print(c, repr(f), runs(f) if f else '')
