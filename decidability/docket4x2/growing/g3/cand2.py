import sys, collections
from cand import *
def fc(y):
    if not y: return 'E'
    f=y[0]
    return f if f<=15 else 'b%d'%(f%4)
C={1:14,2:9,3:5}
def mu(w):
    y,l=Y(w); return 2*l+C.get(fc(y),0)
if __name__=='__main__':
    P=pairs_from(gen(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])))
    bad=collections.Counter(); ex={}
    for a,b in P:
        d=mu(b)-mu(a)
        if d>=0:
            k=(fc(Y(a)[0]),fc(Y(b)[0]),d); bad[k]+=1
            if k not in ex: ex[k]=(runs(a),runs(b))
    print(len(P),'pairs, bad',sum(bad.values()))
    for k,v in bad.most_common(30): print(k,v,ex[k])
