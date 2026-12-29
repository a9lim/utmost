import sys, random
from rec import Ret, norm
def chain(v, maxlen=10000):
    out=[]
    t='11'+norm(v)
    for _ in range(maxlen):
        t=norm(t); out.append(t)
        if t in ('11','111101'): return out,'closed-end'
        u=t[2:]
        if u.startswith('0'): t='11'+u[1:]; continue
        if u.startswith('10') or u=='1': return out,'ret'
        # 11
        r=Ret('11'+u[2:])
        if r[0]=='closed': t='11'+u[2:]; continue
        s,w=r
        if s in 'AB': return out,'ret'
        w=norm(w); t='1'+w
    return out,'long'
if __name__=='__main__':
    random.seed(int(sys.argv[1]))
    for it in range(int(sys.argv[2])):
        v=''.join(random.choice('01') for _ in range(int(sys.argv[3])))
        out,res=chain(v)
        if len(out)>8:
            print(res)
            prev=None
            for t in out:
                print('   %3d'%len(t), t)
