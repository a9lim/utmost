# The GCN recursion on right parts from y (strings over 01 starting with 11), trailing zeros stripped
import sys
sys.setrecursionlimit(100000)
def norm(w): return w.rstrip('0')
def post0(r):
    if r[0]=='closed': return r
    s,w=r
    return {'A':('B','0'+w),'B':('C','1'+w),'C':('B','1'+w)}[s]
calls=[0]
def Ret(t, depth=0):
    t=norm(t); calls[0]+=1
    assert t.startswith('11'), t
    if depth>5000: return ('loop',)
    if t=='11' or t=='111101': return ('closed',)
    if t[2:3]=='0' or len(t)==2:   # 11 0 u
        return post0(Ret('11'+t[3:],depth+1))
    # t starts 111
    if t[3:4]=='0' or len(t)==3:   # 111 0 u
        return ('B', '1101'+t[4:])
    # 1111 u
    r=Ret('11'+t[4:],depth+1)
    if r[0] in ('closed','loop'): return r
    s,w=r
    if s=='A': return ('B','11'+w)
    if s=='B': return ('A','01'+w)
    w=norm(w); assert w.startswith('1'), (t,w)
    return post0(Ret('1'+w,depth+1))
if __name__=='__main__':
    import itertools
    from gcn import gcn
    bad=0; n_ok=0
    for n in range(int(sys.argv[1])+1):
        for R in itertools.product('01',repeat=n):
            t='11'+''.join(R)
            r=Ret(t)
            g=gcn([int(c) for c in R])
            if g[0]=='ret':
                ok = r[0]==g[1] and norm(r[1])==norm(''.join(map(str,g[2])))
            else:
                ok = r[0]=='closed'
            if not ok:
                bad+=1
                if bad<10: print('MISMATCH',t,r,g)
            else: n_ok+=1
    print('ok',n_ok,'bad',bad)
