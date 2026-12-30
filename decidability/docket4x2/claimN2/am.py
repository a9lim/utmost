# abstract machine: stack S over {a,b}, particle with input x, or wave (q, w)
import sys, itertools
from g import words, norm
def run(v, maxsteps=10**6, log=None):
    S=[]; mode='P'; x=norm(v); q=None; w=None; growths=0
    for t in range(maxsteps):
        if mode=='P':
            if x=='' : return ('X','rr',growths)
            if x=='1101': return ('X','gl',growths)
            if x[0]=='0': S.append('a'); x=x[1:]; continue
            if x[:2]=='11': S.append('b'); x=x[2:]; continue
            # 10.. or 1
            if x=='1':
                growths+=1
                if log is not None: log.append(('G',''.join(S)))
            else:
                if log is not None: log.append(('b',''.join(S),x))
            mode='W'; q='B'; w='1101'+x[2:]; continue
        else:
            if not S: return ('R',q,w,growths)
            f=S.pop()
            if f=='a':
                if q=='A': q='B'; w='0'+w
                elif q=='B': q='C'; w='1'+w
                else: q='B'; w='1'+w
            else:
                if q=='A': q='B'; w='11'+w
                elif q=='B': q='A'; w='01'+w
                else:
                    assert w[0]=='1'
                    S.append('a'); mode='P'; x=w[1:]
                    if log is not None: log.append(('r',''.join(S),x))
    return ('fuel',)
if __name__=='__main__':
    from g import G, growth
    N=int(sys.argv[1]); bad=0
    for v in words(N):
        r=run(v); g=G(v)
        if g[0]=='X': ok = r[0]=='X'
        else: ok = r[0]=='R' and r[1]==g[0] and norm(r[2])==norm(g[1]) and r[3]==growth(v,g)
        if not ok:
            bad+=1
            if bad<5: print(v,r,g)
    print('bad',bad)
