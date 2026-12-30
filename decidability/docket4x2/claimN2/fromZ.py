# run abstract machine from (Z, B-wave, '1101') for all Z over {a,b} up to length n
import sys, itertools
from collections import Counter
def runZ(Z, w='1101', q='B', maxsteps=10**6, log=None):
    S=list(Z); mode='W'; x=None; growths=0
    for t in range(maxsteps):
        if mode=='P':
            if x=='' : return ('X','rr',growths)
            if x=='1101': return ('X','gl',growths)
            if x[0]=='0': S.append('a'); x=x[1:]; continue
            if x[:2]=='11': S.append('b'); x=x[2:]; continue
            if x=='1':
                growths+=1
                if log is not None: log.append(('G',''.join(S)))
            else:
                if log is not None: log.append(('b',''.join(S),x))
            mode='W'; q='B'; w='1101'+x[2:]; continue
        else:
            if not S: return ('R',q,growths)
            f=S.pop()
            if f=='a':
                if q=='A': q='B'; w='0'+w
                elif q=='B': q='C'; w='1'+w
                else: q='B'; w='1'+w
            else:
                if q=='A': q='B'; w='11'+w
                elif q=='B': q='A'; w='01'+w
                else:
                    S.append('a'); mode='P'; x=w[1:]
                    if log is not None: log.append(('r',''.join(S),x))
    return ('fuel',)
if __name__=='__main__':
    n=int(sys.argv[1]); c=Counter(); ex={}
    for k in range(n+1):
        for Z in itertools.product('ab',repeat=k):
            Z=''.join(Z)
            if Z.endswith('ba'): continue
            r=runZ(Z); c[r]+=1; ex.setdefault(r,Z)
    for k in sorted(c,key=str): print(k,c[k],ex[k])
