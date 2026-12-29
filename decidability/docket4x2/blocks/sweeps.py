# Which transitions each sweep of a clean block bouncer uses: a step belongs to the sweep
# heading away from the frontier the head last extended.
import sys, collections
from sim import parse
def sweeps(M, q0, steps):
    T=parse(M); tape={}; q=q0; pos=0; lo=hi=0; last=None
    c={'toL':collections.Counter(),'toR':collections.Counter()}
    for t in range(steps):
        s=tape.get(pos,0); a=T[q,s]
        if a is None: return ('halt',t,c)
        if pos<lo: lo=pos; last='L'
        if pos>hi: hi=pos; last='R'
        if last: c['toR' if last=='L' else 'toL']['ABCD'[q]+str(s)]+=1
        w,d,n=a; tape[pos]=w; pos+=d; q=n
    return ('run',steps,c)
if __name__=='__main__':
    M=sys.argv[1]; q0=int(sys.argv[2]) if len(sys.argv)>2 else 0
    r=sweeps(M,q0,int(sys.argv[3]) if len(sys.argv)>3 else 200000)
    print(r[0],r[1])
    for k,v in r[2].items(): print(k, sorted(v.items()))
