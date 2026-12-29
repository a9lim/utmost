# T3 ---0LB_1RC0LC_1RD1LD_1LA0RB macro model. Lists nearest first.
# Z l w : D on hd w, [1,1] behind it, then l.  Al1 l r : A on a 1, left l, right r.
# P l w : B on hd w, [0,1,1] behind it, then l.
import sys, random
sys.path.insert(0, __import__('os').path.dirname(__file__))
from sim import parse
M='---0LB_1RC0LC_1RD1LD_1LA0RB'
def hd(l): return l[0] if l else 0
def tl(l): return l[1:]
def lp(l, r):
    """left pass from Al1 l r: ('Z', l', r') at the left turn, or ('halt',)"""
    while True:
        if hd(l)==0: return ('Z', tl(l), r)
        # hd l = 1
        if hd(tl(l))==0: l=l[2:]; r=[1,0]+r; continue          # beta 1 0
        # 1 1 ...
        c3=hd(l[2:])
        if c3==1: l=l[3:]; r=[1,0,0]+r; continue                # delta 1 1 1
        c4=hd(l[3:])
        if c4==1: l=l[4:]; r=[1,1,0,0]+r; continue              # gamma 1 1 0 1
        return ('halt',)
def rp(l, w):
    """right pass from P l w: returns the right turn Al1 l' r'"""
    while True:
        a,b,c=hd(w),hd(tl(w)),hd(w[2:])
        if a==1: return (l and [1,1]+l or [1,1]+l, [1]+w[1:])
        if b==1: l=[1,1]+l; w=w[2:]; continue                   # 0 1
        if c==1: l=[0,1,1]+l; w=w[3:]; continue                 # 0 0 1
        return ([1,1]+l, [1,0,1]+w[3:])                          # 0 0 0 / blank
def bounce(l, w):
    """from Z l w to the next Z, or halt"""
    if hd(w)==0:
        return lp([1]+l, [1]+w[1:])
    l2, r2 = rp(l, w[1:])
    return lp(l2, r2)
def trim(l):
    l=list(l)
    while l and l[-1]==0: l.pop()
    return l
def tm_config(l, w):
    # D on hd w, left [1,1]+l, right tl w
    left=[1,1]+l; tape={}
    for i,x in enumerate(left): tape[-1-i]=x
    tape[0]=hd(w)
    for i,x in enumerate(w[1:]): tape[1+i]=x
    return tape
def simulate_to_next(l, w, T, maxsteps=10**6):
    """run the machine from Z l w until the next Z (A on 1 with 0 or blank left, then turn) — detect the
    configuration D at p with tape[p-1]=1,tape[p-2]=1 reached via the alpha turn: we detect Al1 with 0 left."""
    tape=tm_config(l,w); q=3; pos=0; first=True
    for t in range(maxsteps):
        s=tape.get(pos,0)
        if q==0 and s==1 and tape.get(pos-1,0)==0 and not first:
            return ('A0', tape, pos, t)
        first=False
        a=T[q,s]
        if a is None: return ('halt',)
        wv,d,n=a; tape[pos]=wv; pos+=d; q=n
    return ('timeout',)
if __name__=='__main__':
    T=parse(M); random.seed(2); bad=0; N=int(sys.argv[1]) if len(sys.argv)>1 else 3000
    for trial in range(N):
        l=[random.randint(0,1) for _ in range(random.randint(0,10))]
        w=[random.randint(0,1) for _ in range(random.randint(0,10))]
        m=bounce(l,w)
        # the machine: the first A-on-1-with-0-left after leaving Z.  But mid right pass alpha also fires
        # (the 0 1 zigzag); so compare the full next Z by running the macro model's own steps instead:
        # simulate the machine for a long time and compare the tape at the macro's predicted Z.
        tape=tm_config(l,w); q=3; pos=0
        # run until state D with tape[pos-1]=tape[pos-2]=1 arrived from alpha at the left turn predicted
        if m[0]=='halt':
            # machine must halt within many steps
            r=None
            for t in range(10**5):
                s=tape.get(pos,0); a=T[q,s]
                if a is None: r='halt'; break
                wv,d,n=a; tape[pos]=wv; pos+=d; q=n
            if r!='halt': bad+=1; print('should halt', l, w)
            continue
        _,l2,w2=m
        target=tm_config(l2,w2)  # relative to its own head
        ok=False
        for t in range(10**5):
            s=tape.get(pos,0)
            if q==3:
                # compare the tape around pos with target shifted
                cells={k-pos:v for k,v in tape.items() if v}
                tg={k:v for k,v in target.items() if v}
                if cells==tg: ok=True; break
            a=T[q,s]
            if a is None: break
            wv,d,n=a; tape[pos]=wv; pos+=d; q=n
        if not ok: bad+=1; print('mismatch', l, w, m) if bad<5 else None
    print(N,'checked',bad,'bad')
