"""How long the real walks that end get, as the word grows (decidability/targets/4x2-macro.md,
section 7). For each side of FILE (machine, side per line) and n = 4, 6, ..., 16: the longest walk
over blanks that halts or escapes, from a right-entered state on a word of length n (60 random
words and 40 planted periodic runs with a random end), up to 10000 steps and 45 s a side.

A certificate of the extent family bounds the steps of a walk outside its glider by a constant
times the word's length: along a level `scale * weight + potential` falls, the weight is at most
a constant times the length, and there are finitely many levels. A side whose walks that end
grow exponentially with n is out of the family's reach whatever the classes.

python3 walkgrowth.py FILE PROCS > out     one line a side: machine, side, the seven maxima
"""
import random, sys, time
from multiprocessing import Pool


# The real walk, tape as a list with the far end first; visits go left (mirrored for side R).
def parse(spec, mirror=False):
    rows=spec.split('_'); m=len(rows)
    T=[[None,None] for _ in range(m)]
    for q,row in enumerate(rows):
        for s in range(2):
            c=row[3*s:3*s+3]
            if c[0]=='-': continue
            d=-1 if c[1]=='L' else 1
            if mirror: d=-d
            T[q][s]=(int(c[0]),d,ord(c[2])-65)
    return T
def left_forever(T,q):
    seen=set()
    while q not in seen:
        seen.add(q)
        a=T[q][0]
        if a is None or a[1]>0: return False
        q=a[2]
    return True
def wstep(T,q,tape,fuel=200000):
    """tape: list of cells, index 0 = far end, tape[-1] nearest cell left of head. Head on blank at
    index len(tape). Returns (status, q, depth, steps) and mutates tape: status 'A' arrival (tape has
    the new cell appended), 'H' halt, 'E' escape, '?' fuel."""
    n=len(tape)
    tape.append(0)
    pos=n; lo=n; t=0
    while t<fuel:
        if pos<0:
            # off the far end: extend at far end
            if left_forever(T,q): return ('E',q,n-lo,t)
            tape.insert(0,0); pos+=1; n+=1; lo+=1
        a=T[q][tape[pos]]
        t+=1
        if a is None: return ('H',q,n-lo,t)
        tape[pos]=a[0]; pos+=a[1]; q=a[2]
        if pos<lo: lo=pos
        if pos==n+1:
            # trim far-end blanks
            k=0
            while k<len(tape) and tape[k]==0: k+=1
            if k: del tape[:k]
            return ('A',q,n-lo,t)
    return ('?',q,n-lo,t)
def walk(T,q,word,maxw=3000,maxlen=3000):
    """word nearest first. returns (fate, walksteps, maxlen, depths list)"""
    tape=list(reversed(word))
    while tape and tape[0]==0: tape.pop(0)
    deps=[]
    for i in range(maxw):
        st,q,dep,t=wstep(T,q,tape)
        deps.append((dep,len(tape)))
        if st!='A': return st,i,deps
        if len(tape)>maxlen: return 'L',i,deps
    return 'R',maxw,deps


class W:
    parse = staticmethod(parse); wstep = staticmethod(wstep); walk = staticmethod(walk)


NS=(4,6,8,10,12,14,16)
def one(row):
    spec,side=row
    T=W.parse(spec,side=='R')
    R=sorted({a[2] for r in T for a in r if a and a[1]>0})
    rnd=random.Random(7); out=[]; t0=time.time()
    for n in NS:
        best=0; cnt=0
        words=[[rnd.randint(0,1) for _ in range(n)] for _ in range(60)]
        for p in ((1,0),(0,1),(1,),(0,),(1,1,0),(0,1,1),(1,0,0),(0,0,1),(1,0,1),(0,1,0)):
            for tl in range(4):
                words.append([p[i%len(p)] for i in range(n-tl)]+[rnd.randint(0,1) for _ in range(tl)])
        for w in words:
            for q in R:
                f,i,deps=W.walk(T,q,w,maxw=10000,maxlen=12000)
                if f in 'HE' and i>best: best=i
                if f=='R': cnt+=1
        out.append('%d'%best)
        if time.time()-t0>45: break
    return '%s\t%s\t%s'%(spec,side,' '.join(out))
if __name__=='__main__':
    rows=[tuple(l.split()[:2]) for l in open(sys.argv[1])]
    with Pool(int(sys.argv[2])) as p:
        for r in p.imap_unordered(one,rows): print(r,flush=True)
