# Abstract interpretation of the recursion G over words classified by their K cells nearest
# the frontier (exact below length K). Sound for terminating computations (least fixpoint);
# then a reachable-call analysis with growth-before, sound for all runs.
import sys
K=int(sys.argv[1]); CAP=3
def cls(x): return ('E',x) if len(x)<K else ('L',x[-K:])
def dl(a,c):
    if c[0]=='L': return c
    return cls(a+c[1])
def dls(word,c):
    for a in reversed(word): c=dl(a,c)
    return c
def split1(c):
    # yields (a, class of rest)
    if c[0]=='E':
        x=c[1]
        if x: yield x[0], ('E',x[1:])
    else:
        s=c[1]
        for a in '01': yield a, c
        yield s[0], ('E',s[1:])
def split2(c):
    # yields (ab, class of rest) for v = ab rest, |v|>=2
    if c[0]=='E':
        x=c[1]
        if len(x)>=2: yield x[:2], ('E',x[2:])
    else:
        s=c[1]
        for ab in ('00','01','10','11'): yield ab, c
        for a in '01': yield a+s[0], ('E',s[1:])   # |v| = K+1
        yield s[:2], ('E',s[2:])                   # |v| = K
def norm_ok(c):
    return c[0]=='L' or c[1]=='' or c[1][-1]=='1'
# all classes
import itertools
classes=[('E','')]
for n in range(1,K):
    for p in itertools.product('01',repeat=n):
        x=''.join(p)
        if x[-1]=='1': classes.append(('E',x))
for p in itertools.product('01',repeat=K):
    s=''.join(p)
    if s[-1]=='1': classes.append(('L',s))
def post0(r):
    if r[0]=='X': return r
    q,c,g=r
    if q=='A': return ('B',dl('0',c),g)
    if q=='B': return ('C',c,g)          # C carries the class of w[1:]
    return ('B',dl('1',dl('1',c)),g)
def step(c,Gs):
    out=set()
    if c==('E','') or c==('E','1101'): out.add(('X',)); return out
    # first letter 0
    for a,rest in split1(c):
        if a=='0' and norm_ok(rest):
            for r in Gs.get(rest,()): out.add(post0(r))
        if a=='1' and rest==('E',''):   # v = 1: bounce at the end, growth
            out.add(('B',('E','1101'),1))
    for ab,rest in split2(c):
        if not norm_ok(rest): continue
        if ab=='10':
            g=1 if rest==('E','') else 0
            out.add(('B',dls('1101',rest),g))
        if ab=='11':
            for r in Gs.get(rest,()):
                if r[0]=='X': out.add(r); continue
                q,cw,g=r
                if q=='A': out.add(('B',dls('11',cw),g))
                elif q=='B': out.add(('A',dls('01',cw),g))
                else:
                    for r2 in Gs.get(cw,()):
                        r2=post0(r2)
                        if r2[0]=='X': out.add(r2)
                        else: out.add((r2[0],r2[1],min(CAP,g+r2[2])))
    return out
Gs={c:set() for c in classes}
it=0
while True:
    it+=1; ch=False
    for c in classes:
        n=step(c,Gs)
        if not n<=Gs[c]: Gs[c]|=n; ch=True
    if not ch: break
mg=max((r[2] for c in classes for r in Gs[c] if r[0]!='X'),default=0)
print('K',K,'classes',len(classes),'iters',it,'max return growth',mg)
# reachable calls with growth-before
from collections import deque
seen=set(); dq=deque(); worst=0; parent={}
for c in classes:
    if (c,0) not in seen: seen.add((c,0)); dq.append((c,0)); parent[(c,0)]=None
while dq:
    c,g0=dq.popleft()
    if c==('E','') or c==('E','1101'): continue
    subs=[]
    for a,rest in split1(c):
        if a=='0' and norm_ok(rest): subs.append((rest,g0))
        if a=='1' and rest==('E',''): worst=max(worst,g0+1)
    for ab,rest in split2(c):
        if not norm_ok(rest): continue
        if ab=='10' and rest==('E',''): worst=max(worst,g0+1)
        if ab=='11':
            subs.append((rest,g0))
            for r in Gs.get(rest,()):
                if r[0]=='C': subs.append((r[1],min(CAP,g0+r[2])))
    for s in subs:
        if s not in seen: seen.add(s); parent[s]=(c,g0); dq.append(s)
print('reachable calls',len(seen),'max total growth on any run',worst)
