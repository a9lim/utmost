# CTL-style closure for the leveled AM.
# config (S, ctl, w): S over {a,b} (bottom->top), ctl=(mode,q,lev), w over {0,1}.
# left DFA on S read bottom->top; right DFA on w read from far end (right) to head (left).
import sys, itertools
from collections import deque
KL=int(sys.argv[1]); KR=int(sys.argv[2]); T=int(sys.argv[3]); CAP=int(sys.argv[4]); E=int(sys.argv[5]) if len(sys.argv)>5 else 4
# ---- left DFA: (exact, s)
def L0(): return (True,'')
def Lpush(i,f):
    ex,s=i; s2=s+f
    if ex and len(s2)<=KL: return (True,s2)
    return (False,s2[-KL:])
def Lpre(i):
    # list of (f, i') with Lpush(i',f)=i ; and whether i can be empty
    ex,s=i; out=[]
    if ex:
        if s: out.append((s[-1],(True,s[:-1])))
    else:
        f=s[-1]
        out.append((f,(True,s[:-1])))
        for x in 'ab': out.append((f,(False,x+s[:-1])))
    return out
def Lempty(i): return i==(True,'')
def Lall():
    st=[(True,''.join(p)) for k in range(KL+1) for p in itertools.product('ab',repeat=k)]
    st+=[(False,''.join(p)) for p in itertools.product('ab',repeat=KL)]
    return st
# ---- right DFA: reads w reversed. state = (exact or None, prefix window (last KR read), runs tuple)
# runs: list of [bit, len] for first T runs from far end; len capped: exact up to CAP, beyond: CAP + (len-CAP)%2 ... encode as ('>',parity)
def capl(n):
    return n if n<=CAP else ('>', (n-CAP)%2)
def capinc(l):
    if isinstance(l,tuple): return ('>', 1-l[1])
    if l+1<=CAP: return l+1
    return ('>',1)
def R0(): return ('', '', ())   # exact '' ; window ''; runs ()
def Rstep(j,c):
    ex,win,runs=j
    # c is the next symbol read going leftward, i.e. prepended
    ex2 = (c+ex) if (ex is not None and len(ex)<E) else None
    win2 = (c+win)[:KR]
    runs=list(runs)
    if not runs: runs=[(c,1)]; frozen=False
    else:
        last=runs[-1]
        if last=='F': pass
        elif last[0]==c: runs[-1]=(c,capinc(last[1]))
        else:
            if len(runs)>=T: runs.append('F')
            else: runs.append((c,1))
    return (ex2,win2,tuple(runs))
def Rword(w):
    j=R0()
    for c in reversed(w): j=Rstep(j,c)
    return j
# build right DFA reachable states and predecessor map
from collections import defaultdict
rs={R0()}; dq=deque([R0()]); pre=defaultdict(set)
while dq:
    j=dq.popleft()
    for c in '01':
        k=Rstep(j,c); pre[(k,c)].add(j)
        if k not in rs:
            rs.add(k); dq.append(k)
            if len(rs)>2_000_000: print('right DFA too big'); sys.exit()
print('right states',len(rs), file=sys.stderr)
def Rpre(j,c): return pre[(j,c)]
def Rprep(j,out):
    for c in reversed(out): j=Rstep(j,c)
    return j
def first(j,k):
    ex,win,runs=j
    return win[:k]
def succ(c):
    i,ctl,j=c; mode,q,l=ctl
    out=[]
    if mode=='P':
        ex=j[0]
        if ex=='' or ex=='1101': return []
        if ex=='1':
            if l==1: return ['FAIL']
            return [(i,('W','B',1),Rword('1101'))]
        w2=first(j,2)
        if w2[:1]=='0':
            for j1 in Rpre(j,'0'): out.append((Lpush(i,'a'),('P',None,l),j1))
        elif w2=='11':
            for j1 in Rpre(j,'1'):
                for j2 in Rpre(j1,'1'): out.append((Lpush(i,'b'),('P',None,l),j2))
        elif w2=='10':
            for j1 in Rpre(j,'1'):
                for j2 in Rpre(j1,'0'): out.append((i,('W','B',l),Rprep(j2,'1101')))
        else: raise Exception(('?',c))
        return out
    if Lempty(i): return []
    for f,i2 in Lpre(i):
        if f=='a':
            if q=='A': out.append((i2,('W','B',l),Rprep(j,'0')))
            elif q=='B': out.append((i2,('W','C',l),Rprep(j,'1')))
            else: out.append((i2,('W','B',l),Rprep(j,'1')))
        else:
            if q=='A': out.append((i2,('W','B',l),Rprep(j,'11')))
            elif q=='B': out.append((i2,('W','A',l),Rprep(j,'01')))
            else:
                c0=first(j,1)
                for j1 in Rpre(j,c0): out.append((Lpush(i2,'a'),('P',None,l),j1))
    return out
init=[(i,('W','B',0),Rword('1101')) for i in Lall()]
seen={c:None for c in init}; dq=deque(init); fail=None
while dq:
    c=dq.popleft()
    for d in succ(c):
        if d=='FAIL': fail=c; break
        if d not in seen: seen[d]=c; dq.append(d)
    if fail: break
    if len(seen)>5_000_000: print('too many'); break
print('classes',len(seen),'fail',fail is not None)
lv=sum(1 for c in seen if c[1][2]==1); print('level1 classes',lv)
if fail:
    path=[]; c=fail
    while c is not None: path.append(c); c=seen[c]
    print('pathlen',len(path))
    for c in reversed(path[:40]): print(c)
