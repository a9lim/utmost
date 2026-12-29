"""Visit times on tails as functions of the word; Hankel ranks.
vtime.py SPEC SIDE N [lang]: lang 'no00' | 'all' | 'no000'"""
import sys, os, itertools
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','ind'))
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from vis import mach, S
spec, side, N = sys.argv[1], sys.argv[2], int(sys.argv[3]); lang = sys.argv[4] if len(sys.argv)>4 else 'no00'
M = mach(spec, side); T2, m, lent, lf = M
def ok(w):
    s=''.join(map(str,w)).rstrip('0')
    if lang=='no00': return '00' not in s
    if lang=='no000': return '000' not in s
    return True
def vt(q,u,steps=100000):
    tape=list(u)+[0]*(steps//2+8); pos=0; n=len(u)
    for t in range(steps):
        a=T2[q*2+tape[pos]]
        if a is None: return ('H',t+1,None)
        w,d,q2=a; tape[pos]=w; pos+=d; q=q2
        if pos<0: 
            e=len(tape)
            while e and tape[e-1]==0: e-=1
            return (S[q],t+1,tuple(tape[:e]))
        if pos>=len(tape)-2: return ('E',t,None)
    return ('?',steps,None)
P=1000000007
def rank(rows):
    rows=[r[:] for r in rows]; rk=0
    if not rows: return 0
    for c in range(len(rows[0])):
        piv=next((i for i in range(rk,len(rows)) if rows[i][c]%P),None)
        if piv is None: continue
        rows[rk],rows[piv]=rows[piv],rows[rk]; inv=pow(rows[rk][c],P-2,P); rows[rk]=[x*inv%P for x in rows[rk]]
        for i in range(len(rows)):
            if i!=rk and rows[i][c]%P:
                f=rows[i][c]; rows[i]=[(a-f*b)%P for a,b in zip(rows[i],rows[rk])]
        rk+=1
    return rk
words=lambda k:[w for l in range(k+1) for w in itertools.product((0,1),repeat=l)]
for q in lent:
    res={}
    for w in words(N):
        if ok(w): res[w]=vt(q,w)
    outs=[]
    for k in range(1,N//2+1):
        X=[x for x in words(k)]; Y=[y for y in words(k)]
        rows=[]; bad=False
        for x in X:
            row=[]
            for y in Y:
                w=x+y
                if w not in res: row.append(0); continue  # non-tail: 0 (as if out of language)
                r=res[w]
                row.append(r[1] if r[0]!='?' else -1)
            rows.append(row)
        outs.append(str(rank(rows)))
    kinds={}
    for w,r in res.items(): kinds[r[0]]=kinds.get(r[0],0)+1
    print(S[q], 'time Hankel ranks', ' '.join(outs), kinds)
print('-- Nerode classes of the return state (rows: near prefix x; columns: far suffix y), and of growth')
for q in lent:
    res={}
    for w in words(N):
        if ok(w): res[w]=vt(q,w)
    outs=[]; gouts=[]
    for k in range(1,N//2+1):
        X=words(k); Y=words(N-k)
        rows=set(); grows=set()
        for x in X:
            rows.add(tuple(res[x+y][0] if (x+y) in res else '-' for y in Y))
            grows.add(tuple(((len(res[x+y][2]) if res[x+y][2] is not None else -9) - len(x+y)) if (x+y) in res and res[x+y][2] is not None else '-' for y in Y))
        outs.append(str(len(rows))); gouts.append(str(len(grows)))
    print(S[q], 'state classes by near-prefix length', ' '.join(outs), ' growth classes', ' '.join(gouts))
