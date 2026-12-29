"""Real call edges of a side: for each left-entered q and tail w (len <= N), the sub-visits of the
top cell's process, (q', w') with w' the word below at that moment; test candidate measures.
edges.py SPEC SIDE N LANG"""
import sys, os, itertools, collections
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','ind'))
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from vis import mach, S
spec, side, N, lang = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
M = mach(spec, side); T2, m, lent, lf = M
def ok(w):
    s=''.join(map(str,w)).rstrip('0')
    return {'no00':'00' not in s, 'no000':'000' not in s, 'all':True}[lang]
def trim(w):
    w=list(w)
    while w and w[-1]==0: w.pop()
    return tuple(w)
def subs(q,u,steps=200000):
    """sub-visits of the top cell process: list of (q', word below at entry)"""
    tape=list(u)+[0]*64; pos=0; out=[]
    for t in range(steps):
        if pos>=len(tape)-2: tape+= [0]*256
        a=T2[q*2+tape[pos]]
        if a is None: return out,'H'
        w,d,q2=a; tape[pos]=w; npos=pos+d
        if pos==0 and npos==1: out.append((q2,trim(tape[1:])))
        pos=npos; q=q2
        if pos<0: return out,'R'
        if pos>len(u)+200 and lf[q]: return out,'E'
    return out,'?'
def val(w): return sum(x<<i for i,x in enumerate(w))
def valfar(w):
    w=trim(w); return sum(x<<(len(w)-1-i) for i,x in enumerate(w))
cands={
 'val': lambda q,w: val(w),
 'ext': lambda q,w: len(trim(w)),
 'ones': lambda q,w: sum(w),
 'zeros': lambda q,w: len(trim(w))-sum(trim(w)),
}
words=[w for l in range(N+1) for w in itertools.product((0,1),repeat=l) if (not w or w[-1]==1) and ok(w)]
viol=collections.Counter(); eq=collections.Counter(); tot=0; exv={}
E=[]
for q in lent:
    for w in words:
        sv,res=subs(q,w)
        for k,(q2,w2) in enumerate(sv):
            E.append((q,w,k,q2,w2))
for name,f in cands.items():
    bad=[e for e in E if not f(e[3],e[4])<f(e[0],e[1])]
    eqs=[e for e in bad if f(e[3],e[4])==f(e[0],e[1])]
    print('%-6s edges %d  not smaller %d (equal %d)'%(name,len(E),len(bad),len(eqs)), ('e.g. %s:%s -> %s:%s'%(S[bad[0][0]],''.join(map(str,bad[0][1])),S[bad[0][3]],''.join(map(str,bad[0][4])))) if bad else '')
# later sub-visits only
L=[e for e in E if e[2]>0]
print('later sub-visits:',len(L))
for name,f in cands.items():
    bad=[e for e in L if not f(e[3],e[4])<f(e[0],e[1])]
    print('  %-6s not smaller %d'%(name,len(bad)), ('e.g. %s:%s -> %s:%s'%(S[bad[-1][0]],''.join(map(str,bad[-1][1])),S[bad[-1][3]],''.join(map(str,bad[-1][4])))) if bad else '')
print('-- stratified: edges into a state of a lower stratum are free; strata given as STRATA env, e.g. B:0,A:1,D:1')
import os
st={}
for p in os.environ.get('STRATA','').split(','):
    if p: a,b=p.split(':'); st[S.index(a)]=int(b)
for name,f in cands.items():
    bad=[e for e in E if not ((st.get(e[3],9)<st.get(e[0],9)) or (st.get(e[3],9)==st.get(e[0],9) and f(e[3],e[4])<f(e[0],e[1])))]
    print('  %-6s bad %d'%(name,len(bad)), ' '.join('%s:%s->%s:%s'%(S[b[0]],''.join(map(str,b[1])),S[b[3]],''.join(map(str,b[4]))) for b in bad[:3]))
