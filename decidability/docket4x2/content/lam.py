import sys, itertools, collections, os
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'edges.py')).read().split("print('-- stratified")[0].replace("for name,f in cands.items():","for name,f in []:"))
st={}
for p in os.environ.get('STRATA','').split(','):
    if p: a,b=p.split(':'); st[S.index(a)]=int(b)
def mu(lam):
    return lambda q,w: sum(x*lam**i for i,x in enumerate(w))
def muf(lam):  # far end weighted highest... near-first index i: weight lam^(len-1-i)
    return lambda q,w: sum(x*lam**(len(trim(w))-1-i) for i,x in enumerate(trim(w)))
for name,f in [('lam%.2f'%l,mu(l)) for l in (1.5,2,2.5,3,4,6)]:
    bad=[e for e in E if not ((st.get(e[3],9)<st.get(e[0],9)) or (st.get(e[3],9)==st.get(e[0],9) and f(e[3],e[4])<f(e[0],e[1])))]
    print('  %-8s bad %d'%(name,len(bad)), ' '.join('%s:%s->%s:%s'%(S[b[0]],''.join(map(str,b[1])),S[b[3]],''.join(map(str,b[4]))) for b in bad[:4]))
def strip1(w):
    k=0
    while k<len(w) and w[k]==1: k+=1
    return w[k:],k
def valn(w): return sum(x<<i for i,x in enumerate(w))
def mk(strip_states, mode):
    def f(q,w):
        w=trim(w)
        if q in strip_states:
            u,k=strip1(w)
            return (valn(u)*2**0, k) if mode=='lex' else (valn(u),)
        return (valn(w),0)
    return f
for ss in ([S.index('D')],[S.index('D'),S.index('A')]):
    f=mk(ss,'lex')
    bad=[e for e in E if not ((st.get(e[3],9)<st.get(e[0],9)) or (st.get(e[3],9)==st.get(e[0],9) and f(e[3],e[4])<f(e[0],e[1])))]
    print('  strip on %s: bad %d'%(''.join(S[q] for q in ss),len(bad)), ' '.join('%s:%s->%s:%s'%(S[b[0]],''.join(map(str,b[1])),S[b[3]],''.join(map(str,b[4]))) for b in bad[:5]))
