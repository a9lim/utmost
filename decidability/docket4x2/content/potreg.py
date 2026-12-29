import sys, os, itertools, collections, functools
sys.setrecursionlimit(100000)
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'height.py')).read().split("rows=collections")[0])
# pot = h - ext on all tails up to N; Nerode rows
pot={}
for q in lent:
    for w in words: pot[(q,w)]=h(q,w)-len(w)
Wset=set(words)
for q in lent:
    print('state',S[q],'pot values',sorted(collections.Counter(pot[(q,w)] for w in words).items()))
    # near prefix classes: x of length k, y any word with x+y in Wset and len(x+y)<=N
    outn=[];outf=[]
    for k in range(1,N//2+1):
        rows=set()
        for x in itertools.product((0,1),repeat=k):
            row=tuple(pot.get((q,x+y),'-') if (x+y) in Wset else '-' for l in range(0,N-k+1) for y in itertools.product((0,1),repeat=l) if (not y or y[-1]==1))
            if any(r!='-' for r in row): rows.add(row)
        outn.append(len(rows))
        rows=set()
        for y in itertools.product((0,1),repeat=k):
            if y[-1]!=1: continue
            row=tuple(pot.get((q,x+y),'-') if (x+y) in Wset else '-' for l in range(0,N-k+1) for x in itertools.product((0,1),repeat=l))
            if any(r!='-' for r in row): rows.add(row)
        outf.append(len(rows))
    print('   near-prefix classes by k', outn, '  far-suffix classes by k', outf)
