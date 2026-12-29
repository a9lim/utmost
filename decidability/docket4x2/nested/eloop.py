# E-loop at the cell level, exhaustive. E(1w): s=B(w); s=0u' -> exit; s=1u', u'=1^j 0 x; e=phi^j(E x); e top 0 -> exit; else loop on e.
import sys, itertools, collections
sys.setrecursionlimit(100000)
from words import E, B, phi
def swords(L):
    for bits in itertools.product((0,1),repeat=L-2):
        w=(1,)+bits+(1,) if L>=2 else (1,)
        if any(w[i]==0 and w[i+1]==0 for i in range(L-1)): continue
        yield list(w)
def trace(y):
    steps=[]
    while True:
        n=len(y)
        w=y[1:]
        s=B(w); o=len(s)-len(w)
        if s[0]==0: return steps,'X0'
        u=s[1:]
        j=0
        while j<len(u) and u[j]==1: j+=1
        if j==len(u): return steps,'H'   # D(1^j) halts
        x=u[j+1:]
        ex=E(x)
        if ex is None: return steps,'H'
        g=len(ex)-len(x)
        e=list(ex)
        for _ in range(j): e=phi(e)
        steps.append(dict(n=n,o=o,j=j,xl=len(x),g=g,n2=len(e)))
        if e[0]==0: return steps,'X1'
        y=e
L=int(sys.argv[1])
over=collections.Counter(); xover=collections.Counter(); after=collections.Counter(); ex={}
maxsteps=0
for n in range(2,L+1):
    for y in swords(n):
        steps,res=trace(y)
        maxsteps=max(maxsteps,len(steps))
        if not steps: continue
        n0=steps[0]['n']
        over[max(s['n2'] for s in steps)-n0]+=1
        xover[max(s['xl'] for s in steps)-n0]+=1
        for i,s in enumerate(steps):
            d=s['n2']-s['n']
            if d>=0:
                rest=[t['n2']-t['n'] for t in steps[i+1:]]
                key=(d,tuple(rest),res)
                after[key]+=1
                ex.setdefault(key,(y,steps))
print('max loop steps',maxsteps)
print('max_k |y_k+1| - |y_0|:',sorted(over.items()))
print('max_k |x_k| - |y_0|:',sorted(xover.items()))
print('after a non-decreasing step: (d, later deltas, exit):')
for k in sorted(after): print('  ',k,after[k])
