import sys, itertools
from t3macro import bounce, trim
from t3gaps import runs, gaps
def cells(g):  # gap word -> right word starting with the D's 1
    w=[1]
    for z in g: w+= [0]*z+[1]
    return w
def clean(l,w):
    w=trim(w)
    return not trim(l) and len(w)%5==3 and w==[1,0,1,0,0]*(len(w)//5)+[1,0,1]
N=int(sys.argv[1])
for n in range(0,N+1):
    best=0; arg=None; hist={}
    for g in itertools.product((1,2),repeat=n):
        l=[]; w=cells(g); k=0
        while True:
            if clean(l,w): r='c'; break
            m=bounce(l,w)
            if m[0]=='halt': r='h'; break
            _,l,w=m; l=trim(l); w=trim(w); k+=1
        hist[r]=hist.get(r,0)+1
        if k>best: best=k; arg=''.join(map(str,g))
    print(n, best, arg, hist, flush=True)
