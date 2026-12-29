import itertools, frontev as front, sys
best=0
res_hist={}
for nz in range(1,5):
    for gaps in itertools.product(range(0,5),repeat=nz+1):
        cells=[1,1]
        for i,g in enumerate(gaps):
            cells+=[0,1,0]*g
            if i<nz: cells+=[1]
        res,t,ev=front.runone(0,cells+[0,0],len(cells)+1,N=2000000,off=1500)
        n=len(ev); res_hist[(res,n)]=res_hist.get((res,n),0)+1
        if n>=best:
            best=n; print(n,res,t,gaps,[e[0] for e in ev]); sys.stdout.flush()
print(sorted(res_hist.items()))
