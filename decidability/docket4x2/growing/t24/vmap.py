from sim import *
U='00010'
def strip(w):
    k=0
    while w.startswith(U,5*k): k+=1
    return k,w[5*k:]
def nxt(R,k=2):
    r=run_visit(U*k+R)
    if r[0]!='V': return r[0]
    k2,R2=strip(r[1]); return (k2-k,R2)
if __name__=='__main__':
    import sys
    from itertools import product
    N=int(sys.argv[1])
    for n in range(N+1):
        for ws in product('01',repeat=n):
            R=''.join(ws)
            if R and R[-1]=='0': continue
            if R.startswith(U): continue
            print(R or '-', nxt(R))
