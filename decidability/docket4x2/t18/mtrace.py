# step-level trace in the two-mode model with rule names
import sys
def mstep(c,mode,p):
    g=lambda i:c.get(i,0)
    if mode=='C':
        a,b=g(p),g(p+1)
        if a==0: c[p+1]=1-b; return 'C1','C',p+2
        elif b==1: c[p]=0;c[p+1]=0; return 'C2','C',p-1
        else: c[p+1]=1; return 'C3','A',p-1
    else:
        if g(p)==0: c[p]=1; return 'A1','A',p-1
        elif g(p-1)==1: return 'A2',None,p
        elif g(p-2)==1: c[p-1]=1; c[p]=0; return 'A3','A',p-3
        else: c[p-1]=1; c[p]=0; return 'A4','C',p
def show(c,mode,p,lo,hi):
    s=''
    for i in range(lo,hi):
        ch='1' if c.get(i,0) else '.'
        if i==p: ch={'1':'I','.':'o'}[ch] if mode=='C' else {'1':'#','.':'_'}[ch]
        s+=ch
    return s
if __name__=='__main__':
    w=sys.argv[1]; mode=sys.argv[2]; p=int(sys.argv[3]); n=int(sys.argv[4])
    c={i:(1 if ch=="1" else 0) for i,ch in enumerate(w)}
    lo,hi=-5,len(w)+5
    for k in range(n):
        line=show(c,mode,p,lo,hi)
        r,mode,p=mstep(c,mode,p)
        print('%4d %s %s'%(k,line,r))
        if mode is None: print('halt');break
