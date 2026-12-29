from strip import *
import random, collections
random.seed(9)
def has101(w): return any(w[i]==1 and w[i+1]==0 and w[i+2]==1 for i in range(len(w)-2))
def S(w): return ''.join(map(str,w))
def F(w):
    r=dv(w,edge=True); return r[1] if r[0]=='V' else None
def check(pre, suffix, N=400, maxj=3):
    found=collections.Counter()
    for it in range(N):
        L=random.randint(1,12); y=[1]+[random.randint(0,1) for _ in range(L-1)]+pre
        if has101(y+suffix): continue
        w=y+suffix; r=F(w)
        its=[y]
        for j in range(maxj):
            nx=F(its[-1])
            if nx is None: break
            its.append(nx)
        if r is None:
            found[('E', len(its))]+=1; continue
        key=('none',)
        for j in range(1,len(its)):
            c=its[j]
            for cut in range(0,4):
                base=c[:len(c)-cut]
                if r[:len(base)]==base:
                    key=('j',j,'cut',cut,S(r[len(base):])); break
            if key[0]=='j': break
        found[key]+=1
    return found
for pre,suf in (([0,0],[1]),([0,0],[1,1]),([0,0],[1,1,1]),([1],[0,0,1]),([0],[0,0,1]),([1],[0,0,1,1]),([0],[0,0,1,1,1])):
    print(S(pre),S(suf), check(pre,suf).most_common(5))
