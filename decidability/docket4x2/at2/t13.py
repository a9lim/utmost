from strip import *
import random, collections
random.seed(7)
def has101(w): return any(w[i]==1 and w[i+1]==0 and w[i+2]==1 for i in range(len(w)-2))
def S(w): return ''.join(map(str,w))
def check(suffix, maxj=4, N=300):
    found=collections.Counter()
    for it in range(N):
        L=random.randint(1,12); y=[1]+[random.randint(0,1) for _ in range(L-1)]
        if has101(y+suffix): continue
        r=dv(y+suffix,edge=True)
        # iterate y
        it_y=[('V',y)]; cur=y
        for j in range(1,maxj+1):
            rr=dv(cur,edge=True)
            if rr[0]!='V': it_y.append((rr[0],None)); break
            cur=rr[1]; it_y.append(('V',cur))
        key=None
        if r[0]!='V':
            # which j gives E?
            for j,(st,c) in enumerate(it_y):
                if st!='V': key=('E@',j); break
            else: key=('E?',)
        else:
            w2=r[1]
            for j,(st,c) in enumerate(it_y):
                if st=='V' and j>0 and w2[:len(c)]==c and len(w2)>=len(c):
                    key=('j',j,S(w2[len(c):])); 
            if key is None: key=('none',)
        found[key]+=1
    return found
for suf in ([0,0,1],[0,0,1,1],[0,0,1,1,1],[1,1],[1,1,1],[0,0,1,0],[0,0,1,0,0],[1,1,0],[1,1,1,1]):
    print(S(suf), check(suf).most_common(6))
