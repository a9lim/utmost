# T3 bounce as a one-pass rewrite on the virtual gap word V (rho in G-form) with a head index.
# V is a list over {0,1,2}; h = index where gam starts (V[:h] is the virtual rho part, V[:h] starts with 2).
import random
from rg import bounce
def to_v(rho,gam):
    s=[]
    for i in range(len(rho)-1,0,-1): s+=[2]+[1]*((rho[i]-2)//2)
    r=rho[0] if rho else 0
    s+=[2]+[1]*(r//2)
    return s+list(gam), len(s)
def from_v(V,h):
    # segments of V[:h]: each starts with 2
    L=V[:h]; segs=[]
    for x in L:
        if x==2: segs.append(0)
        else: segs[-1]+=1
    rho=[2+2*n for n in segs]; rho[-1]-=2
    rho=rho[::-1]
    if rho==[0]: rho=[]
    return rho, V[h:]
def vbounce(V,h):
    # right pass: first wall at or after h
    w=h
    while w<len(V) and V[w]!=0: w+=1
    wall=w<len(V)
    # segments of V[:w]: list of (start index, n)
    segs=[]
    for i in range(w):
        if V[i]==2: segs.append([i,0])
        else: segs[-1][1]+=1
    rest=V[w+1:] if wall else [1]
    out=[]; carry=0; j=len(segs)-1
    while True:
        n=segs[j][1]; c=2+2*n-carry; q,s=divmod(c,3)
        if s==0:
            left=V[:segs[j][0]]+[1]   # left neighbour gains a 1
            # (if j==0 the left neighbour is the blank: then rho'=[] and V gets a fresh 2)
            if j==0: left=[2]
            nh=len(left)
            return left+[2]*q+out+rest, nh
        if s==1:
            out=[1]+[2]*q+out; carry=0
            if j==0: return [2]+out+rest, 1
        else:
            out=[0]+[2]*(q+1)+out; carry=1
            if j==0: return None
        j-=1
def _test():
    random.seed(3); bad=0
    for t in range(20000):
        rho=[2*random.randint(1,5) for _ in range(random.randint(0,4))]
        if rho and random.random()<0.5: rho[0]=2*random.randint(0,5)
        gam=[random.choice((0,1,2)) for _ in range(random.randint(0,10))]
        a=bounce(rho,gam)
        V,h=to_v(rho,gam); b=vbounce(V,h)
        if (a is None)!=(b is None): bad+=1; continue
        if a is None: continue
        if to_v(*a)!=b: bad+=1
    print('bad',bad)
if __name__=='__main__': _test()
