# usage: python3 cycletypes.py N G  (as measure.py exh N G)
# Cycle types A-D (units passed j, sea or interior turn) and the right sweep's shape, exhaustive.
import sys, collections
sys.path.insert(0, __import__('os').path.dirname(__file__))
import measure as M
N,G=int(sys.argv[1]),int(sys.argv[2])
st=collections.Counter(); dphi=collections.defaultdict(collections.Counter)
for mask in range(1,1<<(N-2)):
    I,R,rt=M.types(0,[2+i for i in range(N-2) if mask>>i&1])
    for g in range(2,G+1):
        if (g%2==1)!=(rt==0): continue
        H=R+g
        for x in M.heads(0,H,I):
            L=0
            W={i:0 for i in range(L-M.PAD,L+1)}; W.update(dict(I)); W.update({i:0 for i in range(H,H+M.PAD)})
            res,ev=M.left_sweep(W,x)
            if res[0]=='halt': continue
            units=[e for e in ev if e[0] in ('LB1','LC1')]; turn=ev[-1]
            j=len(units); sea = turn[0]=='LC0' and turn[1]<=L
            Wb=dict(W)
            x1=M.right_sweep(W,res[1])
            L1,H1,I1=M.interior(W,L-M.PAD,H+M.PAD)
            # walls passed by the right sweep (converted): count keys >= s that changed
            s=res[1]; passed=sum(1 for k in Wb if k>=s and Wb[k]==1 and k<x1-1)
            S = H1!=H
            typ=('B' if sea else 'A') if j else ('D' if sea else 'C')
            if j:
                q,kind=units[-1][1],units[-1][0]
                exp = q if kind=='LB1' else q-2
                if sea and kind=='LC1' and q-3==L: exp=L+1
                st[(typ,'x1 as predicted',x1==exp,'passed',passed)]+=1
            else:
                st[(typ,'S' if S else 'R1 in U','passed>0' if passed else 'passed 0')]+=1
            p0=M.phi(L,H,I,x); p1=M.phi(L1,H1,I1,x1)
            dphi[(typ,turn[0] if not sea else 'sea', 'S' if S else '')][p1-p0]+=1
for k in sorted(st,key=str): print(k,st[k])
for k in sorted(dphi,key=str): print(k,sorted(dphi[k].items()))
