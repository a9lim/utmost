"""evis.py SPEC CAP PAT[,PAT] L... : max visits per run to each exempt pattern (Q:.*w[0] right frontier with
left half ending in w, or Q:[0]w.* left frontier with right half starting with w), halting runs and capped runs
separately, and how late the last visit came in capped runs."""
import sys, itertools
from sim import parse
spec=sys.argv[1]; cap=int(sys.argv[2]); pats=sys.argv[3].split(','); tm=parse(spec)
P=[]
for p in pats:
    qs,body=p.split(':'); qs={ord(c)-65 for c in qs}
    if body.startswith('[0]'): P.append((qs,'L',[int(c) for c in body[3:-2]]))
    else: P.append((qs,'R',[int(c) for c in body[2:-3]]))
for L in map(int,sys.argv[4:]):
    hm=[0]*len(P); cm=[0]*len(P); last=[0]*len(P); nh=nc=0; worst=[None]*len(P)
    for bits in itertools.product((0,1),repeat=L):
        for h in range(L):
            for q in range(4):
                n=2*cap+L+8; tape=[0]*n; off=cap+4
                for i,b in enumerate(bits): tape[off+i]=b
                ones=[off+i for i,b in enumerate(bits) if b]
                lo=min(ones) if ones else n; hi=max(ones) if ones else -1
                pos=off+h; qq=q; v=[0]*len(P); lv=[0]*len(P); halted=False; t=0
                while t<cap:
                    x=tape[pos]
                    if x==0:
                        for k,(qs,side,w) in enumerate(P):
                            if qq in qs and ((side=='R' and pos>hi and all(tape[pos-1-j]==w[len(w)-1-j] for j in range(len(w)))) or (side=='L' and pos<lo and all(tape[pos+1+j]==w[j] for j in range(len(w))))):
                                v[k]+=1; lv[k]=t
                    tr=tm[qq,x]
                    if tr is None: halted=True; break
                    w_,d,q2=tr; tape[pos]=w_
                    if w_:
                        hi=max(hi,pos); lo=min(lo,pos)
                    else:
                        if pos==hi or pos==lo:
                            ones=[i for i in range(n) if tape[i]]
                            lo=min(ones) if ones else n; hi=max(ones) if ones else -1
                    pos+=d; qq=q2; t+=1
                if halted:
                    nh+=1
                    for k in range(len(P)):
                        if v[k]>hm[k]: hm[k]=v[k]; worst[k]=('ABCD'[q],''.join(map(str,bits)),h,t)
                else:
                    nc+=1
                    for k in range(len(P)): cm[k]=max(cm[k],v[k]); last[k]=max(last[k],lv[k])
    print(f"L={L} halt {nh} capped {nc}: "+'; '.join(f"{pats[k]} halt-max {hm[k]} capped-max {cm[k]} last {last[k]} worst {worst[k]}" for k in range(len(P))))
