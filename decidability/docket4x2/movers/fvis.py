"""fvis.py SPEC CAP L... : for each start of L cells (all states, all head positions), run to halt or CAP
steps; count visits to the right frontier (head on a blank, right half blank) and the left frontier, by
state. Prints, per L, for halting runs the max visits, and for capped runs the max visits and how late the
last right/left visit was."""
import sys, itertools
from sim import parse
spec=sys.argv[1]; cap=int(sys.argv[2]); tm=parse(spec)
for L in map(int,sys.argv[3:]):
    hmaxR=hmaxL=0; cmaxR=cmaxL=0; lastR=lastL=0; nh=nc=0; worstR=None
    for bits in itertools.product((0,1),repeat=L):
        for h in range(L):
            for q in range(4):
                tape=[0]*(2*cap+L+4); off=cap+2
                for i,b in enumerate(bits): tape[off+i]=b
                lo=off+min([i for i,b in enumerate(bits) if b]+[L]); hi=off+max([i for i,b in enumerate(bits) if b]+[-1])
                pos=off+h; qq=q; vR=vL=0; lR=lL=0; t=0; halted=False
                while t<cap:
                    x=tape[pos]
                    if x==0 and pos>hi: vR+=1; lR=t
                    if x==0 and pos<lo: vL+=1; lL=t
                    tr=tm[qq,x]
                    if tr is None: halted=True; break
                    w,d,q2=tr; tape[pos]=w
                    if w:
                        if pos>hi: hi=pos
                        if pos<lo: lo=pos
                    pos+=d; qq=q2; t+=1
                if halted:
                    nh+=1
                    if vR>hmaxR: hmaxR=vR; worstR=('ABCD'[q],bits,h,t)
                    hmaxL=max(hmaxL,vL)
                else:
                    nc+=1; cmaxR=max(cmaxR,vR); cmaxL=max(cmaxL,vL); lastR=max(lastR,lR); lastL=max(lastL,lL)
    print(f"L={L}: halt {nh}: max R {hmaxR} L {hmaxL} (worst R {worstR}); capped {nc}: max R {cmaxR} L {cmaxL}, last R at {lastR}, last L at {lastL}")
