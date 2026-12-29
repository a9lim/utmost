"""The left pass of #34 as a transducer: arrival at x (first time the head is at x) in state S
with window W = cells x+1..x+K to the right; the run until arrival at x-1. Reports the reachable
(S, W) set and the farthest right an excursion reads, for left passes over random no-00 words."""
import sys, random, collections
from vis import *
T=parse(M34)
def left_pass(left, rest, K, start):
    # tape: left word (input), then the start configuration: the right pass has just ended:
    # we build the start as an actual visit: B:[0] left_word_original ... simpler: run a real visit.
    pass
def visit_trace(w):
    """Run one left-end visit from B:[0]w; yield (pos, state, tape snapshot) at each first arrival
    at a new leftmost-since-turn position during the final left pass. Simpler: record every step."""
    tape=bytearray(len(w)+400); off=200
    for i,c in enumerate(w): tape[off+1+i]=int(c)
    pos=off; q=1; steps=[]
    n=0
    while True:
        s=tape[pos]
        steps.append((pos,q))
        if n>0 and q==1 and s==0 and not any(tape[:pos]): return steps,tape,off,'V'
        a=T[q,s]
        if a is None: return steps,tape,off,'H'
        wr,d,nq=a; tape[pos]=wr; pos+=d; q=nq; n+=1
        if n>10**6: return steps,tape,off,'F'
        if q==1 and tape[pos]==0 and tape[pos-1]==0 and not any(tape[pos:]) : return steps,tape,off,'C'
if __name__=='__main__':
    random.seed(1)
    # For each visit: find the last right pass end (the point where the final left pass starts):
    # track excursions: for each step in left mode (states C, A, or B/D entered from the right),
    # measure how far right of the current leftmost-arrival point the head goes before arriving
    # one cell further left.
    mx=collections.Counter()
    for t in range(3000):
        n=random.randint(5,40)
        w='110'+''.join(random.choice(['1','1','10','110','11','0']) for _ in range(n)); w=w.rstrip('0')
        steps,tape,off,end=visit_trace(w)
        # positions: find the global max position reached (end of rightmost right pass)
        P=[p for p,q in steps]
        imax=max(range(len(P)),key=lambda i:P[i])
        # after imax, track running minimum (arrival points) and excursions beyond it
        best=P[imax]; worst=0
        for p in P[imax:]:
            if p<best: best=p
            worst=max(worst,p-best)
        mx[worst]+=1
    print('max excursion right of the arrival point, after the rightmost point:',sorted(mx.items()))
