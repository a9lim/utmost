import sys, random, collections, itertools; sys.path.insert(0,'.')
from tm import *
M='---0LB_1RC0LD_0RB1RB_1LB0LA'; closed=['C:.*[0]','B:.*[0]']; watch=['B:[0].*']
def wv(c):
    q,rest=c.split(':'); l,r=rest.split('['); h,r=r.split(']'); return r.rstrip('0')
def vis(s):
    out=[]
    for ev in run(M,s,10**6,closed,watch):
        out.append(wv(ev[2]) if ev[0]=='visit' else ev[0].upper())
    return out
def lcs(a,b):
    # longest common suffix, aligned by right end? tape positions: w at cells 1..; next visit B at cell 0 or -1?
    n=0
    while n<min(len(a),len(b)) and a[-1-n]==b[-1-n]: n+=1
    return n
if __name__=='__main__':
    random.seed(3); st=collections.Counter(); ex=[]
    for t in range(3000):
        n=random.randint(3,20); w=''.join(random.choice('01') for _ in range(n))
        vs=vis('B:[0]'+w)
        ws=[x for x in vs if x not in ('HALT','CLOSED','FUEL')]
        for a,b in zip(ws,ws[1:]):
            ua=len(a)-lcs(a,b); 
            st[(len(b)-len(a))]+=1
            ex.append((a,b))
    print(sorted(st.items()))
    for a,b in ex[:30]: print(a,'->',b)
