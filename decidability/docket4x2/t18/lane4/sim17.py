import random, sys
# T17 = 1LA0LB_0LC---_0RA1RD_1LD0RC ; states A0 B1 C2 D3
T = {(0,0):(1,-1,0),(0,1):(0,-1,1),(1,0):(0,-1,2),(1,1):None,
     (2,0):(0,1,0),(2,1):(1,1,3),(3,0):(1,-1,3),(3,1):(0,1,2)}
def run(tape, pos, q, fuel=100000, trace=None):
    t = dict(enumerate(tape)); lo, hi = 0, len(tape)-1
    for step in range(fuel):
        s = t.get(pos,0)
        if trace is not None: trace.append((q,pos,dict(t)))
        a = T[(q,s)]
        if a is None: return 'halt', step, t, lo, hi
        w,d,q2 = a; t[pos]=w; pos+=d; q=q2
        lo=min(lo,pos); hi=max(hi,pos)
    return 'fuel', fuel, t, lo, hi
def word(t, a, b): return ''.join(str(t.get(i,0)) for i in range(a,b+1))
if __name__ == '__main__':
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    for _ in range(5):
        n = random.randint(6,14)
        tape = [random.randint(0,1) for _ in range(n)]
        q = random.randint(0,3); pos = random.randint(0,n-1)
        tr=[]
        res = run(tape,pos,q,fuel=400,trace=tr)
        print(res[0], res[1], ''.join(map(str,tape)), 'q',q,'pos',pos)
