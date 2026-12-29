# #15 C-walk explorer. tape: dict pos->bit; head h in state C.
# R: T[h]=0: a = run of 1s from h+1; T[h]=1, T[h+1..h+a]=0, T[h+a+1]=1, h+=a+2
# L: T[h]=1: T[h-1]=0 -> halt; else T[h]=T[h-1]=0, h-=3
# closed: R move where everything right of h (after the run) is blank -> grows forever.
import sys
def walk(T, h, maxmoves=100000, stop=None):
    """returns (outcome, T, h, moves). stop(T,h)->bool checked after each move."""
    T = dict(T)
    hi = max([k for k,v in T.items() if v] + [h])
    for mv in range(maxmoves):
        if T.get(h,0) == 0:
            a = 0
            while T.get(h+1+a,0) == 1: a += 1
            # closed: nothing nonblank beyond h+a+1
            if h+a+1 > hi:
                return 'closed', T, h, mv
            T[h] = 1
            for i in range(a): T[h+1+i] = 0
            T[h+a+1] = 1
            hi = max(hi, h+a+1)
            h += a+2
        else:
            if T.get(h-1,0) == 0:
                return 'halt', T, h, mv
            T[h] = 0; T[h-1] = 0
            h -= 3
        if stop and stop(T, h):
            return "stop", T, h, mv+1
    return 'run', T, h, maxmoves
def show(T, h, lo=None, hi=None):
    ks = [k for k,v in T.items() if v] + [h]
    lo = min(ks) if lo is None else lo; hi = max(ks) if hi is None else hi
    s = ''
    for i in range(lo, hi+1):
        c = str(T.get(i,0))
        s += '['+c+']' if i == h else c
    return s
def frontier(r):
    T = {0:0, 1:1, 2:0, 3:0}
    for i,c in enumerate(r): T[4+i] = c
    return T, 0
def isfront(T, h):
    # C on blank, all blank left, then 1 0 0
    if T.get(h,0) != 0: return False
    if any(v for k,v in T.items() if k < h): return False
    return T.get(h+1,0)==1 and T.get(h+2,0)==0 and T.get(h+3,0)==0
