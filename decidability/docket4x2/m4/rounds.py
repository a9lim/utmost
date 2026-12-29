"""M4 visit by rounds: one line per round (from a return-turn B1 -> 0LA to the next), with the turn
cell, the descent's turn cell, whether it hit the far end, and the tape from cell FROM.
usage: rounds.py WORD [FROM]"""
import sys
T = {(0,0):(0,1,0),(0,1):(1,1,1),(1,0):(1,-1,2),(1,1):(0,1,0),(2,0):(1,-1,1),(2,1):(0,-1,3),(3,0):(0,-1,1),(3,1):None}
w = sys.argv[1]; FROM = int(sys.argv[2]) if len(sys.argv) > 2 else 0
t = [int(c) for c in w] + [0] * 80
p = 0; q = 0; start = 0; dturn = None; hit = False; n = 0
def far(): return max([i for i in range(len(t)) if t[i]] or [-1])
while p >= 0:
    a = T[(q, t[p])]
    x, d, q2 = a
    if q == 1 and t[p] == 0:      # B0: descent turn
        dturn = p; hit = hit or p > far()
    if q == 1 and t[p] == 1 and d == 1 and dturn is not None:   # B1 on the return: a return-turn
        t[p] = x
        n += 1
        f = far()
        print('%3d start %2d dturn %2d %s rturn %2d far %2d  %s' % (n, start, dturn, 'HIT' if hit else '   ', p, f, ''.join(map(str, t[FROM:f+1]))))
        start = p + 1; dturn = None; hit = False
        p += d; q = q2; continue
    t[p] = x; p += d; q = q2
f = far()
print('end state', 'ABCD'[q], 'far', f, ''.join(map(str, t[FROM:f+1])))
