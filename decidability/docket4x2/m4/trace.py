"""Machine trace of M4's A visit on a word (near cell first), printing the tape at each turn
from moving deeper to moving back (a 'round'), with the head position.  usage: trace.py WORD [every]"""
import sys
T = {(0,0):(0,1,0),(0,1):(1,1,1),(1,0):(1,-1,2),(1,1):(0,1,0),(2,0):(1,-1,1),(2,1):(0,-1,3),(3,0):(0,-1,1),(3,1):None}
w = sys.argv[1]
t = [int(c) for c in w] + [0]*60
p = 0; q = 0; prev = 1; step = 0
far0 = len(w)
while p >= 0:
    a = T[(q, t[p])]
    if a is None: print('halt'); break
    x, d, q2 = a
    if prev == 1 and d == -1:
        last = max(i for i in range(len(t)) if t[i]) if any(t) else -1
        s = ''.join(map(str, t[:last+1]))
        print('%5d p=%2d %s %s' % (step, p, 'ABCD'[q], s[:p] + '[' + s[p:p+1] + ']' + s[p+1:]) + ('  FAR' if p == last and q == 1 else ''))
    t[p] = x; p += d; q = q2; prev = d; step += 1
    if p > far0 + 40: print('deep'); break
print('end', step, 'ABCD'[q] if p < 0 else '', ''.join(map(str, t)).rstrip('0'))
