"""Trace any sweep table step by step on one row.
trace.py spec n row [rounds] [pad]   (row as 0/1 string; pad=1 puts a 1 left)"""
import sys
spec, n, row = sys.argv[1], int(sys.argv[2]), sys.argv[3]
R = int(sys.argv[4]) if len(sys.argv) > 4 else 3
pad = len(sys.argv) > 5 and sys.argv[5] == '1'
def table(spec):
    t = {}
    for q, part in enumerate(spec.split('_')):
        for s in range(n):
            a = part[3 * s:3 * s + 3]
            t[(q, s)] = None if a == '---' else (int(a[0]), 1 if a[1] == 'R' else -1, 'ABCDEFGH'.index(a[2]))
    return t
T = table(spec)
if pad: row = '0' + row
tape = {i: (2 if c == '1' else 1) for i, c in enumerate(row)}
h, q, r = 0, 0, 0
for step in range(2000):
    lo = min([k for k, v in tape.items() if v] + [h]); hi = max([k for k, v in tape.items() if v] + [h])
    s = ''.join(('[' if i == h else '') + str(tape.get(i, 0)) + (']' if i == h else '') for i in range(min(lo, h) - 1, max(hi, h) + 2))
    print('%4d %s %s' % (step, 'ABCDEFGH'[q], s))
    a = T[(q, tape.get(h, 0))]
    if a is None: print('HALT'); break
    w, d, q2 = a
    prev = h
    tape[h] = w; h += d; q = q2
    if q == 0 and d == 1 and tape.get(prev, 0) == 0 and all(tape.get(k, 0) == 0 for k in range(min(tape), h)):
        r += 1; print('---- round', r)
        if r >= R: break
