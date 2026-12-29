import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from walkabs import table, mirror
spec, side, q0, word = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
T, m = table(mirror(spec) if side == 'R' else spec)
S = 'ABCD'
tape = [int(c) for c in word] + [0]*12; pos = 0; q = S.index(q0)
for i in range(int(sys.argv[5]) if len(sys.argv) > 5 else 80):
    print('%3d %s q=%s  %s' % (i, ''.join(('[%d]' % x) if j == pos else str(x) for j, x in enumerate(tape[:18])), S[q], ''))
    a = T[(q, tape[pos])]
    if a is None: print('halt'); break
    tape[pos] = a[0]; pos += 1 if a[1] == 'L' else -1; q = a[2]
    if pos < 0: print('back', S[q], ''.join(map(str, tape[:18]))); break
