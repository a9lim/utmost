# print the tape at true turns: right turn (C reads 1, came from B), left turn (C reads 0, came from D)
import sys; sys.path.insert(0, '/private/tmp/claude-501/s/108434598446/scratchpad/flat')
from sim import *
m = sys.argv[1]; tm = parse(m); start = sys.argv[2]; steps = int(sys.argv[3]); lo = int(sys.argv[4]); hi = int(sys.argv[5])
q = ord(start[0]) - 65; body = start[2:]; tape = {}; head = 0; i = 0; pos = 0
while i < len(body):
    if body[i] == '[': head = pos; tape[pos] = int(body[i+1]); i += 3
    else: tape[pos] = int(body[i]); i += 1
    pos += 1
prev = [None]
def cb(t, q, tape, head):
    x = tape.get(head, 0)
    nz = [k for k, v in tape.items() if v]
    if q == 2 and x == 1 and prev[0] == 1: print('%5d > %s' % (t, show(tape, head, q, lo, hi)))
    if q == 2 and x == 0 and prev[0] == 3:
        ext = all(k < head for k in nz)
        print('%5d < %s%s' % (t, show(tape, head, q, lo, hi), '  EXT' if ext else ''))
    prev[0] = q
r = run(tm, q, tape, head, steps, cb); print(r[0], r[1])
