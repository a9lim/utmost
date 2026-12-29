# print position, left window and right half at each true right turn, and mark extensions
import sys; sys.path.insert(0, '/private/tmp/claude-501/s/108434598446/scratchpad/flat')
from sim import *
m = sys.argv[1]; tm = parse(m); start = sys.argv[2]; steps = int(sys.argv[3])
q = ord(start[0]) - 65; body = start[2:]; tape = {}; head = 0; i = 0; pos = 0
while i < len(body):
    if body[i] == '[': head = pos; tape[pos] = int(body[i+1]); i += 3
    else: tape[pos] = int(body[i]); i += 1
    pos += 1
prev = [None]
def cb(t, q, tape, head):
    x = tape.get(head, 0)
    nz = [k for k, v in tape.items() if v]
    lo = min(nz) if nz else head; hi = max(nz) if nz else head
    if q == 2 and x == 1 and prev[0] == 1:
        print('%5d > %4d  %20s C[1] %s' % (t, head, ''.join(str(tape.get(c,0)) for c in range(min(lo,head-20), head))[-20:], ''.join(str(tape.get(c,0)) for c in range(head+1, hi+1))))
    if q == 2 and x == 0 and prev[0] == 3 and all(k < head for k in nz):
        print('%5d EXT %d' % (t, head))
    prev[0] = q
r = run(tm, q, tape, head, steps, cb); print(r[0], r[1])
