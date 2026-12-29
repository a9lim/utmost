import sys; sys.path.insert(0, '/private/tmp/claude-501/s/108434598446/scratchpad/flat')
from sim import *
m = sys.argv[1]; tm = parse(m)
start = sys.argv[2]  # like C:0101[1]001
q = ord(start[0]) - 65; body = start[2:]
tape = {}; head = 0; i = 0; pos = 0
while i < len(body):
    if body[i] == '[': head = pos; tape[pos] = int(body[i+1]); i += 3
    else: tape[pos] = int(body[i]); i += 1
    pos += 1
mode = sys.argv[3] if len(sys.argv) > 3 else 'all'
def cb(t, q, tape, head):
    x = tape.get(head, 0)
    nz = [k for k, v in tape.items() if v]
    rf = all(k <= head for k in nz) and x == 0 and not (nz and max(nz) == head)
    rf = x == 0 and all(k < head for k in nz)
    lf = x == 0 and all(k > head for k in nz)
    if mode == 'all' or (mode == 'R' and rf) or (mode == 'L' and lf) or (mode == 'turn' and ((q == 2 and x == 1) or (q == 2 and x == 0))):
        print(t, show(tape, head, q), 'RF' if rf else '', 'LF' if lf else '')
r = run(tm, q, tape, head, int(sys.argv[4]) if len(sys.argv) > 4 else 2000, cb)
print(r[0], r[1])
