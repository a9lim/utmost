from harness import *
spec = MACHINES['M3']
for u in (3, 5, 7, 9, 11):
    cs = [cfg_of('B:' + '2' * u + '[1]' + '0' * v + '1') for v in range(0, 15)]
    print(f'u={u}:', brute(spec, cs, 100000000))
# does the non-halting branch settle into a simple pattern?  sample the tape at record-right moments
from tm import parse as p2, run, fmt as f2, parse_cfg
T = p2(spec)
q, tape, pos = parse_cfg('B:22222[1]001')
seen_right = pos; n = 0; out = []
while n < 4000 and len(out) < 14:
    a = T[(q, tape.get(pos, 0))]
    if a is None: break
    w, d, nq = a
    if w: tape[pos] = w
    else: tape.pop(pos, None)
    pos += d; q = nq; n += 1
    if pos > seen_right:
        seen_right = pos
        out.append((n, f2(q, tape, pos)))
for n, s in out: print(n, s)
