"""tr.py SPEC CFG STEPS [EVERY]: trace a machine from a config `Q:LEFT[HEAD]RIGHT`, printing each
configuration where the head turns (or every EVERY steps)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit
spec, cfg, steps = sys.argv[1], sys.argv[2], int(sys.argv[3])
every = int(sys.argv[4]) if len(sys.argv) > 4 else 0
T = audit.parse(spec)
st, rest = cfg.split(':'); p = rest.index('[')
cells = [int(c) for c in rest.replace('[', '').replace(']', '')]
pad = 200
tape = [0] * pad + cells + [0] * pad; pos = pad + p; q = ord(st) - 65
last = None
def fmt():
    lo = min(pos, next((i for i, x in enumerate(tape) if x), pos))
    hi = max(pos, max((i for i, x in enumerate(tape) if x), default=pos))
    return '%s:%s[%d]%s' % ('ABCD'[q], ''.join(map(str, tape[lo:pos])), tape[pos], ''.join(map(str, tape[pos + 1:hi + 1])))
for i in range(steps):
    a = T[q, tape[pos]]
    if a is None:
        print(i, 'HALT', fmt()); break
    w, d, q2 = a
    if (every and i % every == 0) or (not every and last is not None and d != last):
        print(i, fmt())
    last = d
    tape[pos] = w; pos += d; q = q2
    if pos < 5 or pos > len(tape) - 5:
        tape = [0] * pad + tape + [0] * pad; pos += pad
