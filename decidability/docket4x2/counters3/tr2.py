"""tr2.py SPEC CFG SKIP N: run SKIP steps, then print N turn configurations."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit
spec, cfg, skip, n = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
T = audit.parse(spec)
st, rest = cfg.split(':'); p = rest.index('[')
cells = [int(c) for c in rest.replace('[', '').replace(']', '')]
pad = 2000
tape = [0] * pad + cells + [0] * pad; pos = pad + p; q = ord(st) - 65
last = None; i = 0; shown = 0
def fmt():
    nz = [k for k, x in enumerate(tape) if x]
    lo = min(pos, nz[0] if nz else pos); hi = max(pos, nz[-1] if nz else pos)
    return '%s:%s[%d]%s' % ('ABCD'[q], ''.join(map(str, tape[lo:pos])), tape[pos], ''.join(map(str, tape[pos + 1:hi + 1])))
while shown < n:
    a = T[q, tape[pos]]
    if a is None:
        print(i, 'HALT', fmt()); break
    w, d, q2 = a
    if i >= skip and last is not None and d != last:
        print(i, fmt()); shown += 1
    last = d
    tape[pos] = w; pos += d; q = q2; i += 1
    if pos < 5 or pos > len(tape) - 5:
        tape = [0] * pad + tape + [0] * pad; pos += pad
