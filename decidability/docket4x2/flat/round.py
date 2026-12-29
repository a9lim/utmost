# round map: from C[1] r with a given left half, run to the next true right turn; report offset and new right half,
# and the leftmost cell visited relative to the start.
import sys, itertools; sys.path.insert(0, '/private/tmp/claude-501/s/108434598446/scratchpad/flat')
from sim import *
M = '---0LB_1LB0LC_1LA0RD_1RD1RC'; tm = parse(M)
def rnd(r, left='', maxsteps=10000):
    tape = {}
    for i, c in enumerate(reversed(left)): tape[-1 - i] = int(c)
    tape[0] = 1
    for i, c in enumerate(r): tape[1 + i] = int(c)
    q = 2; head = 0; prev = 1; minp = 0; ext = 0
    for t in range(maxsteps):
        x = tape.get(head, 0)
        nz = [k for k, v in tape.items() if v]
        if t > 0 and q == 2 and x == 1 and prev == 1:
            hi = max(nz)
            return ('turn', head, ''.join(str(tape.get(c, 0)) for c in range(head + 1, hi + 1)), minp, ext)
        if q == 2 and x == 0 and prev == 3 and all(k < head for k in nz): ext += 1
        if q == 3 and x == 0 and all(k < head for k in nz): return ('glide', head, '', minp, ext)
        if q == 1 and x == 0 and all(k > head for k in nz): return ('lglide', head, '', minp, ext)
        tr = tm[q, x]
        if tr is None: return ('halt', head, '', minp, ext)
        prev = q; w, d, q = tr; tape[head] = w; head += d; minp = min(minp, head)
    return ('cap',)
if __name__ == '__main__':
    for r in sys.argv[1:]:
        print(r, rnd(r, '1' * 30), rnd(r, ''))
