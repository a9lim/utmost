"""Step-level trace of T10 printed at A1 moments (sweep starts) and crossings."""
import sys
from fresh import T, PATS, audit, tstr
def parsecfg(s):
    q = 'ABCD'.index(s[0]); body = s[2:]; i = body.index('[')
    cells = [int(c) for c in body[:i]] + [int(body[i + 1])] + [int(c) for c in body[i + 3:]]
    return q, cells, i
def trace(cfg, N=3000, off=10, every_step=False):
    q, cells, pos = parsecfg(cfg)
    L = len(cells) + off + 200; tape = [0] * L
    for i, c in enumerate(cells): tape[off + i] = c
    pos += off; hi = max([i for i in range(L) if tape[i]] + [pos])
    for t in range(N):
        inA = audit.member(PATS, q, tape, pos)
        a = T[q, tape[pos]]
        if every_step or (q == 0 and tape[pos] == 1) or a is None or inA:
            print('%5d %s %s' % (t, tstr(tape, pos, q, off - 2, hi + 2), 'IN-A' if inA else ''))
        if inA or a is None: return
        w, d, q2 = a; tape[pos] = w; pos += d; q = q2
        if w == 1 and pos - d > hi: hi = pos - d; print('      new top', hi - off)
trace(sys.argv[1], every_step=len(sys.argv) > 2)
