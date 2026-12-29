# M2's F on a global tape, for traces.  F(q) runs the visit beta on the tape from
# cell q-2 (cells q-2, q-1 hold 0 0) and leaves its output there; returns 'A' or 'D'
# or raises Esc.  hook(event, q, tape) is called at every leaf / nest / return.
import sys
sys.setrecursionlimit(1000000)

class Esc(Exception):
    pass

class Tape:
    def __init__(self, x, pad=2):
        self.t = [0] * pad + list(x) + [0] * 8
        self.o = pad          # cell 0 of x is t[o]
    def g(self, i):
        i += self.o
        return self.t[i] if 0 <= i < len(self.t) else 0
    def s(self, i, v):
        i += self.o
        while i >= len(self.t):
            self.t.extend([0] * 64)
        self.t[i] = v
    def far(self):
        for i in range(len(self.t) - 1, -1, -1):
            if self.t[i]:
                return i - self.o
        return -10**9
    def show(self, lo=-2, hi=None):
        if hi is None:
            hi = self.far()
        return ''.join('1' if self.g(i) else '.' for i in range(lo, hi + 1))

def F(T, q, hook=None, depth=0):
    g, s = T.g, T.s
    f = T.far()
    if q > f:
        hook and hook('esc', q, T, depth); raise Esc
    if g(q) == 1:
        if q == f:                       # F(1): 001 -> 1001
            s(q - 2, 1); s(q - 1, 0); s(q, 0); s(q + 1, 1)
            hook and hook('land', q, T, depth); return 'A'
        if g(q + 1) == 0:                # F(10y) = 1001y
            s(q - 2, 1); s(q - 1, 0); s(q, 0); s(q + 1, 1)
            hook and hook('leaf10', q, T, depth); return 'A'
        s(q - 2, 1); s(q - 1, 0); s(q, 0); s(q + 1, 0)   # F(11y) = 1000y
        hook and hook('drop' if q + 1 == f else 'leaf11', q, T, depth); return 'A'
    k = 0
    while g(q + 1 + k) == 1:
        k += 1
    if k >= 1:
        if q + 1 + k > f:
            hook and hook('esc', q, T, depth); raise Esc
        F(T, q + 2 + k, hook, depth + 1)   # output from q + k
        # 10 0^k F(x): cells q-2, q-1 := 1 0; q .. q+k-1 := 0
        s(q - 2, 1); s(q - 1, 0)
        for j in range(k):
            s(q + j, 0)
        hook and hook('tok', q, T, depth); return 'A'
    r = F(T, q + 2, hook, depth + 1)       # output from q
    if r == 'D':                           # 10 v: v from q already
        s(q - 2, 1); s(q - 1, 0)
        hook and hook('pass', q, T, depth); return 'A'
    # v = 1 0 u from q; u from q + 2
    hook and hook('nest', q, T, depth)
    F(T, q + 2, hook, depth + 1)           # F(u): visit from q, output from q
    # result 0 0 F(u) from q - 2
    s(q - 2, 0); s(q - 1, 0)
    hook and hook('ret', q, T, depth); return 'D'

def run(x, hook=None):
    T = Tape(x)
    try:
        r = F(T, 0, hook)
        return r, T
    except Esc:
        return 'E', T

if __name__ == '__main__':
    x = [int(c) for c in sys.argv[1].replace('.', '0')]
    def hook(e, q, T, d):
        if e in ('land', 'drop', 'nest', 'esc') or len(sys.argv) > 2:
            print('%-6s q=%3d d=%2d  %s' % (e, q, d, T.show()))
    print('start              ', Tape(x).show())
    r, T = run(x, hook)
    print(r, T.show())
