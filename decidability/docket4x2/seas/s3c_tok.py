"""S3 `---1LB_1RC1LC_0LA1RD_1RB0RB`: one bounce as a token rewrite (`4x2-seas3.md` §4), and the
machine it models.

An exempt visit is `B` on the blank right end with left word (nearest first) `W = 1110 :: X`.
`bounce(X)` is the token model; `nextB(W)` runs the machine to its next `B` on a blank right end;
`step(X)` is the next exempt visit's `X`, or None (halt, or a visit outside the exempt form, which
enters the hand closed set at the next step); `split(X)` is `(k, V)` with `X = (110)^k V`.

    python3 s3c_tok.py N      model against machine on every X = 1 ... to N + 1 cells
"""
import itertools, sys
from collections import Counter
from sim import parse
T = parse('---1LB_1RC1LC_0LA1RD_1RB0RB')


def nextB(W, cap=10**6):
    tape = {-1 - i: x for i, x in enumerate(W)}
    pos = 0; q = 1; hi = 0
    for t in range(cap):
        s = tape.get(pos, 0)
        if t > 0 and q == 1 and s == 0 and pos >= hi:
            lo = min([p for p, v in tape.items() if v] + [pos])
            return ('end', [tape.get(pos - 1 - i, 0) for i in range(pos - lo)], t, pos)
        a = T[(q, s)]
        if a is None:
            return ('halt', t)
        tape[pos] = a[0]; pos += a[1]; q = a[2]
        hi = max(hi, pos)
    return ('fuel',)


def tokenize(Y):
    """T1 = 1 1 0, T2 = 1 1 (next 1), then T3 = 1 0 (the turn): (tokens, rest after T3) or None."""
    toks = []; i = 0; n = len(Y)
    g = lambda j: Y[j] if j < n else 0
    while True:
        if g(i) == 0:
            return None
        if g(i + 1) == 0:
            return toks, Y[i + 2:]
        if g(i + 2) == 0:
            if i + 2 >= n:
                return None
            toks.append('T1'); i += 3; continue
        toks.append('T2'); i += 2


OUT = {('D', 'T2'): ('B', [0, 1]), ('B', 'T2'): ('D', [1, 1]), ('B', 'T1'): ('B', [0, 1, 1])}


def leftof(done):
    left = []
    for o in reversed(done):
        left += o
    return left


def bounce(X, maxsub=10**4):
    r = tokenize(X)
    if r is None:
        return ('halt',)
    toks, rest = r
    stack = ['R0'] + list(toks)
    done = []; state = 'D'; tail = [1, 1] + list(rest); nsub = 0
    while True:
        t = stack.pop()
        if (state, t) in OUT:
            state, o = OUT[(state, t)]; done.append(o); continue
        if t == 'R0' and state == 'B':
            return ('end', [1, 1, 1, 0, 1, 1] + leftof(done) + tail, nsub)
        if t == 'R0b':
            pre = [1, 1, 1] if state == 'B' else [0, 1]
            return ('end', pre + leftof(done) + tail, nsub)
        nsub += 1                      # (D, T1) or (D, R0): a sub-bounce
        if nsub > maxsub:
            return ('subs',)
        r = tokenize([1] + leftof(done) + tail)
        if r is None:
            return ('halt',)
        t2, rest2 = r
        tail = [1, 1] + list(rest2); done = []; state = 'D'
        if t == 'R0':
            stack.append('R0b')
        stack.append('T2'); stack += t2


def strip(w):
    w = list(w)
    while w and w[-1] == 0:
        w.pop()
    return w


def split(X):
    k = 0
    while X[3 * k:3 * k + 3] == [1, 1, 0]:
        k += 1
    return k, strip(X[3 * k:])


def step(X):
    b = bounce(X)
    if b[0] != 'end':
        return None
    W = strip(b[1])
    return W[4:] if W[:5] == [1, 1, 1, 0, 1] else None


if __name__ == '__main__':
    c = Counter()
    for n in range(int(sys.argv[1]) + 1):
        for bits in itertools.product([0, 1], repeat=n):
            X = [1] + list(bits)
            m = nextB([1, 1, 1, 0] + X, cap=20000); b = bounce(X)
            key = (m[0], b[0])
            if key == ('end', 'end'):
                key += (strip(m[1]) == strip(b[1]),)
            c[key] += 1
    print(c)
