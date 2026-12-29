import sys, random
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-adee6d9ee4b9130b5/decidability/docket4x2/narrow')
import fmap
A, B, C, D = range(4)
def mk(q, head, left, right):
    tape = {}
    for k, x in enumerate(left): tape[-1 - k] = x
    tape[0] = head
    for k, x in enumerate(right): tape[1 + k] = x
    return q, tape, 0
def norm(q, tape, p):
    nz = [k for k, v in tape.items() if v]
    lo, hi = min(nz + [p]), max(nz + [p])
    left = [tape.get(k, 0) for k in range(p - 1, lo - 1, -1)]
    right = [tape.get(k, 0) for k in range(p + 1, hi + 1)]
    while left and left[-1] == 0: left.pop()
    while right and right[-1] == 0: right.pop()
    return q, tape.get(p, 0), left, right
def run(tm, cfg, k):
    q, tape, p = cfg
    for _ in range(k):
        a = tm[q, tape.get(p, 0)]
        assert a is not None
        w, d, q = a; tape[p] = w; p += d
    return norm(q, tape, p)
W = lambda u, R: (C, u[0], u[1:], R)
F = lambda u, R: (A, u[0], u[1:], R)
Z = lambda l, R: (B, R[0], l, R[1:])
G = lambda l, R: (A, R[0], l, R[1:])
def trim(c):
    q, h, l, r = c; l = list(l); r = list(r)
    while l and l[-1] == 0: l.pop()
    while r and r[-1] == 0: r.pop()
    return q, h, l, r
rules20 = [
    (lambda u, R: W([0, 1] + u, R), 2, lambda u, R: W(u + [0], [0, 0] + R)),
    (lambda u, R: W([0, 0] + u, R), 2, lambda u, R: F(u + [0], [1, 0] + R)),
    (lambda u, R: F([0] + u, R), 1, lambda u, R: F(u + [0], [1] + R)),
    (lambda u, R: F([1] + u, R + [1]), 1, lambda u, R: Z([0] + u, R + [1])),
    (lambda u, R: Z(u, [1, 1] + R), 2, lambda u, R: Z([0, 1] + u, R + [0])),
    (lambda u, R: Z(u, [0] + R), 1, lambda u, R: W(u + [0], [1] + R)),
    (lambda u, R: Z(u, [1, 0] + R), 4, lambda u, R: G([1, 0] + u, R + [0])),
    (lambda u, R: G([1] + u, [0] + R), 3, lambda u, R: G([1, 0] + u, R + [0])),
    (lambda u, R: G([1] + u, [1] + R), 1, lambda u, R: Z([0, 1] + u, R + [0])),
]
rules19 = list(rules20)
rules19[1] = (lambda u, R: W([0, 0] + u, R), 4, lambda u, R: F(u + [0], [1, 1] + R))
random.seed(3)
for name, m, rules in (('T20', '1LA0RB_1LC1RA_0LD---_1LA0LC', rules20), ('T19', '1LA0RB_1LC1RA_0LD---_0RA0LC', rules19)):
    tm = fmap.parse(m); bad = 0
    for i, (pre, k, post) in enumerate(rules):
        for _ in range(300):
            u = [random.randint(0, 1) for _ in range(random.randint(0, 8))] + [1]
            R = [random.randint(0, 1) for _ in range(random.randint(0, 8))] + [1]
            q, h, l, r = pre(u, R)
            got = run(tm, mk(q, h, l, r), k)
            want = trim(post(u, R))
            if got != want:
                bad += 1
                if bad < 4: print(name, 'rule', i, 'u', u, 'R', R, 'got', got, 'want', want)
    print(name, 'mismatches', bad)
