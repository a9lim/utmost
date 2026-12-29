"""Class transitions that real runs take, for a certificate line (`lplevels.Cert`).

`steps(c, q, left, head, right, n)` runs the machine from a configuration (half-tapes as lists,
nearest cell first) and yields, per step, the transition tuple of `Cert.transitions` it is an
instance of, with the configuration it starts from.
"""


def classL(c, xs):
    a = 0
    for x in reversed(xs):
        a = c.dl[a * c.n + x]
    return a


def classR(c, xs):
    b = 0
    for x in reversed(xs):
        b = c.dr[b * c.n + x]
    return b


def show(q, left, head, right):
    return 'ABCD'[q] + ':' + ''.join(map(str, reversed(left))) + '[%d]' % head + ''.join(map(str, right))


def steps(c, q, left, head, right, nsteps):
    left = list(left); right = list(right)
    for _ in range(nsteps):
        act = c.T[(q, head)]
        if act is None:
            return 'halt'
        w, mv, q2 = act
        cfg = (q, tuple(left), head, tuple(right))
        if mv:
            x = right[0] if right else 0
            rest = right[1:]
            a = classL(c, left); b2 = classR(c, rest)
            b = c.dr[b2 * c.n + x]
            a2 = c.dl[a * c.n + w]
            t = (True, c.cls(a, q, head, b), c.cls(a2, q2, x, b2), a * c.n + w, b2 * c.n + x)
            yield t, cfg
            left = [w] + left
            right = rest
            head = x
        else:
            x = left[0] if left else 0
            rest = left[1:]
            a2 = classL(c, rest); b = classR(c, right)
            a = c.dl[a2 * c.n + x]
            b2 = c.dr[b * c.n + w]
            t = (False, c.cls(a, q, head, b), c.cls(a2, q2, x, b2), b * c.n + w, a2 * c.n + x)
            yield t, cfg
            right = [w] + right
            left = rest
            head = x
        # trim trailing blanks so classes are canonical
        while left and left[-1] == 0:
            left.pop()
        while right and right[-1] == 0:
            right.pop()
        q = q2
    return 'fuel'


def parse(s):
    q = 'ABCD'.index(s[0]); body = s[2:]
    i = body.index('[')
    l = [int(ch) for ch in body[:i]]
    h = int(body[i + 1])
    r = [int(ch) for ch in body[i + 3:]]
    return q, list(reversed(l)), h, r
