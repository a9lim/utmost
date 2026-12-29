"""IPQ44's system on Python ints.  Queue q: bit i = front-index i, length n.

push   pi = parity q;  q <- T q ++ tok pi  (T = prefix XOR from the front)
delete q <- q >> 1, halt when n == 0
A program is a string over 'P', 'D' (or a list of 0 = push, 1 = delete)."""
import random


def T(q, n):
    s = 1
    while s < n:
        q ^= q << s
        s <<= 1
    return q & ((1 << n) - 1)


def parse(prog):
    if isinstance(prog, str):
        return [0 if c == 'P' else 1 for c in prog]
    return list(prog)


def to_int(cells):
    q = 0
    for i, b in enumerate(cells):
        if b:
            q |= 1 << i
    return q


def to_list(q, n):
    return [(q >> i) & 1 for i in range(n)]


def step_period(prog, q, n, reads=None):
    """One period. Returns (q, n) or None on halt."""
    for c in prog:
        if c == 0:
            p = q.bit_count() & 1
            if reads is not None:
                reads.append(p)
            q = T(q, n)
            if p == 0:
                q |= 1 << (n + 1)
                n += 2
            else:
                q |= 1 << n
                n += 1
        else:
            if n == 0:
                return None
            q >>= 1
            n -= 1
    return q, n


def fate(prog, q, n, maxper=100000, cap=10 ** 6, lens=None):
    """'halt', 'cycle', 'big' or 'unknown', with the period count."""
    prog = parse(prog)
    seen = {}
    for t in range(maxper):
        key = (q, n)
        if key in seen:
            return 'cycle', t, t - seen[key]
        seen[key] = t
        if lens is not None:
            lens.append(n)
        r = step_period(prog, q, n)
        if r is None:
            return 'halt', t, None
        q, n = r
        if n > cap:
            return 'big', t, None
    return 'unknown', maxper, None


# ---- the history form of the read -------------------------------------
# After the initial queue is consumed the state is (n, h): n the length and
# h the reads so far, newest first.  A push reads
#   pi = #{k >= 0 : m_k >= 0, (k + h_k) & m_k == 0} mod 2,
#   m_k = n - 1 - 3k + (h_0 + ... + h_(k-1)).
# The initial queue adds one particle per 1-cell; to check the formula we
# start from an empty queue instead (every program halts or runs from []
# only if its first command is a push, so we prepend pushes).

def hist_read(n, h):
    p = 0
    H = 0
    for k, hk in enumerate(h):
        m = n - 1 - 3 * k + H
        if m < 0:
            break
        if ((k + hk) & m) == 0:
            p ^= 1
        H += hk
    else:
        # particles older than the history: none (empty start)
        pass
    return p


def hist_run(prog, periods):
    """Run from the empty queue with the history form."""
    prog = parse(prog)
    n = 0
    h = []
    for _ in range(periods):
        for c in prog:
            if c == 0:
                p = hist_read(n, h) if n > 0 else 0
                h.insert(0, p)
                n += 2 - p
            else:
                if n == 0:
                    return h[::-1], 'halt'
                n -= 1
    return h[::-1], n


def list_run(prog, periods):
    prog = parse(prog)
    q, n = 0, 0
    reads = []
    for _ in range(periods):
        r = step_period(prog, q, n, reads)
        if r is None:
            return reads, 'halt'
        q, n = r
    return reads, n


if __name__ == '__main__':
    import sys
    sys.path.insert(0, '../lab44')
    from sys_ipq import push as lpush
    rng = random.Random(3)
    # bitset form against the list form
    for _ in range(3000):
        cells = [rng.randint(0, 1) for _ in range(rng.randint(0, 30))]
        q, n = to_int(cells), len(cells)
        l2, p = lpush(cells)
        p2 = q.bit_count() & 1
        q2 = T(q, n) | (1 << (n + 1) if p2 == 0 else 1 << n)
        n2 = n + 2 - p2
        assert p == p2 and to_list(q2, n2) == l2
    # history form against the list form, from the empty queue
    bad = 0
    for _ in range(400):
        N = 2 ** rng.randint(1, 5)
        prog = [rng.randint(0, 1) for _ in range(N)]
        prog[0] = 0
        a = hist_run(prog, 12)
        b = list_run(prog, 12)
        if a != b:
            bad += 1
    print('history form mismatches', bad, 'of 400')
