"""Sigma2 in token form (cheap-queue.md 3).

A token is short (c, one unit) or long (o c, two units); the queue holds
tokens, the front one possibly half eaten (r = 1).
  push: append long iff the number of tokens is odd (the partial one counts)
  pop:  eat one unit; halt on the empty queue
"""
from collections import deque

def run(prog, toks, r=0, limit=10 ** 5):
    """prog: list of 0 (push) / 1 (pop). toks: list of 0 (short) / 1 (long).
    Returns ('halt', step) or ('limit', max length)."""
    q = deque(toks)
    mx = 0
    t = 0
    n = len(prog)
    while t < limit:
        c = prog[t % n]
        if c == 0:
            q.append(len(q) & 1)
        else:
            if not q:
                return ('halt', t)
            if q[0] == 1 and r == 0:
                r = 1
            else:
                q.popleft(); r = 0
        units = sum(q) + len(q) - r
        mx = max(mx, units)
        t += 1
    return ('limit', mx, len(q))

def to_letters(toks, r=0):
    s = []
    for x in toks:
        s += ['o', 'c'] if x else ['c']
    return s[r:]

if __name__ == '__main__':
    import random
    rng = random.Random(1)
    # cross-check with the letter reference of check12a
    from check12a import ref
    for _ in range(2000):
        prog = [rng.randint(0, 1) for _ in range(rng.choice([2, 4, 8, 16]))]
        toks = [rng.randint(0, 1) for _ in range(rng.randint(1, 6))]
        q = to_letters(toks) + ['o']
        # the letter form carries a trailing o; drop it: body = tokens
        from collections import deque
        qq = deque(toks); r = 0
        for t in range(200):
            c = prog[t % len(prog)]
            want = ref(c, q)
            if c == 0:
                qq.append(len(qq) & 1)
            else:
                if not qq:
                    break
                if qq[0] == 1 and r == 0: r = 1
                else: qq.popleft(); r = 0
            if want is None or len(want) <= 1:
                break
            assert to_letters(list(qq), r) + ['o'] == want, (prog, toks, t)
            q = want
    print('token form agrees with the letter form')
