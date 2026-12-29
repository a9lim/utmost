"""Colour forms of the parity queue and of CQ (cheap-queue.md section 3):
check that both pushes read 'front colour == last colour' and append what
section 3 says, on random runs."""
import random

def pq_colours(stream):
    """prefix parity of zero cells before each position"""
    out, p = [], 0
    for z in stream:
        out.append(p); p ^= (z == 0)
    return out, p          # p = colour of the next cell

def check_pq(rng):
    q = [rng.choice([[1], [0, 1]]) for _ in range(rng.randint(1, 6))]
    q = [c for w in q for c in w]
    stream = list(q); front = 0
    for _ in range(40):
        if rng.random() < 0.45 and front < len(stream):
            front += 1; continue
        cols, nxt = pq_colours(stream)
        f = cols[front] if front < len(stream) else nxt
        last = cols[-1]
        par = stream[front:].count(0) & 1
        tok = [1, 0, 1] if par == 0 else [0, 1, 0, 1]
        stream += tok
        cols2, _ = pq_colours(stream)
        app = cols2[len(stream) - len(tok):]
        l = last if stream[len(stream) - len(tok) - 1] == 1 else 1 - last
        # l = colour the next cell would get = colour of the last cell if it is 1
        want = [l, l, 1 - l] if f == l else [l, 1 - l, 1 - l, l]
        assert app == want, (app, want)
        # after the push, the next colour is not f
        _, nxt2 = pq_colours(stream)
        assert nxt2 == 1 - f
    return True

def check_cq(rng):
    toks = [rng.randint(0, 1) for _ in range(rng.randint(1, 6))]
    units = []                    # colour of each unit
    for i, t in enumerate(toks):
        units += [i & 1] * (1 + t)
    front, n = 0, len(toks)
    for _ in range(40):
        if rng.random() < 0.45 and front < len(units):
            front += 1; continue
        if front >= len(units):
            break
        # tokens in queue: count distinct token indices from front to end
        idx, k = [], -1
        for i, t in enumerate(toks):
            idx += [i] * (1 + t)
        ntok = len(set(idx[front:]))
        t = ntok & 1
        toks.append(t)
        l = units[-1]; f = units[front]
        app = [n & 1] * (1 + t); n += 1
        units += app
        want = [1 - l] * (2 if f == l else 1)
        assert app == want, (app, want)
    return True

rng = random.Random(7)
for _ in range(3000):
    check_pq(rng); check_cq(rng)
print('colour forms agree: parity queue and CQ, 3000 runs each')
