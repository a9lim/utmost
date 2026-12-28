"""Two runs that agree on the macro state become one run.

Notes: ../../strict-device.md, section 2. Macro state of a generation: the
pointer p, the length T (sum of 2a+1) and the value sum V of the queue.
Claim: the next generation's macro state is (p + T, 2W + V, W) with W the sum
of the live entries in [p, p + T), whatever the queue; and two queues with the
same macro state and the same live values in order are sent to queues whose
largest index difference (of the j-th live number) is at most half theirs.
So they agree after about log2 of their first difference, unless one halts.

    python3 converge.py         # a few seconds
"""
import random
import os
import sys

sys.path.insert(0, os.path.dirname(__file__))
from numform import trace  # noqa: E402


def generation(ks, q, p):
    t = trace_from(ks, q, p)
    if t == 'halt':
        return 'halt'
    return [v for v, _, _ in t], p + sum(2 * a + 1 for a in q)


def trace_from(ks, q, p):
    return trace(ks, q, p)


def macro(ks, q, p):
    T = sum(2 * a + 1 for a in q)
    return p % len(ks), T, sum(q)


def live_index(q):
    return [i for i, a in enumerate(q) if a]


def shuffle_zeros(rng, q):
    """The same live values in order, the same count of zeros, placed anew."""
    live = [a for a in q if a]
    z = len(q) - len(live)
    cuts = sorted(rng.randint(0, z) for _ in live)
    out, prev = [], 0
    for a, c in zip(live, cuts):
        out += [0] * (c - prev) + [a]
        prev = c
    return out + [0] * (z - prev)


def main(seed=11):
    rng = random.Random(seed)
    long_runs = macro_ok = pairs = merged = both_halt = one_halt = 0
    worst = 0
    for _ in range(20000):
        P = rng.randint(9, 40)
        ks = [0] * P
        for i in rng.sample(range(P), rng.randint(1, 4)):
            ks[i] = rng.randint(1, 5)
        q = [rng.choice([0, 0, 1, 2, 3, 4, 5]) for _ in range(rng.randint(2, 12))]
        # the macro rule on every generation of this run
        p, cur, gens = 0, q, 0
        while gens < 40:
            m = macro(ks, cur, p)
            g = generation(ks, cur, p)
            if g == 'halt':
                break
            nxt, p2 = g
            W = sum(ks[x % P] for x in range(p, p + m[1]))
            assert macro(ks, nxt, p2) == ((p + m[1]) % P, 2 * W + m[2], W), (ks, cur, p)
            macro_ok += 1
            cur, p, gens = nxt, p2, gens + 1
            if len(cur) > 4000:
                break
        if gens < 6 or len(cur) > 4000:
            continue
        long_runs += 1
        # a twin of generation 1 of this run with its zeros moved
        p0, a = 0, q
        g = generation(ks, a, p0)
        a, p0 = g
        for _t in range(5):
            b = shuffle_zeros(rng, a)
            if b == a:
                continue
            pairs += 1
            x, y, pp, diffs = a, b, p0, []
            for _g in range(30):
                ix, iy = live_index(x), live_index(y)
                diffs.append(max((abs(u - v) for u, v in zip(ix, iy)), default=0))
                gx, gy = generation(ks, x, pp), generation(ks, y, pp)
                if gx == 'halt' or gy == 'halt':
                    if gx == gy:
                        both_halt += 1
                    else:
                        one_halt += 1
                    break
                (x, p1), (y, _) = gx, gy
                pp = p1
                if x == y:
                    merged += 1
                    break
                if len(x) > 4000:
                    break
            for d0, d1 in zip(diffs, diffs[1:]):
                assert 2 * d1 <= d0, (ks, a, b, diffs)
            worst = max(worst, len(diffs))
    print(f'macro rule held on {macro_ok} generations')
    print(f'{long_runs} runs of 6+ generations; {pairs} twins with zeros moved:')
    print(f'  {merged} became one queue, {both_halt} both halted, {one_halt} only one halted')
    print(f'  the largest index difference at least halved every generation; '
          f'longest pair followed {worst} generations')


if __name__ == '__main__':
    main()



def long_twins(seed=6, trials=20000):
    """The two growing programs that survive 30 generations among 141,729
    random ones (3 * live sum > cycle): grow a queue of 100 or more numbers,
    move its zeros, and follow the twins until they merge or one halts."""
    rng = random.Random(seed)
    out = {}
    for ks in ([3, 0, 3, 0, 3, 0, 0], [0, 0, 0, 5, 0, 0, 0, 3, 0, 0]):
        stats = {}
        for _ in range(trials):
            q, p = [rng.choice([0, 1, 2, 3, 5]) for _ in range(rng.randint(1, 6))], 0
            ok = True
            for _g in range(9):
                r = generation(ks, q, p)
                if r == 'halt':
                    ok = False
                    break
                q, p = r
            if not ok or len(q) < 100:
                continue
            b = shuffle_zeros(rng, q)
            x, y, pp, diffs = q, b, p, []
            while True:
                ix, iy = live_index(x), live_index(y)
                diffs.append(max(abs(u - v) for u, v in zip(ix, iy)))
                if diffs[-1] == 0:
                    break
                gx, gy = generation(ks, x, pp), generation(ks, y, pp)
                if gx == 'halt' or gy == 'halt':
                    diffs.append('both halt' if gx == gy else 'one halts')
                    break
                (x, pp), (y, _) = gx, gy
            for d0, d1 in zip(diffs, diffs[1:]):
                if isinstance(d1, int):
                    assert 2 * d1 <= d0, diffs
            k = diffs[-1] if isinstance(diffs[-1], str) else 'merged'
            stats[k] = stats.get(k, 0) + 1
        out[' '.join(map(str, ks))] = stats
    return out


if __name__ == '__main__':
    for ks, stats in long_twins().items():
        print(f'long twins on {ks}: {stats}')
