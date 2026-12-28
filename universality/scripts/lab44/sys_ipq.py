"""IPQ44's abstract system and coordinate checks. Lists front first."""
import random


def T(l):
    out, p = [], 0
    for b in l:
        p ^= b
        out.append(p)
    return out


def par(l):
    return sum(l) & 1


def push(q):
    p = par(q)
    return T(q) + ([0, 1] if p == 0 else [1]), p


def delete(q):
    if not q:
        return None
    return q[1:]


def binom_row(n, length):
    # C(n, k) mod 2 for k < length (Lucas: k subset of n)
    return [1 if (k & n) == k else 0 for k in range(length)]


def to_t(q):
    """q(x) in powers of t = 1 + x: g_k = sum_j C(j, k) q_j mod 2."""
    n = len(q)
    g = [0] * n
    for j, b in enumerate(q):
        if b:
            for k in range(j + 1):
                if (k & j) == k:
                    g[k] ^= 1
    return g


def check_t_coords(rng, trials=3000):
    """push: pi = g0, g'_k = g_(k+1) + C(d+2, k+pi); delete: strict suffix XOR."""
    for _ in range(trials):
        q = [rng.randint(0, 1) for _ in range(rng.randint(1, 14))]
        q[-1] = 1
        g = to_t(q)
        d = len(q) - 1
        q2, p = push(q)
        assert p == g[0]
        want = [(g[k + 1] if k + 1 < len(g) else 0) ^ ((((k + p) & (d + 2)) == (k + p)) if k + p <= d + 2 else 0)
                for k in range(d + 3 - p)]
        assert to_t(q2) == [int(b) for b in want], (q, to_t(q2), want)
        q3 = delete(q)
        want = [par(g[k + 1:]) for k in range(d)]
        assert to_t(q3) == want
    return trials


if __name__ == '__main__':
    print(check_t_coords(random.Random(1)))
