"""Check a de Bruijn witness by direct simulation, independently of the C
searches.

A witness row (cells left to right) starts with 2p cells of the left
periodic word and ends with 2p cells of the right one.  Extend it on each
side by its word (aligned to those cells), evolve the long row p steps with
a plain list simulator, and check x^p_i = x^0_{i - d} on the middle, far
from the ends; then evolve on for `extra` periods and check again.

python3 -I verify.py p d LEFT RIGHT WITNESS [--extra K]
(LEFT / RIGHT: periodic words, or "ether")
"""
import sys

ES = '00010011011111'


def step(x):
    n = len(x)
    y = [0] * n
    for i in range(1, n - 1):
        a, b, c = x[i - 1], x[i], x[i + 1]
        y[i] = (b | c) & (1 - (a & b & c))
    return y


def extend(word, cells, side, n, m):
    """n cells continuing `cells` by the periodic word to the left or
    right; cells' first (left) or last (right) len(word)... cells must be a
    window of the word."""
    L = len(word)
    ww = word * (len(cells) // L + 4)
    if side == 'left':
        head = cells[:m]
        for r in range(L):
            if ww[r:r + len(head)] == head:
                # cell k of `cells` is word[(r + k) % L]; cells left of 0:
                return ''.join(word[(r - n + j) % L] for j in range(n))
        raise ValueError('left end is not the left word')
    else:
        tail = cells[-m:]
        for r in range(L):
            if ww[r:r + len(tail)] == tail:
                # tail[k] = word[(r + k) % L]; next cell after tail is k = len(tail)
                return ''.join(word[(r + len(tail) + j) % L] for j in range(n))
        raise ValueError('right end is not the right word')


def check(p, d, left, right, wit, extra=3):
    if left == 'ether':
        left = ES
    if right == 'ether':
        right = ES
    pad = 6 * p * (extra + 2) + 200
    row = extend(left, wit, 'left', pad, 2 * p) + wit + extend(right, wit, 'right', pad, 2 * p)
    x = [int(c) for c in row]
    lo, hi = pad - 40, pad + len(wit) + 40
    rows = [x]
    for _ in range(p * (extra + 1)):
        rows.append(step(rows[-1]))
    ok = True
    for k in range(1, extra + 2):
        a = rows[k * p]
        if a[lo:hi] != x[lo - k * d:hi - k * d]:
            ok = False
            break
    return ok, row, pad


if __name__ == '__main__':
    p, d = int(sys.argv[1]), int(sys.argv[2])
    left, right, wit = sys.argv[3], sys.argv[4], sys.argv[5]
    extra = 3
    if '--extra' in sys.argv:
        extra = int(sys.argv[sys.argv.index('--extra') + 1])
    ok, row, pad = check(p, d, left, right, wit, extra)
    print('(%d, %d)-periodic over %d periods: %s' % (p, d, extra + 1, ok))
