"""How long can a wall stay out of reach of 1 0 1?  Rows: zeros, then n cells
of the period-9 background (all 9 rotations), then the wall cell; also
random rows.  Reports the first t with the row ending 1 0 1."""
import random
BGROW = '001111011'
def step(x):
    return (x ^ (x << 1)) | (x & ~(x >> 1))
def first101(x, tmax):
    for t in range(tmax):
        if x & 7 == 5:
            return t
        x = step(x)
    return None
for n in (9, 27, 54, 108, 216, 432):
    best = 0
    for r in range(9):
        s = (BGROW * (n // 9 + 2))[r:r + n] + '1'
        if s[-2:] != '11' and s[-3:] == '101':
            pass
        f = first101(int(s, 2), 20 * n + 100)
        best = max(best, f if f is not None else 10 ** 9)
    print(f'bg strip n={n}: latest first-101 over rotations = {best} ({best / n:.2f} n)')
random.seed(1)
worst = 0
for _ in range(20000):
    L = random.randint(3, 60)
    s = ''.join(random.choice('01') for _ in range(L - 1)) + '1'
    f = first101(int(s, 2), 5000)
    worst = max(worst, f if f is not None else 10 ** 9)
print('random rows: latest first-101', worst)
