"""f(n) = U*floor(n/m) + c[n mod m].  With g = gcd(U, m), U = g*u, m = g*h and
c[r] = g*a[r] + b[r] (0 <= b[r] < g), writing n = q*m + r:

    q' = floor((u*q + a[r]) / h),     r' = g*((u*q + a[r]) mod h) + b[r]

so the control r sees one base-h digit of u*q + a and q is multiplied by u/h (coprime)."""
import random
from math import gcd
rng = random.Random(1); ok = 0
for _ in range(20000):
    m = rng.randint(2, 30); U = rng.randint(1, 60)
    c = [rng.randint(0, 200) for _ in range(m)]
    n = rng.randint(0, 10**6)
    g = gcd(U, m); u, h = U // g, m // g
    q, r = divmod(n, m); a, b = divmod(c[r], g)
    f = U * q + c[r]
    assert divmod(f, m) == ((u * q + a) // h, g * ((u * q + a) % h) + b)
    ok += 1
print('identity holds on', ok, 'random cases')
