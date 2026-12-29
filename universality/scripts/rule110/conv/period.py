"""Exact period of a converter in the front's stream: find P = n (32, -32)
+ a (3, 2) such that a window around the converter at time t0 equals the
window at t0 + P_t shifted by P_x (cells from the converter's left edge
minus `left` to its right edge plus `right`).

python3 -I period.py STATE SEED J T0 [nmax] [left] [right]
  (junk = convlib.rand_junk(SEED, J), or SEED = 'C2' etc. for a glider word)
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import convlib as C


def junk_of(seed, J):
    if seed.lstrip('-').isdigit():
        return C.rand_junk(int(seed), J)
    from r110 import GLIDERS
    return GLIDERS.get(seed, seed)


def afam(name):
    """An A-family output object (single A, A^2, ...), not a stream object."""
    return name == 'A' or (name.startswith('A~w') and not C.is_stream(name))


def locate(xv, n, t, i):
    """Leftmost and rightmost non-stream object left of the single-A run."""
    ids = C.snap(xv, n, t, i - t // 2 - 400)
    k = 0
    while k < len(ids) and C.is_stream(ids[k][0]):
        k += 1
    # converter = from ids[k] to the last non-A object before the first run
    # of >= 3 single A's
    last = k
    j = k
    while j < len(ids):
        if len(ids[j:j + 3]) == 3 and all(afam(z[0]) for z in ids[j:j + 3]):
            break
        if not afam(ids[j][0]):
            last = j
        j += 1
    return ids[k][2][0], ids[last][2][1], ids


def find_period(state, junk, T0, nmax=30, left=60, right=60, L=None):
    L = L or (T0 + 32 * 16 * nmax + 4000)
    row, i = C.make(state, junk, L=L)
    snaps, n = C.evolve(row, [T0])
    lo, hi, ids = locate(snaps[T0], n, T0, i)
    cands = []
    for N in range(1, nmax + 1):
        for a in range(0, 16 * N + 1):
            cands.append((N * 32 + 3 * a, -N * 32 + 2 * a, N, a))
    cands.sort()
    need = sorted(set(T0 + c[0] for c in cands))
    snaps2, n = C.evolve(row, [T0] + need)

    def window(t, x0, x1):
        """cells x0 .. x1-1 as an int (bit 0 = cell x1 - 1)."""
        xv = snaps2[t]
        b1 = n - 1 - (x1 - 1)
        if b1 < 0:
            xv <<= -b1
            b1 = 0
        return (xv >> b1) & ((1 << (x1 - x0)) - 1)
    w0 = window(T0, lo - left, hi + right)
    for Tt, Xx, N, a in cands:
        if window(T0 + Tt, lo - left + Xx, hi + right + Xx) == w0:
            return (Tt, Xx, N, a), (lo, hi), ids
    return None, (lo, hi), ids


if __name__ == '__main__':
    state = int(sys.argv[1])
    junk = junk_of(sys.argv[2], int(sys.argv[3]))
    T0 = int(sys.argv[4])
    nmax = int(sys.argv[5]) if len(sys.argv) > 5 else 30
    left = int(sys.argv[6]) if len(sys.argv) > 6 else 60
    right = int(sys.argv[7]) if len(sys.argv) > 7 else 60
    P, (lo, hi), ids = find_period(state, junk, T0, nmax, left, right)
    print('converter span', lo, hi, 'width', hi - lo)
    print('period (T, X, n, a):', P, 'velocity', round(P[1] / P[0], 5) if P else None)
