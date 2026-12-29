"""A second glider behind a first one in the front's stream: the first
(default C2) becomes E3 (state 3) or E5 (state 4); the second, `d` cells
further right, meets the eater's output, and whatever it becomes may run
back into the eater (a crossed Ebar does, at -0.24) and bind to it, as in
T3 (an E3 core whose output feeds a C2 loop; the loop's Ebar is crossed
once per period and returns to the core).

Per (glider, d): the converter after T steps, classified as in zoo.py.

python3 -I pair.py STATE FIRST X m0 m1 T [workers] [mstep]   (X a comma list of st.LIB
names; X at every time-phase j, m ether periods after FIRST)
"""
import os
import sys
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import convlib as C
import zoo
from convlib import st


def x_cells(X, j):
    """Cells of glider X at time-phase j, left ether in ES phase 0 at cell
    0, right ether in ES phase 0 at the end (length = width mod 14)."""
    g = st.LIB[X]
    xx = (-4 * j) % 14
    while True:
        _, a, b = st.instance_cells(g, (j, xx), 0, 0, 0)
        if a >= 2:
            break
        xx += 14
    L = b + 2
    while (L - g.width) % 14:
        L += 1
    c, _, _ = st.instance_cells(g, (j, xx), 0, 0, L)
    assert c[:14] == C.ES
    while c[14:28] == C.ES:          # drop leading whole ether periods
        c = c[14:]
    return c


def first_cells(first):
    """FIRST: a glider word name, or seed:J for convlib.rand_junk(seed, J)
    (then padded with ether so the next item starts at an ES boundary)."""
    from r110 import GLIDERS
    if first.startswith('seed:'):
        _, sd, J = first.split(':')
        jk = C.rand_junk(int(sd), int(J))
        # the junk breaks the ether phase; continue with ES and let the
        # junk's own right edge settle (as conv.py's runs do)
        return jk
    return GLIDERS[first]


def run(state, first, X, j, m, T):
    jk = first_cells(first) + C.ES * m + x_cells(X, j)
    return zoo.classify(state, jk, T)


def one(args):
    state, first, X, j, m, T = args
    try:
        x, kind, info = run(state, first, X, j, m, T)
    except Exception as e:          # noqa: BLE001
        return (state, first, X, j, m, 'err', str(e)[:80])
    return (state, first, X, j, m, x, kind, info)


if __name__ == '__main__':
    state = int(sys.argv[1])
    first = sys.argv[2]
    Xs = sys.argv[3].split(',')
    m0, m1, T = (int(a) for a in sys.argv[4:7])
    workers = int(sys.argv[7]) if len(sys.argv) > 7 else 6
    mstep = int(sys.argv[8]) if len(sys.argv) > 8 else 1
    jobs = [(state, first, X, j, m, T) for X in Xs for j in range(st.LIB[X].p)
            for m in range(m0, m1 + 1, mstep)]
    with Pool(workers) as pool:
        for r in pool.imap_unordered(one, jobs, chunksize=2):
            print('\t'.join(map(str, r)), flush=True)
