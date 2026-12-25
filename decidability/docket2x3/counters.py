"""Certificates for the exponential walk-and-sweep counters of the (2, 3) docket.

    ~/.venv/bin/python decidability/docket2x3/counters.py SPEC

prints the certificate of one machine as a line of a `--certs` file. The side
automata and the side matrices of every level are written out below, from the
analysis in `decidability/targets/2x3-docket.md` ("Walk-and-sweep counters");
`buildrank.py` solves the class matrices. The line is checked when it is read
(`utmost rank 2 3 --from FILE --certs FILE --no-search`).
"""
import sys
import os
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from buildrank import Problem, additive

O = object


def zeros(d):
    return np.zeros((d, d), dtype=O)


def unit(d):
    """Keep coordinate 0 and drop the rest: the vector of a fresh segment."""
    M = zeros(d)
    M[0, 0] = 1
    return M


def left_block(T, d):
    """A matrix on the first coordinates of a left vector, padded to `d`."""
    M = zeros(d)
    k = T.shape[0]
    M[:k, :k] = T
    return M


def right_block(T, d):
    """Constant coordinate 0, then a matrix on the next coordinates."""
    M = zeros(d)
    M[0, 0] = 1
    k = T.shape[0]
    M[1:1 + k, 1:1 + k] = T
    return M


def column(v):
    """The right vector `v` whatever the vector before (a reset)."""
    M = zeros(len(v))
    M[:, 0] = v
    return M


def affine(d, rows):
    """A right matrix on `(1, p)`: output coordinate `i` is `c + k·p` for
    `rows[i] = (c, k)`, and zero past the rows given."""
    M = zeros(d)
    for i, (c, k) in enumerate(rows):
        M[i, 0], M[i, 1] = c, k
    return M


def m27():
    """`1LA---2LB_1LA2RB0RB`.

    Left classes: 0 no `1` (a wall) in the half-tape, 1 a wall somewhere.
    Right classes, by the cells up to the first `0`, read toward the head:
    0 blank; 1, 2, 3 the three shapes a walk leaves behind it, each with one
    number `p`; 4 anything else, with the whole count vector.
    """
    spec = '1LA---2LB_1LA2RB0RB'
    dl = [[0, 1, 0], [1, 1, 1]]
    dr = [[0, 1, 4], [3, 2, 3], [3, 1, 3], [3, 1, 4], [3, 4, 4]]
    P = Problem(spec, dl, dr)
    kl, kr, n = 2, 5, 3
    # Walls in the left half-tape.
    AL, AR = additive(kl, kr, n, [[0, 1, 0]] * kl, [[0, 0, 0]] * kr)
    P.level(2, [1, 0], [1, 0], AL, AR, 'walls')
    # Zeros in the right half-tape with something past them.
    AL, AR = additive(kl, kr, n, [[0, 0, 0]] * kl, [[0, 0, 0]] + [[1, 0, 0]] * 4)
    P.level(2, [1, 0], [1, 0], AL, AR, 'inner zeros')
    # The count of rounds. Left: the row vector (1, b, c, e) of the count
    # automaton over the cells since the last wall (0 is the letter 0, 2 the
    # letter 1). Right: (1, p) in classes 1 to 3, (1, a, b, c, e) in class 4.
    T0 = np.array([[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1], [0, 2, 2, 0]], dtype=O)
    T1 = np.array([[1, 1, 0, 0], [0, 0, 1, 0], [0, 2, 0, 0], [0, 2, 1, 0]], dtype=O)
    d = 5
    AL = [[unit(d)] * 3, [left_block(T0, d), unit(d), left_block(T1, d)]]
    same = affine(d, [(1, 0), (0, 1)])
    reset = column([1, 0, 0, 0, 0])
    AR = [
        [np.eye(d, dtype=O), reset, column([1, 0, 0, 2, 2])],
        [reset, affine(d, [(1, 0), (1, 2)]), same],
        [reset, same, same],
        [reset, same, affine(d, [(1, 0), (0, 1), (0, 0), (2, 2), (2, 2)])],
        [reset, right_block(T1, d), right_block(T0, d)],
    ]
    P.level(d, [1, 0, 0, 0, 0], [1, 0, 0, 0, 0], AL, AR, 'rounds')
    # Inside a round: twice the left moves the walk still has, plus the
    # cells up to the first zero on the right.
    E = unit(3)
    AL = [[E, E, E], [np.array([[1, 1, 1], [0, 1, 1], [0, 0, 0]], dtype=O), E,
                      np.array([[1, 1, 0], [0, 0, 0], [0, 1, 0]], dtype=O)]]
    inc = np.array([[1, 0, 0], [1, 1, 0], [0, 0, 0]], dtype=O)
    AR = [[np.eye(3, dtype=O), inc, inc]] + [[E, inc, inc]] * 4
    P.level(3, [1, 0, 0], [1, 0, 0], AL, AR, 'inside a round')
    return P


def m35():
    """`1LB---2LB_1LA2RB0RB`.

    Left classes as for `m27`. Right classes: 0 blank; 1 and 2 behind a walk
    that has only met `1` in state A so far (A next, B next), where the count
    vectors are constants; 3 and 4 behind any other walk (A next, B next),
    with one number `p`; 5 anything else. A `0` with something past it starts
    again in class 2.
    """
    spec = '1LB---2LB_1LA2RB0RB'
    dl = [[0, 1, 0], [1, 1, 1]]
    dr = [[0, 1, 5], [2, 4, 2], [2, 1, 5], [2, 4, 4], [2, 3, 5], [2, 5, 5]]
    P = Problem(spec, dl, dr)
    kl, kr, n = 2, 6, 3
    AL, AR = additive(kl, kr, n, [[0, 1, 0]] * kl, [[0, 0, 0]] * kr)
    P.level(2, [1, 0], [1, 0], AL, AR, 'walls')
    AL, AR = additive(kl, kr, n, [[0, 0, 0]] * kl, [[0, 0, 0]] + [[1, 0, 0]] * 5)
    P.level(2, [1, 0], [1, 0], AL, AR, 'inner zeros')
    # The count automaton, eight functions of a word z: N(z), N(1z) - N(z),
    # N(10z) - N(z), N(11z) - N(1z), (N(101z) - N(1z)) / 2, N(111z) - N(11z),
    # (N(1011z) - N(11z)) / 2, N(1110z) - N(110z); from (0, 0, 2, 1, 0, 2, 0, 4).
    T0 = np.array([[1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 0, 0],
                   [0, 1, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1],
                   [0, 0, 0, 0, 2, 0, 0, 0], [0, 4, 0, 0, 0, 0, 0, 0]], dtype=O)
    T1 = np.array([[1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0],
                   [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 2, 0],
                   [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 2, 1, 0, 0]], dtype=O)
    d = 8
    AL = [[unit(d)] * 3, [left_block(T0, d), unit(d), left_block(T1, d)]]
    rest = [0] * (d - 2)
    reset = column([1, 0] + rest)
    same = affine(d, [(1, 0), (0, 1)])
    AR = [
        [np.eye(d, dtype=O), reset, reset],
        [reset, column([1, 1] + rest), reset],
        [reset, reset, reset],
        [reset, same, same],
        [reset, affine(d, [(1, 0), (1, 2)]), reset],
        [reset, reset, reset],
    ]
    P.level(d, [1, 0] + rest, [1, 0] + rest, AL, AR, 'rounds')
    E = unit(3)
    AL = [[E, E, E], [np.array([[1, 1, 1], [0, 0, 1], [0, 1, 0]], dtype=O), E,
                      np.array([[1, 1, 0], [0, 0, 0], [0, 1, 0]], dtype=O)]]
    inc = np.array([[1, 0, 0], [1, 1, 0], [0, 0, 0]], dtype=O)
    AR = [[np.eye(3, dtype=O), inc, inc]] + [[E, inc, inc]] * 5
    P.level(3, [1, 0, 0], [1, 0, 0], AL, AR, 'inside a round')
    return P


def block_diagonal(*Ms):
    d = sum(M.shape[0] for M in Ms)
    Z = zeros(d)
    o = 0
    for M in Ms:
        k = M.shape[0]
        Z[o:o + k, o:o + k] = M
        o += k
    return Z


def m29():
    """`1LA2LB---_2LA1RB0RB`.

    The count automaton is read from `M29-count.json` (`conerep.py M29 7 8 int
    dump FILE`): seventeen functions of a word z, twelve of them N(pz) and
    five of them differences. A word in front moves N to exactly one N(pz)
    and adds differences, so the left classes carry the prefix p (twelve
    states after a wall, and 0 for none) and the left vector only 1 and the
    five differences.

    Right classes: 0 blank; 1 anything not behind a walk; behind a walk with
    A next: 2 after a `2 2` or at the start, 3 after an odd run of `1`, 4
    after an even run; with B next (one `2` of a pair written): 5 after a
    `1`, 6 otherwise. `walkcone.py` gives each class its coordinates.
    """
    import json
    from walkcone import build
    spec = '1LA2LB---_2LA1RB0RB'
    here = os.path.dirname(os.path.abspath(__file__))
    R = json.load(open(os.path.join(here, 'M29-count.json')))
    T = [np.array(R['T0'], dtype=O), np.array(R['T1'], dtype=O)]
    x0 = np.array(R['x0'], dtype=O)
    plain = [i for i, g in enumerate(R['gens']) if '-' not in g]
    diffs = [i for i, g in enumerate(R['gens']) if '-' in g]
    nxt = {}
    for a in (0, 1):
        for p in plain:
            to = [j for j in plain if T[a][p][j]]
            assert len(to) == 1 and T[a][p][to[0]] == 1
            nxt[p, a] = to[0]
        for i in diffs:
            assert not any(T[a][i][j] for j in plain)
    states = [0]
    for p in states:
        for a in (0, 1):
            if nxt[p, a] not in states:
                states.append(nxt[p, a])
    at = {p: 1 + i for i, p in enumerate(states)}
    # A wall is a 2: state A halts on it.
    dl = [[0, 0, 1]] + [[at[nxt[p, 0]], at[nxt[p, 1]], 1] for p in states]
    dr = [[0, 1, 2], [1, 1, 1], [1, 3, 6], [1, 4, 5], [1, 3, 5], [1, 1, 2], [1, 1, 2]]
    kl, kr, n = len(dl), len(dr), 3
    one = np.array([[1]], dtype=O)

    def step(b, t):
        # State A turns a 0 into 1 and a 1 into 2; state B turns a 0 into 2.
        # The next sweep reads 1 as 1 and 2 as 0.
        if b in (2, 3, 4) and t:
            return block_diagonal(one, T[1], T[0]) if t == 1 else block_diagonal(one, T[0], T[1])
        if b in (5, 6) and t == 2:
            return block_diagonal(one, T[0], T[0])
        return None

    shape, cells = build(dr, (2, np.concatenate([[1], T[0] @ x0, x0])), step, 11)
    P = Problem(spec, dl, dr)
    AL, AR = additive(kl, kr, n, [[0, 0, 1]] * kl, [[0, 0, 0]] * kr)
    P.level(2, [1, 0], [1, 0], AL, AR, 'walls')
    AL, AR = additive(kl, kr, n, [[0, 0, 0]] * kl, [[0, 0, 0]] + [[1, 0, 0]] * (kr - 1))
    P.level(2, [1, 0], [1, 0], AL, AR, 'inner zeros')
    d = 1 + len(diffs)

    def left(p, a):
        M = zeros(d)
        M[0, 0] = 1
        for j, dj in enumerate(diffs):
            M[0, 1 + j] = T[a][p][dj]
            for i, di in enumerate(diffs):
                M[1 + i, 1 + j] = T[a][di][dj]
        return M

    AL = [[unit(d)] * 3] + [[left(p, 0), left(p, 1), unit(d)] for p in states]
    reset = column([1] + [0] * (d - 1))
    AR = [[reset] * 3 for _ in range(kr)]
    AR[0][0] = np.eye(d, dtype=O)
    for (b, t), rows in cells.items():
        M = zeros(d)
        for i, row in enumerate(rows):
            for j, v in enumerate(row):
                M[j, i] = v
        AR[b][t] = M
    P.level(d, [1] + [0] * (d - 1), [1] + [0] * (d - 1), AL, AR, 'rounds')
    E = unit(3)
    AL = [[E, E, E]] + [[np.array([[1, 1, 1], [0, 1, 1], [0, 0, 0]], dtype=O),
                         np.array([[1, 1, 0], [0, 0, 0], [0, 1, 0]], dtype=O), E]] * (kl - 1)
    inc = np.array([[1, 0, 0], [1, 1, 0], [0, 0, 0]], dtype=O)
    AR = [[np.eye(3, dtype=O), inc, inc]] + [[E, inc, inc]] * (kr - 1)
    P.level(3, [1, 0, 0], [1, 0, 0], AL, AR, 'inside a round')
    return P


BUILD = {'1LA---2LB_1LA2RB0RB': m27, '1LB---2LB_1LA2RB0RB': m35, '1LA2LB---_2LA1RB0RB': m29}

if __name__ == '__main__':
    P = BUILD[sys.argv[1]]()
    if P.rest:
        P.show_rest()
        sys.exit(f'{len(P.rest)} transitions left')
    print(f'weight {P.weight()}', file=sys.stderr)
    print(P.line())
