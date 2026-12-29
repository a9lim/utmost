"""T21 `1LB---_0RC0LD_0RD1RC_1LA0LB`: candidate potentials, checked on real runs (census.py)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import census
SPEC = '1LB---_0RC0LD_0RD1RC_1LA0LB'
SET = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sets', 't21.ctr')


def runs(tape):
    nz = [i for i, x in enumerate(tape) if x]
    if not nz:
        return [], []
    R, G = [], []
    i = nz[0]
    while i <= nz[-1]:
        j = i
        while j <= nz[-1] and tape[j] == 1:
            j += 1
        R.append((i, j - i))
        k = j
        while k <= nz[-1] and tape[k] == 0:
            k += 1
        if k <= nz[-1]:
            G.append((j, k - j))
        i = k
    return R, G


def garbage(q, tape, pos):
    R, G = runs(tape)
    return 2 * sum(1 for _, l in R if l % 2) + sum(1 for _, l in G if l % 2)


def phi0(q, tape, pos):
    return (garbage(q, tape, pos),)


if __name__ == '__main__':
    which = sys.argv[1] if len(sys.argv) > 1 else 'phi0'
    res, ex = census.run(SPEC, SET, globals()[which], n=int(sys.argv[2]) if len(sys.argv) > 2 else 300, seed=1, steps=5000)
    census.report(res, ex)
