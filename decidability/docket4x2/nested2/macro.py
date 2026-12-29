"""Run-level macro rule of one D-to-D visit of the A member 1LA0LB_1LC0RD_1LA---_0RB1RD.
Tape = [(gap_before, run)], first gap None, D on the blank right of the last run.
Rule (4x2-nested.md section 1): i = rightmost run >= 2; every gap right of it must be >= 2
(else halt); if no run >= 2, closed if every gap >= 2, else halt. Then r_i -= 2 and the
suffix gaps s_i..s_{n-1} become runs s_i-1..s_{n-1}-1, then a final run 1, with gaps 3,2,...,2."""
import sys, random
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from tm import *

def step(P):
    n = len(P)
    idx = [j for j in range(n) if P[j][1] >= 2]
    i = idx[-1] if idx else -1
    # gaps right of i: P[j][0] for j > i  (gap before run j)
    for j in range(n - 1, max(i, 0), -1):
        if P[j][0] < 2: return 'H'
    if i < 0:
        return 'C'
    gaps = [P[j][0] for j in range(i + 1, n)]
    g, r = P[i]
    out = list(P[:i])
    newruns = [s - 1 for s in gaps] + [1]
    newgaps = [3] + [2] * len(gaps)
    if r - 2 > 0:
        out.append((g, r - 2))
        out += list(zip(newgaps, newruns))
    else:
        # run vanishes, the gap before it merges with the 3
        if out:
            out.append(((g + 3), newruns[0]))
        else:
            out.append((None, newruns[0]))
        out += list(zip(newgaps[1:], newruns[1:]))
    return out

def check(trials=20000, seed=1):
    T = parse(MEMBERS['A'])
    rnd = random.Random(seed)
    bad = 0; stats = {}
    for t in range(trials):
        k = rnd.randint(1, 6)
        P = [(None if j == 0 else rnd.randint(1, 7), rnd.randint(1, 7)) for j in range(k)]
        w = unruns(P)
        res = visit(T, w, 3)
        m = step(P)
        if res[0] == 'V' and res[2] == 1:  # the B visit one step after D: go on from it
            res = visit(T, res[1], 1)
        if res[0] == 'V':
            ok = (m not in ('H', 'C')) and res[0] == 'V' and res[2] == 3 and runs(res[1]) == m
        else:
            ok = (m == res[0])
        stats[res[0] if res[0] != 'V' else 'V'] = stats.get(res[0], 0) + 1
        if not ok:
            bad += 1
            if bad < 5: print('MISMATCH', P, m, res)
    print('trials', trials, 'bad', bad, stats)

if __name__ == '__main__':
    check()
