import sys
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a9e9708b2dbf0278c/decidability/docket4x2')
from lplevels import *

def hand_level(c, FL, FR, wfun):
    """wfun(cls) -> dict {(fl_name, fr_name): coef}"""
    AL = {k: v.T for k, v in FL.matrices().items()}
    AR = FR.matrices()
    dl, dr = len(FL.names), len(FR.names)
    IL = {nm: i for i, nm in enumerate(FL.names)}
    IR = {nm: i for i, nm in enumerate(FR.names)}
    classes = list(range(c.ncls))
    cix = {cl: cl for cl in classes}
    sol = []
    for cl in classes:
        W = [[0] * dr for _ in range(dl)]
        for (a, b), v in wfun(cl).items():
            W[IL[a]][IR[b]] += v
        for i in range(dl):
            sol.extend(W[i])
    return make_level(c, FL, FR, AL, AR, classes, cix, dl, dr, sol)

def report(c, lev, live):
    from collections import Counter
    cnt = Counter(); fails = []
    for t in live:
        f = fall(lev, t); cnt[f] += 1
        if f == 'F': fails.append(t)
    print(cnt)
    for t in fails[:40]:
        a, q, s, b = c.decode(t[1]); a2, q2, s2, b2 = c.decode(t[2])
        print('   F %s (%d,%s,%d,%d) -> (%d,%s,%d,%d)' % ('R' if t[0] else 'L', a, chr(65+q), s, b, a2, chr(65+q2), s2, b2))
    return fails
