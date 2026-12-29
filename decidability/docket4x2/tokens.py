"""Ranks for the period-2 defect movers of (4, 2) over token side automata
(`../targets/4x2-movers2.md`).

    tokens.py OUT              rebuild the three certificates of 4x2-movers-certs.txt into OUT
    tokens.py OUT SPEC KL EL GL KR ER GR [CL]   one machine, any memory

A token side automaton reads a half-tape from its far end toward the head and remembers the last
K *tokens*: a run of 1s, by length class 1, 2, odd >= 3, even >= 4, or a gap of 0s, by 1, 2, >= 3.
Only the nearest E tokens keep that class; older runs keep their parity and older gaps 1 or >= 2,
and gaps G or more tokens from the head keep nothing (G '-' for never). Blanks before the first 1
are not a token. On the left it can be taken times an extra automaton (CL: the closed set's own
run-parity automaton of M4' or M5', 'n' for none), which keeps the product with the closed set
the size of the token automaton.

The movers carry a lone 1 rightward through even runs while the runs move left (`1 0 1^(2k)` to
`1^(2k) 0 1`), so the head passes back and forth over the runs it hands across; a rank has to
see their parities on both sides of the head, which a plain window of cells does not. Over these
automata `utmost rank --sweep` (`UTMOST_RANK_SIDES`) finds a complete ordinary rank for each of
the three, with no exempt set. The search runs on one thread, which makes it deterministic.
`UTMOST` names the binary if it is not this checkout's `target/release/utmost`.
"""
import os, subprocess, sys, tempfile

U = os.environ.get('UTMOST') or os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'target',
                                             'release', 'utmost')
RUNNEXT = {0: 1, 1: 2, 2: 3, 3: 4, 4: 3}
EXTRA = {'4': [0, 1, 2, 0, 3, 3, 3, 3], '5': [0, 1, 2, 0, 2, 2], 'n': None}
# machine, (KL, EL, GL, KR, ER, GR), extra left automaton
MOVERS = [
    ('---0LB_1RC1LD_1LA0RB_1RC1LC', (3, 1, 1, 3, 1, 1), 'n'),
    ('0LA1LB_1RC1LA_1RD0RB_1LB---', (3, 1, 0, 3, 1, 1), '4'),
    ('0LA1LB_1RC1LA_1RD0RB_1RA---', (4, 1, 0, 3, 1, 0), '5'),
]


def coarse(t):
    k, c = t
    if k == 'r':
        return ('r', 'o' if c in (1, 3, 'o') else 'e')
    return ('g', 1 if c == 1 else 2)


def step(toks, x, K, E, G):
    toks = list(toks)
    if x == 1:
        if toks and toks[-1][0] == 'r':
            toks[-1] = ('r', RUNNEXT[toks[-1][1]])
        else:
            toks.append(('r', 1))
    else:
        if not toks:
            return ()
        if toks[-1][0] == 'g':
            toks[-1] = ('g', min(toks[-1][1] + 1, 3))
        else:
            toks.append(('g', 1))
    while len(toks) > K:
        toks.pop(0)
    n = len(toks)
    for i in range(n):
        d = n - 1 - i
        if d >= E:
            toks[i] = coarse(toks[i])
        if G is not None and d >= G and toks[i][0] == 'g':
            toks[i] = ('g', 0)
    return tuple(toks)


def automaton(K, E, G, extra=None):
    """Transitions d[a*2+x] of the token automaton (times `extra`), states numbered from the
    blank half-tape in breadth-first order."""
    s0 = (0, ())
    states, idx, d = [s0], {s0: 0}, []
    i = 0
    while i < len(states):
        e, toks = states[i]
        for x in (0, 1):
            st = (extra[e * 2 + x] if extra else 0, step(toks, x, K, E, G))
            if st not in idx:
                idx[st] = len(states)
                states.append(st)
            d.append(idx[st])
        i += 1
    assert d[0] == 0
    return d


def one(out, spec, KL, EL, GL, KR, ER, GR, cl):
    dl = automaton(KL, EL, GL, EXTRA[cl])
    dr = automaton(KR, ER, GR)
    with tempfile.TemporaryDirectory() as tmp:
        sides = os.path.join(tmp, 'sides.txt')
        open(sides, 'w').write('%d\t%d\t%s\t%s\n' % (len(dl) // 2, len(dr) // 2,
                                                     ','.join(map(str, dl)), ','.join(map(str, dr))))
        env = dict(os.environ, UTMOST_RANK_SIDES=sides)
        r = subprocess.run([U, 'rank', spec, '--sweep', '--threads', '1', '--time-limit', '900',
                            '--certs-out', out], env=env, capture_output=True, text=True)
    last = [l for l in (r.stdout + r.stderr).splitlines() if 'rank found' in l or 'NO RANK' in l]
    print('%s (%d x %d token states): %s' % (spec, len(dl) // 2, len(dr) // 2, last[-1] if last else r.returncode))


if __name__ == '__main__':
    out = sys.argv[1]
    if len(sys.argv) > 2:
        spec = sys.argv[2]
        p = [None if x == '-' else int(x) for x in sys.argv[3:9]]
        one(out, spec, *p, sys.argv[9] if len(sys.argv) > 9 else 'n')
    else:
        for spec, p, cl in MOVERS:
            one(out, spec, *p, cl)
