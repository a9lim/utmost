"""Follow `F4` (the second stage behind `E5`, lit front state 4) after one
far-field `Ebar` insertion, against the control, over a wide window.

Runs of the stream's objects and of single `A`s are collapsed, with their
gaps, so a new stage shows as a change of word: `E5`'s pairs `A~w12#1`
(gaps 169/96), `F4`'s output `A~w12#2` (gaps ~1,066), the `(5)` word
(single `A`s at 532/533/535) or a divide-by-8 of it (4,265).

    python3 -I f4follow.py KEY DIST T1,T2,... [LEFT RIGHT]
KEY, DIST as `arrive.py check` prints them (the start key and distance of
one insertion), e.g. '(0, 6, Fraction(97911, 7))' 1689; 'control' for the
undisturbed run.  The engine is the Q1-past-T2 lane's: `seed:134:50` in
state 4, `T0 = 40,000`, period (1450, -100), `WHERE=run:A~w12#2`,
`PIN=331,-46`, `NOBJ=12`.
"""
import os
import sys
from fractions import Fraction
os.environ.setdefault('PIN', '331,-46')
os.environ.setdefault('NOBJ', '12')
os.environ.setdefault('WHERE', 'run:A~w12#2')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'q3'))
import arrive as AR          # noqa: E402
import convlib as C          # noqa: E402


def collapse(ids, loc):
    out = []
    for z in ids:
        nm = 'S' if C.is_stream(z[0]) else z[0]
        x = z[2][0] - loc
        if out and out[-1][0] == nm and nm in ('S', 'A~w12#1', 'A', 'A~w12#2'):
            out[-1][3].append(x)
        else:
            out.append([nm, x, None, [x]])
    s = []
    for nm, x, _, xs in out:
        if len(xs) == 1:
            s.append('%s@%d' % (nm, x))
        else:
            g = sorted({b - a for a, b in zip(xs, xs[1:])})
            gs = ','.join(map(str, g[:4])) + ('..' if len(g) > 4 else '')
            s.append('%s*%d@%d..%d[%s]' % (nm, len(xs), xs[0], xs[-1], gs))
    return ' '.join(s)


if __name__ == '__main__':
    key, dist = sys.argv[1], int(sys.argv[2])
    TS = [int(a) for a in sys.argv[3].split(',')]
    lw = int(sys.argv[4]) if len(sys.argv) > 4 else 20000
    rw = int(sys.argv[5]) if len(sys.argv) > 5 else 20000
    E = AR.Engine(4, 'seed:134:50', 1450, -100, 40000, L=max(TS) + 600 + 2200 + 4000 + rw,
                  where=os.environ['WHERE'])
    if key == 'control':
        y, n1 = E.xv0, E.n
    else:
        k0 = eval(key, {'Fraction': Fraction})
        c = next(c for c in AR.candidates(E, 'Ebar', 600, 2) if c[5] == k0 and c[6] == dist)
        y, n1 = AR.splice(E, c)
    t = 0
    for T in TS:
        y = AR.run_from(y, T - t)
        t = T
        loc = int(E.lo + E.PS[1] / E.PS[0] * T)
        ids = AR.ident(y, n1, E.T0 + T, loc - lw, loc + rw)
        print('T %d (F4 would be at %d)' % (T, loc), collapse(ids, loc), flush=True)
