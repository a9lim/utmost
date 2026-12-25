#!/usr/bin/env python3
"""Side automata for a closed set that holds given cyclers.

    cycler.py SPEC CONFIG [CONFIG ...] [--warm N] [--show]
    (periods up to 400 are tried; the environment variable CYCLER_PMAX raises it)

Each CONFIG is a start whose run ends in a cycle up to translation: after
some steps the machine repeats with period P, the head displaced by s cells.
For every step of one period the script takes

  - on the side the cycler moves into (right if s > 0): the whole half-tape,
    exactly, which has to be blank beyond its last cell;
  - on the side it leaves behind: the cells between the head and the
    farthest cell the next P steps still visit, as the end of that half-tape,
    whatever lies beyond;
  - if s = 0 both sides are of the second kind.

It prints the options for `examples/docket.rs`: one automaton that finds the
longest such ending and one that holds the exact half-tapes, for each side,
as `--left … --lprod … --right … --rprod … --regrow`. The marked set is then
the greatest closed set over them; the script only chooses what the classes
can tell apart. `--show` prints the shapes instead. With `--prod` all four
automata are printed as `--lprod`/`--rprod`, to refine the closed set the
probe finds by itself instead of replacing it.

This is `docket2x3/noset/m2_sides.py` for any machine and several cyclers.
"""
import os
import sys

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import tm


def find_cycle(T, cfg, warm, pmax=None):
    pmax = pmax or int(os.environ.get('CYCLER_PMAX', '400'))
    """(steps of two periods as (pos, q, tape), P, s) once the run repeats."""
    q, tape, pos = cfg
    tape = dict(tape)
    hist = []
    for t in range(warm + 3 * pmax + 2):
        hist.append((pos, q, dict(tape)))
        a = T[(q, tape.get(pos, 0))]
        if a is None:
            raise SystemExit('halts')
        if a[0]:
            tape[pos] = a[0]
        else:
            tape.pop(pos, None)
        pos += a[1]
        q = a[2]

    def same(i, j, P):
        """Whether step j looks like step i on every cell the P steps after
        each of them visit, and on the side moved into."""
        (pi, qi, ti), (pj, qj, tj) = hist[i], hist[j]
        if qi != qj:
            return False
        s = pj - pi
        lo = min(h[0] for h in hist[i:i + P + 1])
        hi = max(h[0] for h in hist[i:i + P + 1])
        cells = set(range(lo, hi + 1))
        if s > 0:
            cells |= {k for k in ti if k >= lo} | {k - s for k in tj if k - s >= lo}
        elif s < 0:
            cells |= {k for k in ti if k <= hi} | {k - s for k in tj if k - s <= hi}
        return all(ti.get(k, 0) == tj.get(k + s, 0) for k in cells)

    for P in range(1, pmax + 1):
        if same(warm, warm + P, P) and same(warm + P, warm + 2 * P, P):
            return hist[warm:warm + 2 * P + 1], P, hist[warm + P][0] - hist[warm][0]
    raise SystemExit('no cycle of period up to %d after %d steps' % (pmax, warm))


def shapes(T, cfg, warm):
    hist, P, s = find_cycle(T, cfg, warm)
    out = []
    for i in range(P):
        pos, q, tape = hist[i]
        lo = min(h[0] for h in hist[i:i + P + 1])
        hi = max(h[0] for h in hist[i:i + P + 1])
        nz = [k for k, v in tape.items() if v]
        if s > 0:
            hi = max(nz + [pos])
        if s < 0:
            lo = min(nz + [pos])
        left = tuple(tape.get(k, 0) for k in range(lo, pos))
        right = tuple(tape.get(k, 0) for k in range(pos + 1, hi + 1))
        out.append((left, q, tape.get(pos, 0), right))
    return out, P, s


def table(rows):
    return '/'.join(','.join(map(str, r)) for r in rows)


def ending(words):
    """Reads a half-tape from its far end and holds the longest ending of it
    that begins one of `words` (each written far end first). State 0 is the
    blank half-tape, state 1 a half-tape with no such ending."""
    words = {w for w in words if w}
    prefixes = sorted({w[:i] for w in words for i in range(1, len(w) + 1)}, key=lambda w: (len(w), w))
    index = {w: i + 2 for i, w in enumerate(prefixes)}
    longest = max([len(w) for w in words] + [0])

    def go(w, x):
        w = w + (x,)
        while w and w not in index:
            w = w[1:]
        return index[w] if w else 1

    rows = [[0, go((0,) * longest, 1)], [go((), 0), go((), 1)]]
    for w in prefixes:
        rows.append([go(w, 0), go(w, 1)])
    return rows


def exact(words):
    """Holds the half-tape itself when it is one of `words` (far end first,
    blanks beyond); the last state is every other half-tape."""
    def strip(w):
        w = list(w)
        while w and w[0] == 0:
            w.pop(0)
        return tuple(w)

    words = {strip(w) for w in words}
    prefixes = sorted({w[:i] for w in words for i in range(len(w) + 1)}, key=lambda w: (len(w), w))
    index = {w: i for i, w in enumerate(prefixes)}
    sink = len(prefixes)
    rows = []
    for w in prefixes:
        rows.append([0 if (not w and x == 0) else index.get(w + (x,), sink) for x in (0, 1)])
    rows.append([sink, sink])
    return rows


def main():
    args = [a for a in sys.argv[1:] if not (a.startswith('--') and a[2:3].isalpha())]
    warm = int(sys.argv[sys.argv.index('--warm') + 1]) if '--warm' in sys.argv else 2000
    if '--warm' in sys.argv:
        args.remove(str(warm))
    spec, seeds = args[0], args[1:]
    T = tm.parse(spec)
    lend, lexact, rend, rexact = set(), set(), set(), set()
    for seed in seeds:
        sh, P, s = shapes(T, tm.parse_cfg(seed), warm)
        if '--show' in sys.argv:
            print('# %s: period %d, shift %d' % (seed, P, s))
            for l, q, x, r in sh:
                print('  %s %c[%d] %s' % (''.join(map(str, l)), 65 + q, x, ''.join(map(str, r))))
        for l, q, x, r in sh:
            (lexact if s < 0 else lend).add(l)
            (rexact if s > 0 else rend).add(tuple(reversed(r)))
    if '--show' in sys.argv:
        return
    first = ['--lprod', '--rprod'] if '--prod' in sys.argv else ['--left', '--right']
    opts = [first[0], table(ending(lend)), first[1], table(ending(rend))]
    if lexact:
        opts += ['--lprod', table(exact(lexact))]
    if rexact:
        opts += ['--rprod', table(exact(rexact))]
    print(' '.join(opts + ['--regrow']))


if __name__ == '__main__':
    main()
