#!/usr/bin/env python3
"""A closed set from every cycler a machine's small starts end in.

    autocycler.py SPEC [--span K] [--steps N] [--prod] [--list]

Runs every start configuration up to span K (default 7) for N steps (default
3000). Each one that has not halted is followed into its cycle (a repeat up
to translation, `cycler.find_cycle`), and the shapes of all the cycles found
go into one pair of side automata, as `cycler.py` builds them for seeds given
by hand. Prints the options for `examples/docket.rs`; `--list` prints the
cycles instead (period, shift, a start that reaches it). Starts that neither
halt nor reach a cycle are counted on standard error: a sweeper or a counter,
which this construction does not cover.
"""
import sys

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import cycler
import tm


def opt(name, default):
    return int(sys.argv[sys.argv.index(name) + 1]) if name in sys.argv else default


def main():
    spec = sys.argv[1]
    span, cap = opt('--span', 7), opt('--steps', 3000)
    T = tm.parse(spec)
    m = len(spec.split('_'))
    seen, cycles, lost = set(), [], 0
    lend, lexact, rend, rexact = set(), set(), set(), set()
    for k in range(1, span + 1):
        for cfg in tm.starts(m, k):
            if tm.halts(T, cfg, cap) is not None:
                continue
            try:
                sh, P, s = cycler.shapes(T, cfg, cap)
            except SystemExit:
                lost += 1
                continue
            key = (P, s, frozenset(sh))
            if key in seen:
                continue
            seen.add(key)
            # The same cycle entered at another phase gives the same shapes
            # only if the phase matches; compare as sets after the fact.
            cycles.append((P, s, tm.fmt(*cfg)))
            for l, q, x, r in sh:
                (lexact if s < 0 else lend).add(l)
                (rexact if s > 0 else rend).add(tuple(reversed(r)))
    print('%s: %d cycles, %d starts with none' % (spec, len(cycles), lost), file=sys.stderr)
    if '--list' in sys.argv:
        for P, s, c in cycles:
            print('period %d shift %d from %s' % (P, s, c))
        return
    first = ['--lprod', '--rprod'] if '--prod' in sys.argv else ['--left', '--right']
    opts = [first[0], cycler.table(cycler.ending(lend)), first[1], cycler.table(cycler.ending(rend))]
    if lexact:
        opts += ['--lprod', cycler.table(cycler.exact(lexact))]
    if rexact:
        opts += ['--rprod', cycler.table(cycler.exact(rexact))]
    print(' '.join(opts + ['--regrow']))


if __name__ == '__main__':
    main()
