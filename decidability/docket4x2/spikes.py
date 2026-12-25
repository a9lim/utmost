#!/usr/bin/env python3
"""Look for a free loop: halting times along one-parameter families.

    spikes.py SPEC [--lo A] [--hi B] [--cap N]

A free loop (`4x2-open.md`, section 6) restarts with nothing used up and
halts after as many rounds as a prime divides some affine function of a
length, so along a family `q: … 1^n …` its halting time has spikes at the
lengths of high valuation and no bound on their height relative to the
others. For each state and each of six placements of the head beside a block
of n ones on a blank tape, this prints the largest and the median halting
time over n in [A, B] (default 40 to 104), their ratio, and how many n do not
halt within the cap (default 60000). A ratio that stays near 1 or 2 is a
sweeper; a ratio of 4 or more, growing with the range, is worth a trace.
"""
import sys

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import tm


def opt(name, default):
    return int(sys.argv[sys.argv.index(name) + 1]) if name in sys.argv else default


def main():
    spec = sys.argv[1]
    lo, hi, cap = opt('--lo', 40), opt('--hi', 104), opt('--cap', 60000)
    T = tm.parse(spec)
    m = len(spec.split('_'))
    shapes = ['[0]%s', '[1]%s', '[0]0%s', '%s[0]', '%s[1]', '%s0[0]']
    worst = []
    for q in range(m):
        for sh in shapes:
            times, open_ = [], 0
            for n in range(lo, hi + 1):
                h = tm.halts(T, tm.parse_cfg('%c:%s' % (65 + q, sh % ('1' * n))), cap)
                if h is None:
                    open_ += 1
                else:
                    times.append((h, n))
            if not times:
                continue
            times.sort()
            med, (top, at) = times[len(times) // 2][0], times[-1]
            worst.append((top / max(med, 1), '%c:%s' % (65 + q, sh % '1^n'), top, at, med, open_))
    worst.sort(reverse=True)
    for ratio, name, top, at, med, open_ in worst[:4]:
        print('%-12s max %6d at n=%3d  median %6d  ratio %5.1f  not halted %d' % (name, top, at, med, ratio, open_))


if __name__ == '__main__':
    main()
