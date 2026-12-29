"""readpt's runs against the clean model: does the composition of
isolated two-body collisions give the exact outcome?  Prints the clean
event list for one run with -v.

python3 readclean.py g c1 K L0 nsteps [-v n]
"""
import sys
import slib
import readpt

if __name__ == '__main__':
    g, c1, K, L0, ns = map(int, sys.argv[1:6])
    verbose = int(sys.argv[7]) if len(sys.argv) > 7 and sys.argv[6] == '-v' else None
    agree = 0
    for n in range(ns):
        Ls = [L0 + 42 * n]
        f, out, items = readpt.run(g, c1, K, Ls)
        pred, ev, status = slib.clean(items, maxev=400)
        m = slib.matches(f, pred) if status == 'ok' else None
        agree += bool(m)
        nd, ds, left, stay = readpt.summary(out, items)
        print('n=%2d data=%2d stay=%-26s clean %s: %s' % (n, nd, ' '.join(stay), status,
              'same' if m else 'DIFF'))
        if verbose == n:
            for e in ev:
                print('    t=%5d  %s + %s %s -> %s' % (e[2], e[0][0], e[0][1], e[0][2], ' '.join(e[1])))
    print('agree', agree, 'of', ns)
