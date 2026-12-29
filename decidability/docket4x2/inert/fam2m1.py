"""M1: class matrix of a two-parameter family (spec in a, b) by suffix class over contexts to LC."""
import sys, itertools
import m1
LC = int(sys.argv[1]); N = int(sys.argv[2]); spec = sys.argv[3]
def o(w):
    try: r = m1.D(m1.num(w))
    except m1.Inf: return 'I'
    return 'H' if r is None else r & 1
def main():
    C = [''.join(c) for l in range(0, LC+1) for c in itertools.product('01', repeat=l)]
    ids = {}
    for a in range(N):
        row = []
        for b in range(N):
            T = eval(spec)
            row.append(ids.setdefault(tuple(o(x + T) for x in C), len(ids)))
        print('%2d' % a, ' '.join('%2d' % x for x in row))
    print(len(ids), 'classes')
m1.run(main)
