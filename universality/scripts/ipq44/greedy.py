"""Symbolic run: the initial queue's n0 cells are unknowns, every cell an
affine form over GF(2).  At each push the read is an affine form; if it is
not yet determined by the constraints so far we choose it (greedy: 0, which
grows the queue), else it is forced.  Gives a lower bound on the largest
excursion and shows how many reads the initial queue can choose."""
import sys
from sim import parse

def run(prog, n0, periods, choose=0):
    C = 1 << n0                       # constant bit
    cells = [1 << i for i in range(n0)]
    basis = {}                        # pivot bit -> reduced row (affine forms)
    def reduce(f):
        for piv in sorted(basis, reverse=True):
            if f >> piv & 1:
                f ^= basis[piv]
        return f
    n = n0; mx = n; free = 0; trace = []
    for t in range(periods):
        for c in prog:
            if c == 0:
                f = 0
                for x in cells:
                    f ^= x
                r = reduce(f)
                lin = r & (C - 1)
                if lin == 0:
                    pi = (r >> n0) & 1
                else:
                    pi = choose
                    free += 1
                    piv = lin.bit_length() - 1
                    row = r ^ (pi << n0)
                    for k in list(basis):
                        if basis[k] >> piv & 1:
                            basis[k] ^= row
                    basis[piv] = row
                # T: prefix XOR
                acc = 0
                for i in range(len(cells)):
                    acc ^= cells[i]
                    cells[i] = acc
                cells += [0, C] if pi == 0 else [C]
                n += 2 - pi
                trace.append(pi)
            else:
                if n == 0:
                    return 'halt', t, mx - n0, free, trace
                cells.pop(0); n -= 1
            mx = max(mx, n)
    return 'run', periods, mx - n0, free, trace

if __name__ == '__main__':
    prog = parse(sys.argv[1])
    for n0 in map(int, sys.argv[2].split(',')):
        r, t, e, free, tr = run(prog, n0, 6 * n0 + 50)
        print('n0', n0, r, 'periods', t, 'excursion', e, 'free reads', free, 'of', len(tr))
