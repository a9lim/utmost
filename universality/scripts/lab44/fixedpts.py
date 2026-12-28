"""Fixed points of one program period of IPQ44's system, by linear algebra.

For a program and a pattern of reads (one pi per push), the period map is
affine; a fixed point is a queue q of length n whose image is q and whose
reads follow the pattern.  Cells are affine forms (mask, const) over the n
unknown cells of q.  Usage: fixedpts.py PROGRAM NMAX"""
import sys, itertools


def solve(rows, nvar):
    """rows: list of (mask, rhs). Return one solution or None, and the rank."""
    piv = {}
    for mask, rhs in rows:
        for b, (pm, pr) in piv.items():
            if mask >> b & 1:
                mask ^= pm; rhs ^= pr
        if mask == 0:
            if rhs:
                return None, None
            continue
        b = mask.bit_length() - 1
        # eliminate b from others
        for bb in list(piv):
            pm, pr = piv[bb]
            if pm >> b & 1:
                piv[bb] = (pm ^ mask, pr ^ rhs)
        piv[b] = (mask, rhs)
    sol = 0
    for b, (pm, pr) in piv.items():
        if pr:
            sol |= 1 << b
    return sol, len(piv)


def fixed_points(prog, n, pattern):
    cells = [(1 << i, 0) for i in range(n)]  # front first
    rows = []
    k = 0
    for c in prog:
        if c == 0:
            p = pattern[k]; k += 1
            pm = pc = 0
            for m, cc in cells:
                pm ^= m; pc ^= cc
            rows.append((pm, pc ^ p))   # parity == p
            out = []
            am = ac = 0
            for m, cc in cells:
                am ^= m; ac ^= cc
                out.append((am, ac))
            cells = out + ([(0, 0), (0, 1)] if p == 0 else [(0, 1)])
        else:
            if not cells:
                return None
            cells = cells[1:]
    if len(cells) != n:
        return None
    for i, (m, cc) in enumerate(cells):
        rows.append((m ^ (1 << i), cc))
    sol, rank = solve(rows, n)
    if sol is None:
        return None
    return [(sol >> i) & 1 for i in range(n)], n - rank


if __name__ == '__main__':
    prog = [0 if ch == 'P' else 1 for ch in sys.argv[1]]
    nmax = int(sys.argv[2])
    P = prog.count(0); D = len(prog) - P
    for n in range(1, nmax + 1):
        found = []
        for pattern in itertools.product([0, 1], repeat=P):
            if sum(2 - p for p in pattern) - D != 0:
                continue
            r = fixed_points(prog, n, pattern)
            if r:
                found.append((''.join(map(str, pattern)), r[1], ''.join(map(str, r[0]))))
        if found:
            print(n, [(f[0], 'dim', f[1]) for f in found], found[0][2][:60])
